## Walk a token stream. Library bans come from the rule table.
## Recursion is a direct-call cycle. Function pointers are not followed.

import std/algorithm
import std/options
import std/sets
import std/strutils
import std/tables
import lex
import rules
import flow

var nearMiss* = initCountTable[string]()

proc resetNear*() =
  nearMiss = initCountTable[string]()

proc noteNear*(id: string) =
  nearMiss.inc(id)

type
  Finding* = object
    path*: string
    line*: int
    rule*: string
    text*: string
    required*: bool
  FuncBody* = object
    path*: string
    line*: int
    name*: string
    calls*: seq[string]
    external*: bool
    returns*: bool
  TagRef* = object
    path*: string
    line*: int
    kind*: string
    name*: string
    decl*: bool
  TypedefRef* = object
    path*: string
    line*: int
    name*: string
    live*: bool
  ExtObj* = object
    path*: string
    line*: int
    name*: string
    tentative*: bool
    live*: bool
    internal*: bool
  NameUse* = object
    path*: string
    name*: string
  IgnoredCall* = object
    path*: string
    line*: int
    name*: string

proc add(findings: var seq[Finding], path: string, line: int, rule, text: string, required: bool) =
  findings.add Finding(path: path, line: line, rule: rule, text: text, required: required)

proc matchDelim(tokens: seq[Tok], openAt: int, opener, closer: string): int =
  var depth = 0
  for i in openAt ..< tokens.len:
    if tokens[i].text == opener:
      inc depth
    elif tokens[i].text == closer:
      dec depth
      if depth == 0:
        return i
  return -1

proc headerOf(text: string): string =
  if text.len == 0 or text[0] != '#':
    return ""
  let body = text[1 .. ^1].strip()
  if not body.startsWith("include"):
    return ""
  let rest = body[len("include") .. ^1].strip()
  if rest.len >= 2 and rest[0] == '<' and rest[^1] == '>':
    if rest.len == 2: "" else: rest[1 .. rest.len - 2]
  elif rest.len >= 2 and rest[0] == '"' and rest[^1] == '"':
    if rest.len == 2: "" else: rest[1 .. rest.len - 2]
  else:
    ""

proc baseHeader(name: string): string =
  let s = name.replace('\\', '/')
  let i = s.rfind('/')
  if i >= 0: s[i + 1 .. ^1] else: s

proc defineName(text: string): string =
  if text.len == 0 or text[0] != '#':
    return ""
  let body = text[1 .. ^1].strip()
  if not body.startsWith("define"):
    return ""
  let rest = body[len("define") .. ^1].strip()
  var i = 0
  while i < rest.len and (rest[i] in {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_'}):
    inc i
  if i == 0: "" else: rest[0 ..< i]

proc sig(tokens: seq[Tok], i, hi: int): int =
  var k = i
  while k < hi and tokens[k].kind == tkPp:
    inc k
  k

proc prevSig(tokens: seq[Tok], i: int): int =
  var k = i
  while k >= 0 and tokens[k].kind == tkPp:
    dec k
  k

proc matchBraceBack(tokens: seq[Tok], closeAt: int): int =
  var depth = 0
  for i in countdown(closeAt, 0):
    if tokens[i].text == "}":
      inc depth
    elif tokens[i].text == "{":
      dec depth
      if depth == 0:
        return i
  -1

proc isDoWhile(tokens: seq[Tok], whileAt: int): bool =
  let before = prevSig(tokens, whileAt - 1)
  if before < 0 or tokens[before].text != "}":
    return false
  let opener = matchBraceBack(tokens, before)
  if opener < 0:
    return false
  let earlier = prevSig(tokens, opener - 1)
  earlier >= 0 and tokens[earlier].text == "do"

proc citeBraceBody(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## MISRA C:2012 15.6. An else-if is accepted; the inner if is checked on its own.
  var i = lo
  while i < hi:
    let word = tokens[i].text
    if word == "if" or word == "for" or word == "while":
      if word == "while" and isDoWhile(tokens, i):
        inc i
        continue
      let paren = sig(tokens, i + 1, hi)
      if paren < hi and tokens[paren].text == "(":
        let close = matchDelim(tokens, paren, "(", ")")
        if close >= 0:
          let body = sig(tokens, close + 1, hi)
          if body < hi and tokens[body].text != "{":
            findings.add(path, tokens[i].line, "15.6", word & " body is not a compound statement", true)
    elif word == "else" or word == "do":
      let body = sig(tokens, i + 1, hi)
      if body < hi and tokens[body].text != "{" and not (word == "else" and tokens[body].text == "if"):
        findings.add(path, tokens[i].line, "15.6", word & " body is not a compound statement", true)
    inc i

const declWords = ["void", "char", "short", "int", "long", "float", "double", "signed",
                   "unsigned", "struct", "enum", "union", "const", "static", "volatile",
                   "_Bool", "bool", "size_t", "FILE"]

proc citeSwitchDecl(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## DCL41-C. A declaration in a switch body before the first case label.
  var i = lo
  while i < hi:
    if tokens[i].text == "switch":
      let paren = sig(tokens, i + 1, hi)
      if paren < hi and tokens[paren].text == "(":
        let close = matchDelim(tokens, paren, "(", ")")
        if close >= 0:
          let brace = sig(tokens, close + 1, hi)
          if brace < hi and tokens[brace].text == "{":
            let finish = matchDelim(tokens, brace, "{", "}")
            if finish >= 0:
              var depth = 0
              var j = brace + 1
              while j < finish:
                if tokens[j].text == "{":
                  inc depth
                elif tokens[j].text == "}":
                  dec depth
                elif depth == 0 and (tokens[j].text == "case" or tokens[j].text == "default"):
                  break
                elif depth == 0 and tokens[j].text in declWords:
                  findings.add(path, tokens[j].line, "DCL41-C", "declaration before the first case", true)
                  break
                inc j
              i = finish
    inc i

proc skipStmt(tokens: seq[Tok], i, hi: int): int =
  ## Index just after the statement that starts at i.
  var i = sig(tokens, i, hi)
  if i >= hi:
    return i
  if tokens[i].text == "{":
    let close = matchDelim(tokens, i, "{", "}")
    if close < 0: return hi else: return close + 1
  if tokens[i].text == "if":
    let paren = sig(tokens, i + 1, hi)
    if paren >= hi or tokens[paren].text != "(":
      return i + 1
    let close = matchDelim(tokens, paren, "(", ")")
    if close < 0:
      return hi
    var n = skipStmt(tokens, close + 1, hi)
    let nxt = sig(tokens, n, hi)
    if nxt < hi and tokens[nxt].text == "else":
      n = skipStmt(tokens, nxt + 1, hi)
    return n
  if tokens[i].text == "for" or tokens[i].text == "while" or tokens[i].text == "switch":
    let paren = sig(tokens, i + 1, hi)
    if paren >= hi or tokens[paren].text != "(":
      return i + 1
    let close = matchDelim(tokens, paren, "(", ")")
    if close < 0:
      return hi
    return skipStmt(tokens, close + 1, hi)
  if tokens[i].text == "do":
    var n = skipStmt(tokens, i + 1, hi)
    let nxt = sig(tokens, n, hi)
    if nxt < hi and tokens[nxt].text == "while":
      let paren = sig(tokens, nxt + 1, hi)
      if paren < hi and tokens[paren].text == "(":
        let close = matchDelim(tokens, paren, "(", ")")
        if close >= 0:
          n = close + 1
    let semi = sig(tokens, n, hi)
    if semi < hi and tokens[semi].text == ";":
      return semi + 1
    return n
  if tokens[i].kind == tkIdent and i + 1 < hi and tokens[i + 1].text == ":":
    return skipStmt(tokens, i + 2, hi)
  var paren = 0
  var brace = 0
  var k = i
  while k < hi:
    let text = tokens[k].text
    if text == "(" or text == "[":
      inc paren
    elif text == ")" or text == "]":
      if paren > 0: dec paren
    elif paren == 0 and text == "{":
      inc brace
    elif paren == 0 and text == "}":
      if brace > 0: dec brace
    elif paren == 0 and brace == 0 and text == ";":
      return k + 1
    inc k
  hi

proc elseIfTerminated(tokens: seq[Tok], ifAt, hi: int): bool =
  ## True when this if is not an else-if chain, or the chain ends with else.
  var at = ifAt
  var sawElseIf = false
  while at < hi:
    let paren = sig(tokens, at + 1, hi)
    if paren >= hi or tokens[paren].text != "(":
      return true
    let close = matchDelim(tokens, paren, "(", ")")
    if close < 0:
      return true
    let afterBody = skipStmt(tokens, close + 1, hi)
    let nxt = sig(tokens, afterBody, hi)
    if nxt >= hi or tokens[nxt].text != "else":
      return not sawElseIf
    let body = sig(tokens, nxt + 1, hi)
    if body < hi and tokens[body].text == "if":
      sawElseIf = true
      at = body
    else:
      return true
  not sawElseIf

proc citeElseIf(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## MISRA C:2012 15.7. A plain if, and an if with only an else, are accepted.
  var i = lo
  while i < hi:
    if tokens[i].text == "if":
      let prev = prevSig(tokens, i - 1)
      if prev < 0 or tokens[prev].text != "else":
        if not elseIfTerminated(tokens, i, hi):
          findings.add(path, tokens[i].line, "15.7", "else if chain has no final else", true)
    inc i

proc directiveWord(text: string): string =
  var i = 0
  if i < text.len and text[i] == '#':
    inc i
  while i < text.len and text[i] in {' ', '\t'}:
    inc i
  let start = i
  while i < text.len and (text[i] in {'a' .. 'z', 'A' .. 'Z', '_'}):
    inc i
  if i == start: "" else: text[start ..< i]

proc afterDirective(text: string): string =
  var i = 0
  if i < text.len and text[i] == '#':
    inc i
  while i < text.len and text[i] in {' ', '\t'}:
    inc i
  while i < text.len and (text[i] in {'a' .. 'z', 'A' .. 'Z', '_'}):
    inc i
  text[i .. ^1].strip()

proc guardMacro(text: string): string =
  ## The macro tested by a whole-file include guard, or "".
  let word = directiveWord(text)
  if word == "ifndef":
    let rest = afterDirective(text)
    var i = 0
    while i < rest.len and (rest[i] in {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_'}):
      inc i
    if i > 0 and i == rest.len: rest[0 ..< i] else: ""
  elif word == "if":
    var rest = afterDirective(text)
    if not rest.startsWith("!defined"):
      return ""
    rest = rest[len("!defined") .. ^1].strip()
    if rest.len >= 3 and rest[0] == '(':
      var i = 1
      while i < rest.len and rest[i] in {' ', '\t'}:
        inc i
      let start = i
      while i < rest.len and (rest[i] in {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_'}):
        inc i
      var j = i
      while j < rest.len and rest[j] in {' ', '\t'}:
        inc j
      if start == i or j + 1 != rest.len or rest[j] != ')':
        return ""
      rest[start ..< i]
    else:
      var i = 0
      while i < rest.len and (rest[i] in {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_'}):
        inc i
      if i > 0 and i == rest.len: rest[0 ..< i] else: ""
  else:
    ""

proc pragmaOnce(text: string): bool =
  directiveWord(text) == "pragma" and afterDirective(text) == "once"

proc definedTest(rest: string): bool =
  ## `defined name` and `defined(name)`, with one optional `!`.
  var s = rest.strip()
  if s.len > 1 and s[0] == '!' and s[1] != '=':
    s = s[1 .. ^1].strip()
  if not s.startsWith("defined"):
    return false
  s = s[len("defined") .. ^1].strip()
  if s.len >= 3 and s[0] == '(' and s[^1] == ')':
    s = s[1 .. ^2].strip()
  if s.len == 0 or s[0] notin {'a' .. 'z', 'A' .. 'Z', '_'}:
    return false
  for c in s:
    if c notin {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_'}:
      return false
  true

proc ifDigit(c: char, base: int): int =
  if c in {'0' .. '9'}:
    result = ord(c) - ord('0')
  elif c in {'a' .. 'f'}:
    result = ord(c) - ord('a') + 10
  elif c in {'A' .. 'F'}:
    result = ord(c) - ord('A') + 10
  else:
    return -1
  if result >= base:
    return -1
  return result

proc stripDirectiveNote(text: string): string =
  ## Drop a comment on a #if condition. The condition itself is what 20.8 sees.
  var quote = '\0'
  var i = 0
  while i < text.len:
    let c = text[i]
    if quote != '\0':
      if c == '\\' and i + 1 < text.len:
        i += 2
        continue
      if c == quote:
        quote = '\0'
      inc i
      continue
    if c == '"' or c == '\'':
      quote = c
    elif c == '/' and i + 1 < text.len and (text[i + 1] == '/' or text[i + 1] == '*'):
      return text[0 ..< i].strip()
    inc i
  text.strip()

proc ppLiteral(s: string, i: int): tuple[ok: bool, value: int64, next: int] =
  ## One integer literal, with one leading sign and a `u` or `l` suffix.
  var k = i
  while k < s.len and s[k] in {' ', '\t'}:
    inc k
  var neg = false
  if k < s.len and (s[k] == '+' or s[k] == '-'):
    neg = s[k] == '-'
    inc k
    while k < s.len and s[k] in {' ', '\t'}:
      inc k
  if k >= s.len:
    return
  var base = 10
  if s[k] == '0' and k + 1 < s.len and s[k + 1] in {'x', 'X'}:
    base = 16
    k += 2
  elif s[k] == '0':
    base = 8
  if k >= s.len:
    return
  var value = 0'i64
  var any = false
  while k < s.len:
    let d = ifDigit(s[k], base)
    if d < 0:
      break
    any = true
    let lim = high(int64) div base
    if value > lim or (value == lim and int64(d) > high(int64) mod base):
      return
    value = value * base + d
    inc k
  if not any:
    return
  while k < s.len and s[k] in {'u', 'U', 'l', 'L'}:
    inc k
  result.ok = true
  result.next = k
  if neg:
    result.value = -value
  else:
    result.value = value

proc ppSkip(s: string, i: int): int =
  result = i
  while result < s.len and s[result] in {' ', '\t'}:
    inc result

proc ppDropped(n: int): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## A fold that is not a value. `n` is the scan after the operands already
  ## read, so a skipped `&&` or `||` side can resume there.
  result.drop = true
  result.next = n

proc ppAdd(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool]
proc ppShift(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool]
proc ppBitOr(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool]
proc ppCond(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool]
proc ppComma(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool]
proc ppMul(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool]
proc ppUnary(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool]

type PpSpan = enum
  spanMul, spanAdd, spanShift, spanRel, spanEq, spanBitAnd, spanBitXor, spanBitOr

proc ppRest(s: string, n: int, span: PpSpan): tuple[ok: bool, value: int64, next: int, drop: bool]

proc ppFold(op: char, left, right: int64): tuple[ok: bool, value: int64] =
  ## One `+` `-` `*` `/` `%` that fits in int64. A zero divisor does not.
  ## The bounds use `low + positive` so the test itself does not overflow.
  if op == '+':
    if right > 0 and left > high(int64) - right:
      return
    if right == low(int64):
      if left != 0:
        return
    elif right < 0 and left < low(int64) - right:
      return
    result.ok = true
    result.value = left + right
  elif op == '-':
    if right == low(int64):
      if left >= 0:
        return
      result.ok = true
      result.value = (left + high(int64)) + 1
      return
    if right > 0 and left < low(int64) + right:
      return
    if right < 0 and left > high(int64) + right:
      return
    result.ok = true
    result.value = left - right
  elif op == '*':
    if left != 0 and right != 0:
      if left == low(int64) or right == low(int64):
        return
      let av = if left < 0: -left else: left
      let bv = if right < 0: -right else: right
      if av > high(int64) div bv:
        return
    result.ok = true
    result.value = left * right
  elif op == '/' or op == '%':
    if right == 0 or (left == low(int64) and right == -1):
      return
    result.ok = true
    if op == '/':
      result.value = left div right
    else:
      result.value = left mod right

proc ppChar(s: string, i: int): tuple[ok: bool, value: int64, next: int] =
  ## One character constant. A simple escape has its ASCII value. An octal
  ## escape is at most three digits. A hex escape runs while the digits last.
  ## A multi-character constant is not a value.
  if i >= s.len or s[i] != '\'':
    return
  var k = i + 1
  if k >= s.len or s[k] == '\'':
    return
  var value = 0'i64
  if s[k] == '\\':
    inc k
    if k >= s.len:
      return
    case s[k]
    of 'a': value = 7
    of 'b': value = 8
    of 'f': value = 12
    of 'n': value = 10
    of 'r': value = 13
    of 't': value = 9
    of 'v': value = 11
    of '\\', '\'', '"', '?': value = int64(ord(s[k]))
    of '0' .. '7':
      var n = 0
      while k < s.len and s[k] in {'0' .. '7'} and n < 3:
        value = value * 8 + int64(ord(s[k]) - ord('0'))
        inc k
        inc n
      dec k
    of 'x':
      inc k
      var any = false
      while k < s.len:
        let d = ifDigit(s[k], 16)
        if d < 0:
          break
        any = true
        if value > high(int64) div 16:
          return
        value = value * 16 + d
        inc k
      if not any:
        return
      dec k
    else:
      return
    inc k
  else:
    value = int64(ord(s[k]))
    inc k
  if k >= s.len or s[k] != '\'':
    return
  result.ok = true
  result.value = value
  result.next = k + 1

proc ppPrimary(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## A literal, a character constant, or parentheses around an expression.
  ## Nested parentheses count.
  let k = ppSkip(s, i)
  if k >= s.len:
    return
  if s[k] == '\'':
    let ch = ppChar(s, k)
    if not ch.ok:
      return
    result.ok = true
    result.value = ch.value
    result.next = ch.next
    return
  if s[k] == '(':
    let inner = ppComma(s, k + 1)
    if inner.drop:
      let close = ppSkip(s, inner.next)
      if close < s.len and s[close] == ')':
        return ppDropped(close + 1)
      return ppDropped(inner.next)
    if not inner.ok:
      return
    let close = ppSkip(s, inner.next)
    if close >= s.len or s[close] != ')':
      return
    result.ok = true
    result.value = inner.value
    result.next = close + 1
    return
  if s[k] notin {'0' .. '9'}:
    return
  let lit = ppLiteral(s, k)
  if not lit.ok:
    return
  result.ok = true
  result.value = lit.value
  result.next = lit.next

proc ppUnary(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## One leading `+`, `-`, `~`, or `!`, applied again so `--1` is 1 and `~~0`
  ## is 0. `!` is 0 or 1. `!=` is not this operator. Negation of `low(int64)`
  ## is dropped. `~` is bitwise on int64.
  let k = ppSkip(s, i)
  if k >= s.len:
    return
  if s[k] == '!' and k + 1 < s.len and s[k + 1] != '=':
    let inner = ppUnary(s, k + 1)
    if inner.drop:
      return ppDropped(inner.next)
    if not inner.ok:
      return
    result.ok = true
    result.next = inner.next
    result.value = if inner.value == 0: 1 else: 0
    return
  if s[k] in {'+', '-', '~'} and k + 1 < s.len:
    let inner = ppUnary(s, k + 1)
    if inner.drop:
      return ppDropped(inner.next)
    if not inner.ok:
      return
    if s[k] == '-' and inner.value == low(int64):
      return ppDropped(inner.next)
    result.ok = true
    result.next = inner.next
    if s[k] == '-':
      result.value = -inner.value
    elif s[k] == '~':
      result.value = not inner.value
    else:
      result.value = inner.value
    return
  ppPrimary(s, k)

proc ppMul(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## Left-associative `*` `/` `%`. These are tighter than `+` and `-`.
  var left = ppUnary(s, i)
  if left.drop:
    return ppRest(s, left.next, spanMul)
  if not left.ok:
    return
  var k = ppSkip(s, left.next)
  while k < s.len and s[k] in {'*', '/', '%'}:
    let right = ppUnary(s, k + 1)
    if right.drop:
      return ppRest(s, right.next, spanMul)
    if not right.ok:
      return
    let folded = ppFold(s[k], left.value, right.value)
    if not folded.ok:
      return ppRest(s, right.next, spanMul)
    left.value = folded.value
    left.next = right.next
    k = ppSkip(s, left.next)
  result = left

proc ppAdd(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## Left-associative `+` and `-` over products.
  var left = ppMul(s, i)
  if left.drop:
    return ppRest(s, left.next, spanAdd)
  if not left.ok:
    return
  var k = ppSkip(s, left.next)
  while k < s.len and s[k] in {'+', '-'}:
    let right = ppMul(s, k + 1)
    if right.drop:
      return ppRest(s, right.next, spanAdd)
    if not right.ok:
      return
    let folded = ppFold(s[k], left.value, right.value)
    if not folded.ok:
      return ppRest(s, right.next, spanAdd)
    left.value = folded.value
    left.next = right.next
    k = ppSkip(s, left.next)
  result = left

proc ppShiftBits(rightward: bool, left, count: int64): tuple[ok: bool, value: int64] =
  ## A non-negative left side and a count in 0..63. A left shift that does
  ## not fit in int64 is not a value.
  if left < 0 or count < 0 or count >= 64:
    return
  let n = int(count)
  if rightward:
    result.ok = true
    result.value = left shr n
    return
  if n > 0 and left > high(int64) shr n:
    return
  result.ok = true
  result.value = left shl n

proc ppShift(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## Left-associative `<<` and `>>`, looser than `+` and `-`.
  var left = ppAdd(s, i)
  if left.drop:
    return ppRest(s, left.next, spanShift)
  if not left.ok:
    return
  var k = ppSkip(s, left.next)
  while k + 1 < s.len and (s[k] == '<' or s[k] == '>') and s[k + 1] == s[k]:
    let right = ppAdd(s, k + 2)
    if right.drop:
      return ppRest(s, right.next, spanShift)
    if not right.ok:
      return
    let folded = ppShiftBits(s[k] == '>', left.value, right.value)
    if not folded.ok:
      return ppRest(s, right.next, spanShift)
    left.value = folded.value
    left.next = right.next
    k = ppSkip(s, left.next)
  result = left

proc ppRelOp(s: string, k: int): int =
  ## Length of `<` `>` `<=` or `>=` at k. `<<` and `>>` are shifts.
  if k >= s.len or s[k] notin {'<', '>'}:
    return 0
  if k + 1 < s.len and s[k + 1] == s[k]:
    return 0
  if k + 1 < s.len and s[k + 1] == '=':
    return 2
  1

proc ppCmp(op: string, left, right: int64): int64 =
  if op == "<":
    result = if left < right: 1 else: 0
  elif op == ">":
    result = if left > right: 1 else: 0
  elif op == "<=":
    result = if left <= right: 1 else: 0
  elif op == ">=":
    result = if left >= right: 1 else: 0
  elif op == "==":
    result = if left == right: 1 else: 0
  else:
    result = if left != right: 1 else: 0

proc ppRel(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## Left-associative `<` `>` `<=` `>=`, looser than a shift.
  var left = ppShift(s, i)
  if left.drop:
    return ppRest(s, left.next, spanRel)
  if not left.ok:
    return
  var k = ppSkip(s, left.next)
  while true:
    let n = ppRelOp(s, k)
    if n == 0:
      break
    let right = ppShift(s, k + n)
    if right.drop:
      return ppRest(s, right.next, spanRel)
    if not right.ok:
      return
    left.value = ppCmp(s[k ..< k + n], left.value, right.value)
    left.next = right.next
    k = ppSkip(s, left.next)
  result = left

proc ppEq(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## Left-associative `==` and `!=`, looser than a relational comparison.
  var left = ppRel(s, i)
  if left.drop:
    return ppRest(s, left.next, spanEq)
  if not left.ok:
    return
  var k = ppSkip(s, left.next)
  while k + 1 < s.len and s[k + 1] == '=' and (s[k] == '=' or s[k] == '!'):
    let right = ppRel(s, k + 2)
    if right.drop:
      return ppRest(s, right.next, spanEq)
    if not right.ok:
      return
    left.value = ppCmp(s[k .. k + 1], left.value, right.value)
    left.next = right.next
    k = ppSkip(s, left.next)
  result = left

proc ppBitAnd(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## `&` looser than `==`. `&&` and `&=` are not this operator.
  var left = ppEq(s, i)
  if left.drop:
    return ppRest(s, left.next, spanBitAnd)
  if not left.ok:
    return
  var k = ppSkip(s, left.next)
  while k < s.len and s[k] == '&' and
      (k + 1 >= s.len or (s[k + 1] != '&' and s[k + 1] != '=')):
    let right = ppEq(s, k + 1)
    if right.drop:
      return ppRest(s, right.next, spanBitAnd)
    if not right.ok:
      return
    left.value = left.value and right.value
    left.next = right.next
    k = ppSkip(s, left.next)
  result = left

proc ppBitXor(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## `^` looser than `&`. `^=` is not this operator.
  var left = ppBitAnd(s, i)
  if left.drop:
    return ppRest(s, left.next, spanBitXor)
  if not left.ok:
    return
  var k = ppSkip(s, left.next)
  while k < s.len and s[k] == '^' and (k + 1 >= s.len or s[k + 1] != '='):
    let right = ppBitAnd(s, k + 1)
    if right.drop:
      return ppRest(s, right.next, spanBitXor)
    if not right.ok:
      return
    left.value = left.value xor right.value
    left.next = right.next
    k = ppSkip(s, left.next)
  result = left

proc ppBitOr(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## `|` looser than `^`. `||` and `|=` are not this operator.
  var left = ppBitXor(s, i)
  if left.drop:
    return ppRest(s, left.next, spanBitOr)
  if not left.ok:
    return
  var k = ppSkip(s, left.next)
  while k < s.len and s[k] == '|' and
      (k + 1 >= s.len or (s[k + 1] != '|' and s[k + 1] != '=')):
    let right = ppBitXor(s, k + 1)
    if right.drop:
      return ppRest(s, right.next, spanBitOr)
    if not right.ok:
      return
    left.value = left.value or right.value
    left.next = right.next
    k = ppSkip(s, left.next)
  result = left

proc ppRest(s: string, n: int, span: PpSpan): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## The operand already dropped. Consume the rest of this operator so a
  ## skipped `&&` or `||` side covers that whole operand. A name stops it.
  result = ppDropped(n)
  var k = ppSkip(s, n)
  while true:
    var width = 0
    if span == spanMul and k < s.len and s[k] in {'*', '/', '%'}:
      width = 1
    elif span == spanAdd and k < s.len and s[k] in {'+', '-'}:
      width = 1
    elif span == spanShift and k + 1 < s.len and
        (s[k] == '<' or s[k] == '>') and s[k + 1] == s[k]:
      width = 2
    elif span == spanRel:
      width = ppRelOp(s, k)
    elif span == spanEq and k + 1 < s.len and s[k + 1] == '=' and
        (s[k] == '=' or s[k] == '!'):
      width = 2
    elif span == spanBitAnd and k < s.len and s[k] == '&' and
        (k + 1 >= s.len or (s[k + 1] != '&' and s[k + 1] != '=')):
      width = 1
    elif span == spanBitXor and k < s.len and s[k] == '^' and
        (k + 1 >= s.len or s[k + 1] != '='):
      width = 1
    elif span == spanBitOr and k < s.len and s[k] == '|' and
        (k + 1 >= s.len or (s[k + 1] != '|' and s[k + 1] != '=')):
      width = 1
    if width == 0:
      return
    let right =
      if span == spanMul: ppUnary(s, k + width)
      elif span == spanAdd: ppMul(s, k + width)
      elif span == spanShift: ppAdd(s, k + width)
      elif span == spanRel: ppShift(s, k + width)
      elif span == spanEq: ppRel(s, k + width)
      elif span == spanBitAnd: ppEq(s, k + width)
      elif span == spanBitXor: ppBitAnd(s, k + width)
      else: ppBitXor(s, k + width)
    if not right.ok and not right.drop:
      return
    if right.next <= k:
      return
    result.next = right.next
    k = ppSkip(s, right.next)

proc ppLogicAnd(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## `&&` looser than `|`. The value is 0 or 1. A zero left side keeps 0
  ## when the right side is a dropped operand. A name there is still not a
  ## value. A nonzero left side needs the right side.
  var left = ppBitOr(s, i)
  if left.drop:
    return ppDropped(left.next)
  if not left.ok:
    return
  var k = ppSkip(s, left.next)
  while k + 1 < s.len and s[k] == '&' and s[k + 1] == '&':
    let right = ppBitOr(s, k + 2)
    if right.drop:
      if left.value == 0 and right.next > k + 1:
        left.value = 0
        left.next = right.next
        k = ppSkip(s, left.next)
        continue
      return ppDropped(right.next)
    if not right.ok:
      return
    left.value = if left.value != 0 and right.value != 0: 1 else: 0
    left.next = right.next
    k = ppSkip(s, left.next)
  result = left

proc ppLogicOr(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## `||` looser than `&&`. The value is 0 or 1. A nonzero left side keeps 1
  ## when the right side is a dropped operand. A name there is still not a
  ## value. A zero left side needs the right side.
  var left = ppLogicAnd(s, i)
  if left.drop:
    return ppDropped(left.next)
  if not left.ok:
    return
  var k = ppSkip(s, left.next)
  while k + 1 < s.len and s[k] == '|' and s[k + 1] == '|':
    let right = ppLogicAnd(s, k + 2)
    if right.drop:
      if left.value != 0 and right.next > k + 1:
        left.value = 1
        left.next = right.next
        k = ppSkip(s, left.next)
        continue
      return ppDropped(right.next)
    if not right.ok:
      return
    left.value = if left.value != 0 or right.value != 0: 1 else: 0
    left.next = right.next
    k = ppSkip(s, left.next)
  result = left

proc ppCond(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## One `?:`, right-associative, looser than `||`. The middle arm may itself
  ## be a `?:`. A nonzero condition takes the middle. The other arm may be a
  ## dropped operand. A name in that arm is still not a value.
  let cond = ppLogicOr(s, i)
  if cond.drop:
    return ppDropped(cond.next)
  if not cond.ok:
    return
  let mark = ppSkip(s, cond.next)
  if mark >= s.len or s[mark] != '?':
    result = cond
    return
  let mid = ppComma(s, mark + 1)
  if mid.drop and cond.value != 0:
    return ppDropped(mid.next)
  if not mid.ok and not mid.drop:
    return
  let colon = ppSkip(s, mid.next)
  if colon >= s.len or s[colon] != ':':
    if mid.drop:
      return ppDropped(mid.next)
    return
  let right = ppCond(s, colon + 1)
  if cond.value != 0:
    if right.drop and right.next > colon:
      result.ok = true
      result.value = mid.value
      result.next = right.next
      return
    if right.drop:
      return ppDropped(right.next)
    if not right.ok:
      return
    result.ok = true
    result.value = mid.value
    result.next = right.next
    return
  if right.drop:
    return ppDropped(right.next)
  if not right.ok:
    return
  result.ok = true
  result.value = right.value
  result.next = right.next

proc ppComma(s: string, i: int): tuple[ok: bool, value: int64, next: int, drop: bool] =
  ## The comma operator, left to right, looser than `?:`. The value is the
  ## right operand. The right arm of `?:` does not include this comma.
  var left = ppCond(s, i)
  if left.drop:
    return ppDropped(left.next)
  if not left.ok:
    return
  var k = ppSkip(s, left.next)
  while k < s.len and s[k] == ',':
    let right = ppCond(s, k + 1)
    if right.drop:
      return ppDropped(right.next)
    if not right.ok:
      return
    left.value = right.value
    left.next = right.next
    k = ppSkip(s, left.next)
  result = left

proc ifZeroOrOne(body: string): string =
  ## "ok" when the condition folds to 0 or 1, "bad" when it folds to another
  ## integer, "near" when a name is in the way, or a negative shift, a count
  ## outside 0..63, a division by zero, or an overflow is on a side that is
  ## evaluated. A zero `&&`, a nonzero `||`, and the untaken arm of `?:`
  ## keep a dropped operand.
  ## `*` `/` `%` are tighter than `+` `-`, then `<<` `>>`, then `<` `>` `<=`
  ## `>=`, then `==` `!=`, then `&` `^` `|`, then `&&` `||`, then `?:`,
  ## then the comma.
  ## Parentheses count.
  let s = stripDirectiveNote(body)
  if s.len == 0:
    return "near"
  let hit = ppComma(s, 0)
  if hit.drop or not hit.ok or ppSkip(s, hit.next) != s.len:
    return "near"
  if hit.value == 0 or hit.value == 1: "ok" else: "bad"

proc macroSpec(text: string): tuple[name: string, fn: bool, body: string] =
  ## An object-like `#define`, or a function-like one. The body keeps its
  ## spaces. A `(` glued to the name is function-like.
  let rest = stripDirectiveNote(afterDirective(text))
  var i = 0
  if rest.len == 0 or rest[0] notin {'a' .. 'z', 'A' .. 'Z', '_'}:
    return
  inc i
  while i < rest.len and rest[i] in {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_'}:
    inc i
  result.name = rest[0 ..< i]
  if i < rest.len and rest[i] == '(':
    result.fn = true
    return
  result.body = rest[i .. ^1].strip()

proc expandIf(s: string, macros: Table[string, string],
              busy: var HashSet[string]): string =
  ## Replace object-like macros. The body is pasted as text, then expanded.
  ## A name already being expanded is left in place, so `#define A A` stops.
  var i = 0
  while i < s.len:
    let c = s[i]
    if c == '"' or c == '\'':
      result.add(c)
      inc i
      while i < s.len and s[i] != c:
        result.add(s[i])
        if s[i] == '\\' and i + 1 < s.len:
          inc i
          result.add(s[i])
        inc i
      if i < s.len:
        result.add(s[i])
        inc i
      continue
    if c in {'a' .. 'z', 'A' .. 'Z', '_'}:
      var j = i + 1
      while j < s.len and s[j] in {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_'}:
        inc j
      let name = s[i ..< j]
      i = j
      if name in macros and name notin busy:
        busy.incl(name)
        result.add(expandIf(macros[name], macros, busy))
        busy.excl(name)
      else:
        result.add(name)
      continue
    result.add(c)
    inc i

proc ifIdent(s: string, i: int): tuple[ok: bool, name: string, next: int] =
  if i >= s.len or s[i] notin {'a' .. 'z', 'A' .. 'Z', '_'}:
    return
  var j = i + 1
  while j < s.len and s[j] in {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_'}:
    inc j
  result.ok = true
  result.name = s[i ..< j]
  result.next = j

proc definedOp(s: string, i: int): tuple[ok: bool, name: string, next: int] =
  ## `defined name` or `defined(name)` starting at `i`. The name is not expanded.
  let word = ifIdent(s, i)
  if not word.ok or word.name != "defined":
    return
  var k = word.next
  while k < s.len and s[k] in {' ', '\t'}:
    inc k
  if k < s.len and s[k] == '(':
    inc k
    while k < s.len and s[k] in {' ', '\t'}:
      inc k
    let name = ifIdent(s, k)
    if not name.ok:
      return
    k = name.next
    while k < s.len and s[k] in {' ', '\t'}:
      inc k
    if k >= s.len or s[k] != ')':
      return
    result.ok = true
    result.name = name.name
    result.next = k + 1
    return
  let name = ifIdent(s, k)
  if not name.ok:
    return
  result.ok = true
  result.name = name.name
  result.next = name.next

proc applyDefined(s: string, defs: Table[string, bool]): tuple[text: string, unknown: int] =
  ## A known `defined` becomes 0 or 1. An unknown one stays, and is counted.
  var i = 0
  while i < s.len:
    let c = s[i]
    if c == '"' or c == '\'':
      result.text.add(c)
      inc i
      while i < s.len and s[i] != c:
        result.text.add(s[i])
        if s[i] == '\\' and i + 1 < s.len:
          inc i
          result.text.add(s[i])
        inc i
      if i < s.len:
        result.text.add(s[i])
        inc i
      continue
    if c in {'a' .. 'z', 'A' .. 'Z', '_'}:
      let op = definedOp(s, i)
      if op.ok:
        if op.name in defs:
          result.text.add(if defs[op.name]: "1" else: "0")
        else:
          result.text.add(s[i ..< op.next])
          inc result.unknown
        i = op.next
        continue
      let word = ifIdent(s, i)
      result.text.add(word.name)
      i = word.next
      continue
    result.text.add(c)
    inc i

proc swapDefined(s: string, digit: string): string =
  ## The first `defined` operand becomes `digit`. Known ones are already gone.
  var i = 0
  var used = false
  while i < s.len:
    let c = s[i]
    if c == '"' or c == '\'':
      result.add(c)
      inc i
      while i < s.len and s[i] != c:
        result.add(s[i])
        if s[i] == '\\' and i + 1 < s.len:
          inc i
          result.add(s[i])
        inc i
      if i < s.len:
        result.add(s[i])
        inc i
      continue
    if not used and c in {'a' .. 'z', 'A' .. 'Z', '_'}:
      let op = definedOp(s, i)
      if op.ok:
        result.add(digit)
        i = op.next
        used = true
        continue
    result.add(c)
    inc i

proc joinDefined(a, b: string): string =
  ## Both ways quiet, or both ways a cite. A split stays not decided.
  if a == "ok" and b == "ok":
    return "ok"
  if a == "bad" and b == "bad":
    return "bad"
  "near"

proc citeIfOne(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 20.8. A #if or #elif whose condition folds to an integer
  ## other than 0 or 1. defined() of a macro this file has defined or
  ## `#undef`'d is 0 or 1. One unknown `defined` is folded both ways.
  ## An object-like macro defined earlier in this file is pasted into the
  ## condition. A zero `&&`, a nonzero `||`, and the untaken arm of `?:`
  ## may be a dropped operand. A name that is not one of those macros stays
  ## not decided.
  var macros = initTable[string, string]()
  var defs = initTable[string, bool]()
  for tok in tokens:
    if tok.kind != tkPp:
      continue
    let word = directiveWord(tok.text)
    if word == "define":
      let spec = macroSpec(tok.text)
      if spec.name.len == 0:
        continue
      defs[spec.name] = true
      if spec.fn:
        if spec.name in macros:
          macros.del(spec.name)
      else:
        macros[spec.name] = spec.body
      continue
    if word == "undef":
      let spec = macroSpec(tok.text)
      if spec.name.len > 0:
        defs[spec.name] = false
        if spec.name in macros:
          macros.del(spec.name)
      continue
    if word notin ["if", "elif"]:
      continue
    let rest = stripDirectiveNote(afterDirective(tok.text))
    if definedTest(rest):
      continue
    let applied = applyDefined(rest, defs)
    var kind: string
    if applied.unknown == 0:
      var busy = initHashSet[string]()
      kind = ifZeroOrOne(expandIf(applied.text, macros, busy))
    elif applied.unknown == 1:
      var busy0 = initHashSet[string]()
      var busy1 = initHashSet[string]()
      kind = joinDefined(
        ifZeroOrOne(expandIf(swapDefined(applied.text, "0"), macros, busy0)),
        ifZeroOrOne(expandIf(swapDefined(applied.text, "1"), macros, busy1)))
    else:
      kind = "near"
    if kind == "bad":
      findings.add(path, tok.line, "20.8", "controlling expression is not 0 or 1", true)
    elif kind == "near":
      noteNear("20.8")

proc citeDistinctMacros(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 5.4. Macro names in this file that share their first 31
  ## characters and then differ. The same name is a redefinition and is quiet.
  ## A macro defined in a file that was not passed is not seen.
  var group = initTable[string, seq[tuple[line: int, name: string]]]()
  for tok in tokens:
    if tok.kind != tkPp:
      continue
    let name = defineName(tok.text)
    if name.len == 0:
      continue
    var key = name
    if key.len > 31:
      key = key[0 ..< 31]
    group.mgetOrPut(key, @[]).add((line: tok.line, name: name))
  for key, items in group:
    var names = initHashSet[string]()
    for item in items:
      names.incl(item.name)
    if names.len > 1:
      for item in items:
        findings.add(path, item.line, "5.4",
          "macro '" & item.name & "' shares its first 31 characters", true)

proc citeHeaderGuard(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## Directive 4.10 and PRE06-C. A .h file whose first token is not a guard
  ## that covers the file. #pragma once is a precaution. An empty file is quiet.
  if not path.endsWith(".h") or tokens.len == 0:
    return
  for tok in tokens:
    if tok.kind == tkPp and pragmaOnce(tok.text):
      return
  let name = if tokens[0].kind == tkPp: guardMacro(tokens[0].text) else: ""
  var wrapped = name.len > 0
  if wrapped:
    var depth = 0
    var defined = false
    var closedAt = -1
    for i, tok in tokens:
      if tok.kind != tkPp:
        continue
      let word = directiveWord(tok.text)
      if word == "if" or word == "ifdef" or word == "ifndef":
        inc depth
      elif word == "endif":
        if depth > 0:
          dec depth
        if depth == 0:
          closedAt = i
          break
      elif depth == 1 and word == "define" and defineName(tok.text) == name:
        defined = true
    if not defined or closedAt != tokens.len - 1:
      wrapped = false
  if not wrapped:
    findings.add(path, tokens[0].line, "4.10", "header is not guarded against repeated inclusion", true)
    findings.add(path, tokens[0].line, "PRE06-C", "header is not guarded against repeated inclusion", true)

proc citeConditionals(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 20.14. #else, #elif, and #endif stay with the #if in this file.
  var depth = 0
  var opened = 0
  for tok in tokens:
    if tok.kind != tkPp:
      continue
    let word = directiveWord(tok.text)
    if word == "if" or word == "ifdef" or word == "ifndef":
      inc depth
      opened = tok.line
    elif word == "elif" or word == "else":
      if depth == 0:
        findings.add(path, tok.line, "20.14", word & " has no opening directive in this file", true)
    elif word == "endif":
      if depth == 0:
        findings.add(path, tok.line, "20.14", "endif has no opening directive in this file", true)
      else:
        dec depth
  if depth != 0:
    findings.add(path, opened, "20.14", "conditional inclusion is not closed in this file", true)

type ClauseEnd = enum
  ceBreak, ceJump, ceFall

proc clauseEnd(tokens: seq[Tok], lo, hi: int): ClauseEnd

proc ifFalls(tokens: seq[Tok], ifAt, limit: int): bool =
  ## True when a path through this if reaches the statement after it.
  let paren = sig(tokens, ifAt + 1, limit)
  if paren >= limit or tokens[paren].text != "(":
    return true
  let close = matchDelim(tokens, paren, "(", ")")
  if close < 0:
    return true
  let afterBody = skipStmt(tokens, close + 1, limit)
  if clauseEnd(tokens, close + 1, afterBody) == ceFall:
    return true
  let nxt = sig(tokens, afterBody, limit)
  if nxt >= limit or tokens[nxt].text != "else":
    return true
  let body = sig(tokens, nxt + 1, limit)
  clauseEnd(tokens, body, skipStmt(tokens, body, limit)) == ceFall

proc clauseEnd(tokens: seq[Tok], lo, hi: int): ClauseEnd =
  ## How the last depth-0 statement in lo ..< hi leaves the clause.
  ## A loop as that statement is treated as a fall-through.
  var k = lo
  var kind = ""
  var a = 0
  var b = 0
  while k < hi:
    k = sig(tokens, k, hi)
    if k >= hi:
      break
    let word = tokens[k].text
    if word == "{":
      let close = matchDelim(tokens, k, "{", "}")
      if close < 0:
        break
      kind = "compound"
      a = k + 1
      b = close
      k = close + 1
    elif word == "if" or word == "for" or word == "while" or word == "do" or word == "switch":
      let n = skipStmt(tokens, k, hi)
      kind = word
      a = k
      b = n
      k = n
    else:
      let start = k
      var paren = 0
      var brace = 0
      var closed = false
      while k < hi:
        let text = tokens[k].text
        if text == "(" or text == "[":
          inc paren
        elif text == ")" or text == "]":
          if paren > 0: dec paren
        elif paren == 0 and text == "{":
          inc brace
        elif paren == 0 and text == "}":
          if brace > 0: dec brace
        elif paren == 0 and brace == 0 and text == ";":
          kind = "stmt"
          a = start
          b = k
          inc k
          closed = true
          break
        inc k
      if not closed:
        break
  if kind == "compound":
    return clauseEnd(tokens, a, b)
  if kind == "if":
    if ifFalls(tokens, a, b): return ceFall else: return ceJump
  if kind == "for" or kind == "while" or kind == "do" or kind == "switch":
    return ceFall
  if kind != "stmt":
    return ceFall
  let s = sig(tokens, a, b)
  if s >= b:
    return ceFall
  let word = tokens[s].text
  if word == "break" and sig(tokens, s + 1, b) >= b:
    return ceBreak
  if word == "continue" and sig(tokens, s + 1, b) >= b:
    return ceJump
  if word == "return" or word == "goto":
    return ceJump
  if word in ["exit", "abort", "_Exit", "_exit", "quick_exit"]:
    let paren = sig(tokens, s + 1, b)
    if paren < b and tokens[paren].text == "(":
      let close = matchDelim(tokens, paren, "(", ")")
      if close >= 0 and sig(tokens, close + 1, b) >= b:
        return ceJump
  ceFall

proc afterLabel(tokens: seq[Tok], labelAt, hi: int): int =
  ## shortcut: a case label ends at its first colon, so a ternary in the label is misread.
  if tokens[labelAt].text == "default":
    let colon = sig(tokens, labelAt + 1, hi)
    if colon < hi and tokens[colon].text == ":": colon + 1 else: labelAt + 1
  else:
    var k = labelAt + 1
    var depth = 0
    while k < hi:
      if tokens[k].text == "(":
        inc depth
      elif tokens[k].text == ")":
        if depth > 0: dec depth
      elif depth == 0 and tokens[k].text == ":":
        return k + 1
      inc k
    hi

proc hasFallComment(src: string, fromLine, toLine: int): bool =
  ## CERT MSC17-C-EX2. A comment that says fall, between the clause and the next label.
  if fromLine < 1 or toLine < fromLine:
    return false
  let lines = src.splitLines()
  var n = fromLine
  while n <= toLine and n <= lines.len:
    let line = lines[n - 1].toLowerAscii()
    if "fall" in line and ("//" in line or "/*" in line or "*/" in line or line.strip().startsWith("*")):
      return true
    inc n
  false

proc citeSwitches(findings: var seq[Finding], path, src: string, tokens: seq[Tok], lo, hi: int) =
  ## 16.3 every clause that has statements ends with break.
  ## 16.4 a switch has a default. 16.5 default is first or last. 16.6 at least two labels.
  ## MSC17-C is only the fall-through. The last label, a jump, and a fall comment are quiet.
  var i = lo
  while i < hi:
    if tokens[i].text == "switch":
      let paren = sig(tokens, i + 1, hi)
      if paren < hi and tokens[paren].text == "(":
        let close = matchDelim(tokens, paren, "(", ")")
        if close >= 0:
          let brace = sig(tokens, close + 1, hi)
          if brace < hi and tokens[brace].text == "{":
            let finish = matchDelim(tokens, brace, "{", "}")
            if finish >= 0:
              var labels: seq[int] = @[]
              var depth = 0
              var parenDepth = 0
              var j = brace + 1
              while j < finish:
                let text = tokens[j].text
                if text == "(" or text == "[":
                  inc parenDepth
                elif text == ")" or text == "]":
                  if parenDepth > 0: dec parenDepth
                elif parenDepth == 0 and text == "{":
                  inc depth
                elif parenDepth == 0 and text == "}":
                  if depth > 0: dec depth
                elif parenDepth == 0 and text == "switch":
                  let innerParen = sig(tokens, j + 1, finish)
                  if innerParen < finish and tokens[innerParen].text == "(":
                    let innerClose = matchDelim(tokens, innerParen, "(", ")")
                    if innerClose >= 0:
                      let innerBrace = sig(tokens, innerClose + 1, finish)
                      if innerBrace < finish and tokens[innerBrace].text == "{":
                        let innerFinish = matchDelim(tokens, innerBrace, "{", "}")
                        if innerFinish >= 0:
                          j = innerFinish
                elif parenDepth == 0 and (text == "case" or text == "default"):
                  if depth == 0:
                    labels.add(j)
                  else:
                    findings.add(path, tokens[j].line, "16.2", "switch label is not in the switch body", true)
                inc j
              var hasDefault = false
              for at in labels:
                if tokens[at].text == "default":
                  hasDefault = true
              if not hasDefault:
                findings.add(path, tokens[i].line, "16.4", "switch has no default", true)
              if labels.len < 2:
                findings.add(path, tokens[i].line, "16.6", "switch has fewer than two labels", true)
              if hasDefault and labels.len > 0 and tokens[labels[0]].text != "default" and
                  tokens[labels[^1]].text != "default":
                findings.add(path, tokens[labels[0]].line, "16.5", "default is not first or last", true)
              for n, at in labels:
                let stmt = afterLabel(tokens, at, finish)
                let stop = if n + 1 < labels.len: labels[n + 1] else: finish
                if sig(tokens, stmt, stop) >= stop:
                  continue
                let ending = clauseEnd(tokens, stmt, stop)
                if ending != ceBreak:
                  findings.add(path, tokens[at].line, "16.3", "switch clause does not end with break", true)
                if ending == ceFall and n + 1 < labels.len:
                  let fromLine = tokens[stmt].line
                  if not hasFallComment(src, fromLine, tokens[labels[n + 1]].line):
                    findings.add(path, tokens[at].line, "MSC17-C", "case falls through", true)
    inc i

proc undefName(text: string): string =
  if directiveWord(text) != "undef":
    return ""
  let rest = afterDirective(text)
  var i = 0
  while i < rest.len and (rest[i] in {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_'}):
    inc i
  if i == 0 or i != rest.len: "" else: rest

const declSpecs = [
  "void", "char", "short", "int", "long", "float", "double", "signed", "unsigned",
  "struct", "enum", "union", "const", "static", "volatile", "extern", "typedef",
  "inline", "auto", "register", "_Bool", "bool", "restrict",
]

proc hasSpecifier(tokens: seq[Tok], nameAt: int): bool =
  ## A declaration specifier sits before this declarator, without crossing a call.
  var k = prevSig(tokens, nameAt - 1)
  while k >= 0:
    let text = tokens[k].text
    if text in declSpecs:
      return true
    if text == "*" or (tokens[k].kind == tkIdent and not isKeyword(text)):
      k = prevSig(tokens, k - 1)
      continue
    return false
  false

type ParamList = enum
  plProto, plEmpty, plNames, plLone

proc paramList(tokens: seq[Tok], openAt, closeAt: int): ParamList =
  ## plEmpty is (). plLone is one bare identifier. plNames is several bare identifiers.
  ## A keyword, a star, or two identifiers in one segment is a prototype.
  var segs = 0
  var lone = 0
  var typed = 0
  var idents = 0
  var segTyped = false
  var segAny = false
  proc closeSeg() =
    if not segAny:
      return
    inc segs
    if segTyped:
      inc typed
    elif idents == 1:
      inc lone
    else:
      inc typed
    idents = 0
    segTyped = false
    segAny = false
  var depth = 0
  for k in openAt + 1 ..< closeAt:
    if tokens[k].kind == tkPp:
      continue
    let text = tokens[k].text
    if depth == 0 and text == ",":
      closeSeg()
      continue
    segAny = true
    if text == "(" or text == "[":
      inc depth
      segTyped = true
    elif text == ")" or text == "]":
      if depth > 0: dec depth
    elif text == "*" or text in declSpecs:
      segTyped = true
    elif tokens[k].kind == tkIdent:
      inc idents
      if idents > 1:
        segTyped = true
    else:
      segTyped = true
  closeSeg()
  if segs == 0:
    return plEmpty
  if lone == 0:
    return plProto
  if lone == 1 and typed == 0:
    return plLone
  plNames

proc declaratorTail(tokens: seq[Tok], closeAt: int): string =
  ## "{" an immediate definition, "knr" when declarations sit between ) and {,
  ## ";" or "," a declaration. A call is "".
  ## shortcut: the second name in `int foo(), bar();` is not judged.
  var k = sig(tokens, closeAt + 1, tokens.len)
  if k >= tokens.len:
    return ""
  let text = tokens[k].text
  if text == "{" or text == ";" or text == ",":
    return text
  if text notin declSpecs:
    return ""
  while true:
    while k < tokens.len and tokens[k].text != ";" and tokens[k].text != "{":
      inc k
    if k >= tokens.len or tokens[k].text != ";":
      return ""
    k = sig(tokens, k + 1, tokens.len)
    if k >= tokens.len:
      return ""
    if tokens[k].text == "{":
      return "knr"
    if tokens[k].text notin declSpecs:
      return ""

proc citePrototypes(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 8.2. () is not a prototype. A bare name is one only when
  ## K&R declarations sit before the brace. A typedef name plus a parameter is.
  var i = 0
  while i + 1 < tokens.len:
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text) and tokens[i + 1].text == "(":
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close >= 0:
        let kind = paramList(tokens, i + 1, close)
        let tail = declaratorTail(tokens, close)
        var hit = false
        if kind == plEmpty and (tail == "{" or (tail in [";", ","] and hasSpecifier(tokens, i))):
          hit = true
        elif (kind == plLone or kind == plNames) and tail == "knr":
          hit = true
        if hit:
          findings.add(path, tokens[i].line, "8.2", tokens[i].text & " has no prototype", true)
    inc i

proc simpleParamNames(tokens: seq[Tok], openAt, closeAt: int): seq[string] =
  ## Names of simple parameters. A nested declarator, a bare typedef, and a K&R
  ## name are skipped. The name is the last identifier of a typed segment.
  ## `HideTd *(name)` is the nested name, not `HideTd`. `name(` keeps name.
  var depth = 0
  var idents: seq[string] = @[]
  var typed = false
  for k in openAt + 1 ..< closeAt:
    let text = tokens[k].text
    if text == "(" or text == "[":
      if depth == 0 and text == "(" and idents.len > 0 and tokens[k - 1].text != idents[^1]:
        idents.setLen(0)
        typed = false
      inc depth
    elif text == ")" or text == "]":
      if depth > 0: dec depth
    elif depth == 0 and text == ",":
      if typed and idents.len > 0 and not isKeyword(idents[^1]):
        result.add(idents[^1])
      idents.setLen(0)
      typed = false
    elif depth == 0 and tokens[k].kind == tkIdent:
      idents.add(text)
      if isKeyword(text) or idents.len > 1:
        typed = true
    elif depth == 0 and text == "*":
      typed = true
  if typed and idents.len > 0 and not isKeyword(idents[^1]):
    result.add(idents[^1])

proc parenObject(tokens: seq[Tok], openAt: int): tuple[nameAt: int, star: bool, array: bool]

proc arrayParamNames(tokens: seq[Tok], openAt, closeAt: int): seq[string] =
  ## Parameter names whose declarator contains []. `int (a)[4]`,
  ## `int (a[4])`, and `int (*a[4])` are arrays. `int (*a)[4]` is a pointer.
  ## A typedef that hides the brackets is not seen.
  var depth = 0
  var idents: seq[string] = @[]
  var typed = false
  var array = false
  for k in openAt + 1 ..< closeAt:
    let text = tokens[k].text
    if text == "(" or text == "[":
      if depth == 0 and text == "(":
        let grouped = parenObject(tokens, k)
        if grouped.nameAt >= 0:
          let close = matchDelim(tokens, k, "(", ")")
          if close > k and close < closeAt:
            let outside = close + 1 < closeAt and tokens[close + 1].text == "["
            if grouped.array or (outside and not grouped.star):
              result.add(tokens[grouped.nameAt].text)
      if depth == 0 and text == "[":
        array = true
      inc depth
    elif text == ")" or text == "]":
      if depth > 0: dec depth
    elif depth == 0 and text == ",":
      if array and typed and idents.len > 0 and not isKeyword(idents[^1]):
        result.add(idents[^1])
      idents.setLen(0)
      typed = false
      array = false
    elif depth == 0 and tokens[k].kind == tkIdent:
      idents.add(text)
      if isKeyword(text) or idents.len > 1:
        typed = true
    elif depth == 0 and text == "*":
      typed = true
  if array and typed and idents.len > 0 and not isKeyword(idents[^1]):
    result.add(idents[^1])

proc sizeofIdent(tokens: seq[Tok], at, hi: int): int =
  ## The identifier that is the whole sizeof operand, or -1.
  ## `sizeof a[0]` is the element, so a following `[`, `.`, or `->` is quiet.
  result = -1
  if at + 1 >= hi:
    return
  let nxt = at + 1
  if tokens[nxt].kind == tkIdent:
    let after = nxt + 1
    if after < hi and tokens[after].text in ["[", ".", "-"]:
      return
    return nxt
  if tokens[nxt].text != "(":
    return
  let close = matchDelim(tokens, nxt, "(", ")")
  if close < 0:
    return
  var lo = nxt + 1
  var stop = close
  while stop > lo + 1 and tokens[lo].text == "(" and tokens[stop - 1].text == ")":
    let inner = matchDelim(tokens, lo, "(", ")")
    if inner != stop - 1:
      break
    inc lo
    dec stop
  if stop == lo + 1 and tokens[lo].kind == tkIdent:
    return lo

proc citeSpuriousWake(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## CERT CON36-C. cnd_wait and cnd_timedwait belong inside a loop.
  var loopEnds: seq[int] = @[]
  var j = lo
  while j < hi:
    while loopEnds.len > 0 and j >= loopEnds[^1]:
      discard loopEnds.pop()
    let text = tokens[j].text
    if (text == "for" or text == "while" or text == "do") and
        not (text == "while" and isDoWhile(tokens, j)):
      let finish = skipStmt(tokens, j, hi)
      loopEnds.add(if finish > j: finish else: j + 1)
    elif text == "(" and j > lo and tokens[j - 1].text in ["cnd_wait", "cnd_timedwait"] and
        loopEnds.len == 0:
      findings.add(path, tokens[j - 1].line, "CON36-C",
        "condition wait is not in a loop '" & tokens[j - 1].text & "'", true)
    inc j

proc citeArraySizeof(findings: var seq[Finding], path: string, tokens: seq[Tok],
                     openAt, closeAt, bodyLo, bodyHi: int) =
  ## MISRA C:2012 12.5. sizeof of a parameter declared with [].
  var names = initHashSet[string]()
  for name in arrayParamNames(tokens, openAt, closeAt):
    names.incl(name)
  if names.len == 0:
    return
  var j = bodyLo
  while j < bodyHi:
    if tokens[j].text == "sizeof":
      let op = sizeofIdent(tokens, j, bodyHi)
      if op >= 0 and tokens[op].text in names:
        findings.add(path, tokens[j].line, "12.5",
          "sizeof of array parameter '" & tokens[op].text & "'", true)
    inc j

proc parenParamNames(tokens: seq[Tok], openAt, closeAt: int): seq[string]

proc citeParams(findings: var seq[Finding], path: string, tokens: seq[Tok],
                openAt, closeAt, bodyLo, bodyHi: int) =
  ## MISRA C:2012 2.7. A parameter name that never occurs in the body.
  ## `int (name)`, `int ((name))`, `int (*name)`, `int *(name)`, and
  ## `int (name)[N]` count. A function declarator, a bare typedef, and a
  ## K&R name stay quiet.
  for name in simpleParamNames(tokens, openAt, closeAt):
    var used = false
    for k in bodyLo ..< bodyHi:
      if tokens[k].kind == tkIdent and tokens[k].text == name:
        used = true
        break
    if not used:
      findings.add(path, tokens[openAt].line, "2.7", "unused parameter '" & name & "'", false)
  for name in parenParamNames(tokens, openAt, closeAt):
    var used = false
    for k in bodyLo ..< bodyHi:
      if tokens[k].kind == tkIdent and tokens[k].text == name:
        used = true
        break
    if not used:
      findings.add(path, tokens[openAt].line, "2.7", "unused parameter '" & name & "'", false)

type Label = object
  at: int
  home: int
  line: int

proc citeFlow(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## 2.6 unused label. 15.2 the target is a later label. 15.3 the target's block
  ## encloses the goto. 15.4 a loop has at most one break or outward goto.
  var blocks = @[0]
  var nextBlock = 1
  var paren = 0
  var labels = initTable[string, Label]()
  var gotos: seq[tuple[name: string, at, line: int, chain: seq[int]]] = @[]
  var j = lo
  while j < hi:
    let text = tokens[j].text
    if text == "(" or text == "[":
      inc paren
    elif text == ")" or text == "]":
      if paren > 0: dec paren
    elif paren == 0 and text == "{":
      blocks.add(nextBlock)
      inc nextBlock
    elif paren == 0 and text == "}":
      if blocks.len > 1:
        discard blocks.pop()
    elif paren == 0 and tokens[j].kind == tkIdent and not isKeyword(text) and
        j + 1 < hi and tokens[j + 1].text == ":":
      let prev = prevSig(tokens, j - 1)
      if prev < lo or tokens[prev].text in [";", "{", "}"]:
        if text notin labels:
          labels[text] = Label(at: j, home: blocks[^1], line: tokens[j].line)
    elif paren == 0 and text == "goto" and j + 1 < hi and tokens[j + 1].kind == tkIdent:
      var chain: seq[int] = @[]
      for id in blocks:
        chain.add(id)
      gotos.add((tokens[j + 1].text, j, tokens[j].line, chain))
    inc j
  var used = initHashSet[string]()
  for g in gotos:
    used.incl(g.name)
  for name, lab in labels:
    if name notin used:
      findings.add(path, lab.line, "2.6", "unused label '" & name & "'", false)
  for g in gotos:
    if g.name notin labels or labels[g.name].at < g.at:
      findings.add(path, g.line, "15.2", "goto does not jump to a later label", true)
    if g.name in labels:
      var encloses = false
      for id in g.chain:
        if id == labels[g.name].home:
          encloses = true
      if not encloses:
        findings.add(path, g.line, "15.3", "goto target is not in an enclosing block", true)

proc loopTerminators(tokens: seq[Tok], bodyLo, bodyHi: int): int =
  var loopEnds: seq[int] = @[]
  var switchEnds: seq[int] = @[]
  var j = bodyLo
  while j < bodyHi:
    while loopEnds.len > 0 and j >= loopEnds[^1]:
      discard loopEnds.pop()
    while switchEnds.len > 0 and j >= switchEnds[^1]:
      discard switchEnds.pop()
    let text = tokens[j].text
    if (text == "for" or text == "while" or text == "do") and not (text == "while" and isDoWhile(tokens, j)):
      let finish = skipStmt(tokens, j, bodyHi)
      loopEnds.add(if finish > j: finish else: j + 1)
    elif text == "switch":
      let finish = skipStmt(tokens, j, bodyHi)
      switchEnds.add(if finish > j: finish else: j + 1)
    elif text == "break" and loopEnds.len == 0 and switchEnds.len == 0:
      inc result
    elif text == "goto" and loopEnds.len == 0 and switchEnds.len == 0 and
        j + 1 < bodyHi and tokens[j + 1].kind == tkIdent:
      let target = tokens[j + 1].text
      var outside = true
      var k = bodyLo
      while k < bodyHi:
        if tokens[k].kind == tkIdent and tokens[k].text == target and k + 1 < tokens.len and tokens[k + 1].text == ":":
          outside = false
          break
        inc k
      if outside:
        inc result
    inc j

proc citeLoops(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## MISRA C:2012 15.4. A break inside a nested loop or a switch belongs to that statement.
  var i = lo
  while i < hi:
    let text = tokens[i].text
    if (text == "for" or text == "while" or text == "do") and not (text == "while" and isDoWhile(tokens, i)):
      var bodyLo = i + 1
      var bodyHi = hi
      if text == "do":
        bodyHi = skipStmt(tokens, i + 1, hi)
      else:
        let paren = sig(tokens, i + 1, hi)
        if paren < hi and tokens[paren].text == "(":
          let close = matchDelim(tokens, paren, "(", ")")
          if close >= 0:
            bodyLo = close + 1
            bodyHi = skipStmt(tokens, bodyLo, hi)
      if loopTerminators(tokens, bodyLo, bodyHi) > 1:
        findings.add(path, tokens[i].line, "15.4", "loop has more than one break or goto", false)
    inc i

type ParenKind = enum
  pkCall, pkExpr, pkFor

proc isAttribute(text: string): bool =
  text in ["__attribute__", "__attribute", "__declspec"]

proc forInitIsDecl(tokens: seq[Tok], openAt, commaAt: int): bool =
  ## A comma in `for (int i = 0, j = 0;;)` separates declarators.
  ## A comma in `for (i = 0, j = 0;;)` is the comma operator.
  var depth = 0
  var idents = 0
  var sawSpec = false
  var k = openAt + 1
  while k < commaAt:
    if tokens[k].kind == tkPp:
      inc k
      continue
    let text = tokens[k].text
    if text == "(" or text == "[":
      inc depth
    elif (text == ")" or text == "]") and depth > 0:
      dec depth
    elif depth == 0:
      if text == ";":
        return false
      if text in declSpecs:
        sawSpec = true
      elif tokens[k].kind == tkIdent:
        inc idents
      elif text != "*" and text != "," and not sawSpec and idents < 2:
        return false
    inc k
  sawSpec or idents >= 2

proc citeCommas(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 12.3. The comma operator, not a separator.
  ## An argument list, an initializer, and a for-loop declarator are separators.
  var brace = 0
  var ternAt = newSeq[int]()
  var stack: seq[tuple[kind: ParenKind, attr: bool, openAt, braceAt: int]] = @[]
  for i, tok in tokens:
    let text = tok.text
    if text == "{":
      inc brace
    elif text == "}" and brace > 0:
      dec brace
    elif text == "(":
      let prev = prevSig(tokens, i - 1)
      var kind = pkExpr
      var attr = false
      if prev >= 0:
        let earlier = tokens[prev].text
        if isAttribute(earlier):
          kind = pkCall
          attr = true
        elif tokens[prev].kind == tkIdent and not isKeyword(earlier):
          kind = pkCall
        elif earlier == ")" or earlier in ["static_assert", "_Static_assert", "_Generic"]:
          kind = pkCall
        elif earlier == "for":
          kind = pkFor
        elif earlier == "(" and stack.len > 0 and stack[^1].attr:
          kind = pkCall
          attr = true
      stack.add (kind, attr, i, brace)
    elif text == ")" and stack.len > 0:
      discard stack.pop()
    elif text == "?" :
      ternAt.add(stack.len)
    elif text == ":" and ternAt.len > 0:
      discard ternAt.pop()
    elif text == "," and stack.len > 0 and brace == stack[^1].braceAt:
      let top = stack[^1]
      if top.kind == pkExpr or (top.kind == pkFor and not forInitIsDecl(tokens, top.openAt, i)):
        findings.add(path, tok.line, "12.3", "comma operator", false)
    elif text == "," and ternAt.len > 0 and stack.len == ternAt[^1]:
      findings.add(path, tok.line, "12.3", "comma operator", false)

proc paramModified(tokens: seq[Tok], at, hi: int): bool =
  ## Assignment or ++/-- of this identifier. `==`, `*p =`, and `p->x` are quiet.
  ## `p + + q` is not an increment: a name or a number after the second sign.
  let prev = prevSig(tokens, at - 1)
  if prev >= 0 and tokens[prev].text in ["*", ".", ">"]:
    return false
  let nxt = sig(tokens, at + 1, hi)
  if nxt >= hi:
    return false
  let op = tokens[nxt].text
  let nxt2 = sig(tokens, nxt + 1, hi)
  if op == "=":
    return nxt2 >= hi or tokens[nxt2].text != "="
  if op in ["+", "-", "*", "/", "%", "&", "|", "^"] and nxt2 < hi and tokens[nxt2].text == "=":
    return true
  if (op == "<" or op == ">") and nxt2 < hi and tokens[nxt2].text == op:
    let nxt3 = sig(tokens, nxt2 + 1, hi)
    return nxt3 < hi and tokens[nxt3].text == "="
  if (op == "+" or op == "-") and nxt2 < hi and tokens[nxt2].text == op:
    let nxt3 = sig(tokens, nxt2 + 1, hi)
    if nxt3 < hi and (tokens[nxt3].kind in {tkIdent, tkNum, tkStr} or tokens[nxt3].text == "("):
      return false
    return true
  if prev >= 0 and tokens[prev].text in ["+", "-"]:
    let prev2 = prevSig(tokens, prev - 1)
    if prev2 >= 0 and tokens[prev2].text == tokens[prev].text:
      let prev3 = prevSig(tokens, prev2 - 1)
      if prev3 >= 0 and (tokens[prev3].kind in {tkIdent, tkNum, tkStr} or tokens[prev3].text == ")"):
        return false
      return true
  false

proc citeParamMod(findings: var seq[Finding], path: string, tokens: seq[Tok],
                  openAt, closeAt, bodyLo, bodyHi: int) =
  ## MISRA C:2012 17.8. A parameter that is assigned or incremented.
  ## `int (name)`, `int ((name))`, `int (*name)`, `int *(name)`, and
  ## `int (name)[N]` count. A function declarator stays quiet.
  var names = initHashSet[string]()
  for name in simpleParamNames(tokens, openAt, closeAt):
    names.incl(name)
  for name in parenParamNames(tokens, openAt, closeAt):
    names.incl(name)
  if names.len == 0:
    return
  for k in bodyLo ..< bodyHi:
    if tokens[k].kind == tkIdent and tokens[k].text in names and paramModified(tokens, k, bodyHi):
      findings.add(path, tokens[k].line, "17.8", "parameter '" & tokens[k].text & "' is modified", false)

proc emptyBrackets(tokens: seq[Tok], lo, hi: int): bool =
  var k = lo
  while k + 1 < hi:
    if tokens[k].text == "[":
      let nxt = sig(tokens, k + 1, hi)
      if nxt < hi and tokens[nxt].text == "]":
        return true
    inc k
  false

proc citeFlexible(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 18.7. The last member of a struct is an incomplete array.
  var i = 0
  while i < tokens.len:
    if tokens[i].text == "struct":
      var k = i + 1
      while k < tokens.len and tokens[k].text != "{" and tokens[k].text != ";":
        inc k
      if k < tokens.len and tokens[k].text == "{":
        let close = matchDelim(tokens, k, "{", "}")
        if close > k:
          var depth = 0
          var start = k + 1
          var lastLo = -1
          var lastHi = -1
          for n in k + 1 ..< close:
            let text = tokens[n].text
            if text == "{" or text == "(" or text == "[":
              inc depth
            elif (text == "}" or text == ")" or text == "]") and depth > 0:
              dec depth
            elif text == ";" and depth == 0:
              if sig(tokens, start, n) < n:
                lastLo = start
                lastHi = n
              start = n + 1
          if lastLo >= 0 and emptyBrackets(tokens, lastLo, lastHi):
            findings.add(path, tokens[lastLo].line, "18.7", "flexible array member", true)
    inc i

proc citeFamSyntax(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## CERT DCL38-C. A flexible array is the last member, and not the only one.
  ## A typedef or a macro that hides the brackets is not seen.
  var i = 0
  while i < tokens.len:
    if tokens[i].text == "struct":
      var k = i + 1
      while k < tokens.len and tokens[k].text != "{" and tokens[k].text != ";":
        inc k
      if k < tokens.len and tokens[k].text == "{":
        let close = matchDelim(tokens, k, "{", "}")
        if close > k:
          var depth = 0
          var start = k + 1
          var members: seq[tuple[lo, hi: int]] = @[]
          for n in k + 1 ..< close:
            let text = tokens[n].text
            if text == "{" or text == "(" or text == "[":
              inc depth
            elif (text == "}" or text == ")" or text == "]") and depth > 0:
              dec depth
            elif text == ";" and depth == 0:
              if sig(tokens, start, n) < n:
                members.add((lo: start, hi: n))
              start = n + 1
          for m, member in members:
            if not emptyBrackets(tokens, member.lo, member.hi):
              continue
            if members.len == 1:
              findings.add(path, tokens[member.lo].line, "DCL38-C",
                "flexible array is the only member", true)
            elif m != members.len - 1:
              findings.add(path, tokens[member.lo].line, "DCL38-C",
                "flexible array is not the last member", true)
    inc i

proc isIntZero(text: string): bool =
  ## An integer literal whose value is zero. A float is not this row.
  var stop = text.len
  var floated = false
  while stop > 0 and text[stop - 1] in {'u', 'U', 'l', 'L', 'f', 'F'}:
    if text[stop - 1] in {'f', 'F'}:
      floated = true
    dec stop
  if floated or stop == 0:
    return false
  let body = text[0 ..< stop]
  if '.' in body or 'e' in body or 'E' in body:
    return false
  if body == "0":
    return true
  if body.len >= 3 and body[0] == '0' and body[1] in {'x', 'X', 'b', 'B'}:
    for c in body[2 .. ^1]:
      if c != '0':
        return false
    return true
  if body[0] == '0':
    for c in body:
      if c != '0':
        return false
    return true
  false

proc citeZeroDiv(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## INT33-C, the literal slice. Any other divisor stays not decided.
  var i = 0
  while i + 1 < tokens.len:
    let text = tokens[i].text
    if text == "/" or text == "%":
      if tokens[i + 1].kind == tkNum and isIntZero(tokens[i + 1].text):
        findings.add(path, tokens[i].line, "INT33-C", "division by literal zero", true)
      else:
        noteNear("INT33-C")
    inc i

const directiveNames = [
  "if", "ifdef", "ifndef", "elif", "elifdef", "elifndef", "else", "endif",
  "include", "define", "undef", "line", "error", "pragma", "warning", "embed",
]

proc lineMarker(text: string): bool =
  var i = 0
  if i < text.len and text[i] == '#':
    inc i
  while i < text.len and text[i] in {' ', '\t'}:
    inc i
  i < text.len and text[i] in {'0' .. '9'}

proc defineBody(text: string): string =
  if directiveWord(text) != "define":
    return ""
  let rest = afterDirective(text)
  var i = 0
  while i < rest.len and (rest[i] in {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_'}):
    inc i
  if i < rest.len and rest[i] == '(':
    var depth = 0
    while i < rest.len:
      if rest[i] == '(':
        inc depth
      elif rest[i] == ')':
        dec depth
        inc i
        if depth == 0:
          break
        continue
      inc i
  if i >= rest.len: "" else: rest[i .. ^1]

proc hashOperator(body: string): bool =
  ## A # or ## outside a string or a comment on the directive line.
  var i = 0
  while i < body.len:
    if body[i] == '/' and i + 1 < body.len and body[i + 1] == '/':
      return false
    if body[i] == '/' and i + 1 < body.len and body[i + 1] == '*':
      i += 2
      while i + 1 < body.len and not (body[i] == '*' and body[i + 1] == '/'):
        inc i
      if i + 1 < body.len:
        i += 2
      continue
    if body[i] == '"' or body[i] == '\'':
      let quote = body[i]
      inc i
      while i < body.len and body[i] != quote:
        if body[i] == '\\' and i + 1 < body.len:
          i += 2
          continue
        inc i
      if i < body.len:
        inc i
      continue
    if body[i] == '#':
      return true
    inc i
  false

proc citeDirective(findings: var seq[Finding], path: string, line: int, text: string) =
  let word = directiveWord(text)
  if word.len == 0:
    if not lineMarker(text):
      findings.add(path, line, "20.13", "invalid preprocessing directive", true)
    return
  var known = false
  for name in directiveNames:
    if name == word:
      known = true
      break
  if not known:
    findings.add(path, line, "20.13", "invalid preprocessing directive", true)
    return
  if word == "define" and hashOperator(defineBody(text)):
    let name = defineName(text)
    findings.add(path, line, "20.10", "hash operator in '" & name & "'", false)

proc identAt(text: string, i: int): tuple[name: string, nxt: int] =
  result = ("", i)
  if i >= text.len or text[i] notin {'a' .. 'z', 'A' .. 'Z', '_'}:
    return
  var j = i + 1
  while j < text.len and text[j] in {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_'}:
    inc j
  result = (text[i ..< j], j)

proc skipMacroSpace(text: string, i: int): int =
  result = i
  while result < text.len and text[result] in {' ', '\t'}:
    inc result

proc macroParams(text: string): tuple[name: string, params: seq[string], body: string] =
  ## A function-like macro. An object-like macro comes back with an empty name.
  if directiveWord(text) != "define":
    return
  let rest = afterDirective(text)
  var i = 0
  let name = identAt(rest, i)
  if name.name.len == 0 or name.nxt >= rest.len or rest[name.nxt] != '(':
    return
  i = name.nxt + 1
  var params: seq[string] = @[]
  while i < rest.len and rest[i] != ')':
    i = skipMacroSpace(rest, i)
    if i < rest.len and rest[i] == '.':
      while i < rest.len and rest[i] == '.':
        inc i
      i = skipMacroSpace(rest, i)
      if i < rest.len and rest[i] == ',':
        inc i
      continue
    let param = identAt(rest, i)
    if param.name.len == 0:
      break
    params.add(param.name)
    i = skipMacroSpace(rest, param.nxt)
    if i < rest.len and rest[i] == ',':
      inc i
  if i >= rest.len or rest[i] != ')':
    return
  (name.name, params, if i + 1 < rest.len: rest[i + 1 .. ^1] else: "")

proc sharedMutableChar(tokens: seq[Tok], commaAt: int): bool =
  ## The declaration before this comma is a mutable `char`. A `(` means a
  ## for-init or a parameter list, which stays quiet.
  var depth = 0
  var k = commaAt - 1
  var start = -1
  while k >= 0:
    if tokens[k].kind == tkPp:
      dec k
      continue
    let text = tokens[k].text
    if text in [")", "]", "}"]:
      inc depth
    elif text in ["(", "[", "{"] and depth > 0:
      dec depth
    elif depth == 0 and text in [";", "{", "}", "("]:
      start = k
      break
    dec k
  if start >= 0 and tokens[start].text == "(":
    return false
  var sawChar = false
  var constOnChar = false
  var stars = 0
  depth = 0
  var i = start + 1
  while i < commaAt:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text in ["(", "[", "{"]:
      inc depth
    elif text in [")", "]", "}"] and depth > 0:
      dec depth
    elif depth == 0:
      if text == "*":
        inc stars
      elif text == "char":
        sawChar = true
      elif text == "const" and stars == 0:
        constOnChar = true
      elif text == ",":
        stars = 0
    inc i
  sawChar and not constOnChar

type CharTd = tuple[name: string, depth: int, plain: bool]

proc charTdKind(charTd: seq[CharTd], name: string, brace: int): int =
  ## 1 is a plain char typedef, 0 is const char, -1 is not one in scope.
  result = -1
  for i in countdown(charTd.len - 1, 0):
    if charTd[i].name == name and charTd[i].depth <= brace:
      return if charTd[i].plain: 1 else: 0

proc foldCharWord(word: string, charTd: seq[CharTd], brace: int,
                  stars: var int, sawChar: var bool, constOnChar: var bool): bool =
  ## One specifier word. False when the word is not part of a char declarator.
  if word == "*":
    inc stars
    return true
  if word == "char":
    sawChar = true
    return true
  if word == "const" and stars == 0:
    constOnChar = true
    return true
  if word in ["static", "extern", "volatile", "signed", "unsigned",
      "auto", "register", "inline", "const"]:
    return true
  let kind = charTdKind(charTd, word, brace)
  if kind < 0:
    return false
  sawChar = true
  if kind == 0 and stars == 0:
    constOnChar = true
  true

proc sharedTypedefKind(tokens: seq[Tok], commaAt: int, charTd, ptrTd: seq[CharTd],
                        brace: int): int =
  ## The specifier before this comma. 2 is a plain char typedef, 1 is a
  ## plain `char *` typedef, 0 is const, and -1 is neither. A `(` stays -1.
  result = -1
  var depth = 0
  var k = commaAt - 1
  var start = -1
  while k >= 0:
    if tokens[k].kind == tkPp:
      dec k
      continue
    let text = tokens[k].text
    if text in [")", "]", "}"]:
      inc depth
    elif text in ["(", "[", "{"] and depth > 0:
      dec depth
    elif depth == 0 and text in [";", "{", "}", "("]:
      start = k
      break
    dec k
  if start >= 0 and tokens[start].text == "(":
    return -1
  var sawChar = false
  var constOnChar = false
  var sawPtr = false
  var ptrPlain = false
  var stars = 0
  depth = 0
  var i = start + 1
  while i < commaAt:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text in ["(", "[", "{"]:
      inc depth
    elif text in [")", "]", "}"] and depth > 0:
      dec depth
    elif depth == 0:
      if text == "*":
        inc stars
      elif text == "char" and stars == 0:
        sawChar = true
      elif text == "const" and stars == 0:
        constOnChar = true
      elif text == ",":
        stars = 0
      elif tokens[i].kind == tkIdent and not isKeyword(text) and stars == 0 and
          not sawChar and not sawPtr:
        let asChar = charTdKind(charTd, text, brace)
        let asPtr = charTdKind(ptrTd, text, brace)
        if asChar >= 0:
          sawChar = true
          if asChar == 0:
            constOnChar = true
        elif asPtr >= 0:
          sawPtr = true
          ptrPlain = asPtr == 1
    inc i
  if sawPtr and not sawChar:
    return if ptrPlain: 1 else: 0
  if sawChar and not constOnChar:
    return 2
  if sawChar:
    return 0

proc pointerTypedef(words: seq[string], ptrTd: seq[CharTd], brace: int): int =
  ## 1 when the specifier is a mutable `char *` typedef and there is no
  ## further star. 0 when that typedef is `const char *`. -1 otherwise.
  result = -1
  var stars = 0
  var name = ""
  var names = 0
  for k in countdown(words.len - 1, 0):
    let word = words[k]
    if word == "*":
      inc stars
    elif word in ["const", "volatile", "restrict", "static", "extern",
        "signed", "unsigned", "auto", "register", "inline"]:
      discard
    else:
      inc names
      name = word
  if stars != 0 or names != 1:
    return -1
  for i in countdown(ptrTd.len - 1, 0):
    if ptrTd[i].name == name and ptrTd[i].depth <= brace:
      return if ptrTd[i].plain: 1 else: 0

proc wrapsDeclarator(tokens: seq[Tok], openAt, nameAt: int, arrayOk: bool = false): bool =
  ## `(` at openAt wraps the declarator name. A type word between the
  ## parenthesis and the name is a parameter list. A function follows the
  ## closing parenthesis with `(`. An array follows it with `[`. `arrayOk`
  ## keeps that pointer to an array.
  if openAt < 0 or nameAt <= openAt or nameAt >= tokens.len:
    return false
  let close = matchDelim(tokens, openAt, "(", ")")
  if close <= nameAt:
    return false
  var j = openAt + 1
  while j < nameAt:
    if tokens[j].kind == tkPp:
      inc j
      continue
    if tokens[j].text notin ["*", "const", "volatile", "restrict", "(", ")"]:
      return false
    inc j
  j = nameAt + 1
  while j < close:
    if tokens[j].kind != tkPp and tokens[j].text != ")":
      return false
    inc j
  let nxt = sig(tokens, close + 1, tokens.len)
  if arrayOk:
    return nxt >= tokens.len or tokens[nxt].text != "("
  nxt >= tokens.len or tokens[nxt].text notin ["(", "["]

proc parenOpen(tokens: seq[Tok], closeAt: int): int

proc groupParens(tokens: seq[Tok], nameAt: int): int

proc plainName(tokens: seq[Tok], at: int, arrayOk: bool = false): int =
  ## The ident at `at`, or the ident inside parentheses that end at `at`.
  result = -1
  if at < 0 or at >= tokens.len:
    return
  if tokens[at].kind == tkIdent and not isKeyword(tokens[at].text):
    return at
  if tokens[at].text != ")":
    return
  let openAt = parenOpen(tokens, at)
  if openAt < 0:
    return
  var j = at - 1
  while j > openAt:
    if tokens[j].kind == tkPp:
      dec j
      continue
    let text = tokens[j].text
    if tokens[j].kind == tkIdent and not isKeyword(text):
      result = j
      break
    if text notin ["*", "const", "volatile", "restrict", "(", ")"]:
      return
    dec j
  if result < 0 or not wrapsDeclarator(tokens, openAt, result, arrayOk):
    result = -1

proc mutableCharObject(tokens: seq[Tok], nameAt: int, charTd: seq[CharTd],
                       ptrTd: seq[CharTd], brace: int): bool =
  ## The name is a `char *` object with no const on the char.
  ## `char * const` still points at a mutable char. A declarator after a
  ## comma shares that type: `char *a, *b`. Parentheses around the name
  ## are that object: `char *(name)`, `char (*name)`, and `char *((name))`.
  ## A typedef for char, or for `char *`, already declared in this file is
  ## that type. A function, an array, two stars on a typedef, and a
  ## declarator after a comma in a for are not seen.
  if nameAt < 0 or nameAt >= tokens.len:
    return false
  if tokens[nameAt].kind != tkIdent or isKeyword(tokens[nameAt].text):
    return false
  if nameAt + 1 < tokens.len and tokens[nameAt + 1].text in ["(", "["]:
    return false
  var reversed: seq[string] = @[]
  var i = prevSig(tokens, nameAt - 1)
  while i >= 0:
    let text = tokens[i].text
    if text == ",":
      let asPtr = pointerTypedef(reversed, ptrTd, brace)
      if asPtr >= 0:
        return asPtr == 1
      var stars = 0
      var constBefore = false
      var sawChar = false
      for k in countdown(reversed.len - 1, 0):
        if not foldCharWord(reversed[k], charTd, brace, stars, sawChar, constBefore):
          return false
      if sawChar:
        return stars == 1 and not constBefore
      if stars == 0:
        return sharedTypedefKind(tokens, i, charTd, ptrTd, brace) == 1
      if stars != 1 or constBefore:
        return false
      if sharedMutableChar(tokens, i):
        return true
      return sharedTypedefKind(tokens, i, charTd, ptrTd, brace) == 2
    if text == "(":
      if wrapsDeclarator(tokens, i, nameAt):
        i = prevSig(tokens, i - 1)
        continue
      break
    if text in [";", "{", "}", "="]:
      break
    reversed.add(text)
    i = prevSig(tokens, i - 1)
  let asPtr = pointerTypedef(reversed, ptrTd, brace)
  if asPtr >= 0:
    return asPtr == 1
  var sawChar = false
  var stars = 0
  var constOnChar = false
  for k in countdown(reversed.len - 1, 0):
    if not foldCharWord(reversed[k], charTd, brace, stars, sawChar, constOnChar):
      return false
  sawChar and stars == 1 and not constOnChar

proc mutableCharStar(tokens: seq[Tok], eqAt: int, charTd: seq[CharTd],
                     ptrTd: seq[CharTd], brace: int): bool =
  ## The declarator before `=` is `char *` with no const on the char.
  ## Parentheses around that name are the same declarator.
  let nameAt = plainName(tokens, prevSig(tokens, eqAt - 1))
  if nameAt < 0:
    return false
  mutableCharObject(tokens, nameAt, charTd, ptrTd, brace)

proc parenHides(tokens: seq[Tok], nameAt: int, charTd, ptrTd: seq[CharTd],
                brace: int): bool =
  ## A parenthesized declarator of some other type hides an outer name.
  ## A call is not a declarator.
  var i = prevSig(tokens, nameAt - 1)
  while i >= 0:
    let text = tokens[i].text
    if text in ["*", "const", "volatile", "restrict"]:
      i = prevSig(tokens, i - 1)
      continue
    if text == "(" and wrapsDeclarator(tokens, i, nameAt):
      i = prevSig(tokens, i - 1)
      continue
    if text in declWords or text in ["extern", "typedef", "inline", "register", "auto",
        "static", "signed", "unsigned"]:
      return true
    if tokens[i].kind == tkIdent and not isKeyword(text):
      return charTdKind(charTd, text, brace) >= 0 or charTdKind(ptrTd, text, brace) >= 0
    break
  false

proc declObject(tokens: seq[Tok], nameAt: int): bool =
  ## A declarator name that is not a function and not an array.
  if nameAt < 0 or nameAt >= tokens.len:
    return false
  if tokens[nameAt].kind != tkIdent or isKeyword(tokens[nameAt].text):
    return false
  if nameAt + 1 < tokens.len and tokens[nameAt + 1].text in ["(", "["]:
    return false
  var k = prevSig(tokens, nameAt - 1)
  while k >= 0:
    let text = tokens[k].text
    if text in ["*", "const", "volatile", "restrict"]:
      k = prevSig(tokens, k - 1)
      continue
    if text in declWords or text in ["extern", "typedef", "inline", "register", "auto",
        "static", "signed", "unsigned"]:
      return true
    if tokens[k].kind == tkIdent and not isKeyword(text):
      return true
    break
  false

proc parenOpen(tokens: seq[Tok], closeAt: int): int =
  ## The `(` that matches `)` at closeAt, or -1.
  result = -1
  var depth = 0
  var k = closeAt
  while k >= 0:
    if tokens[k].text == ")":
      inc depth
    elif tokens[k].text == "(":
      dec depth
      if depth == 0:
        return k
    dec k

proc noteCharParams(scope: var seq[tuple[name: string, depth: int, mutable: bool]],
                    tokens: seq[Tok], openAt, closeAt, depth: int,
                    charTd, ptrTd: seq[CharTd]) =
  ## Parameters of one function. Parentheses around the name are that
  ## parameter. A function or an array declarator is skipped.
  var nest = 0
  var idents: seq[int] = @[]
  var typed = false
  var k = openAt + 1
  while k < closeAt:
    if tokens[k].kind == tkPp:
      inc k
      continue
    let text = tokens[k].text
    if text == "(" and nest == 0:
      let close = matchDelim(tokens, k, "(", ")")
      let nameAt = if close > k: plainName(tokens, close) else: -1
      if nameAt > k and wrapsDeclarator(tokens, k, nameAt):
        idents.add(nameAt)
        typed = true
        k = close + 1
        continue
    if text == "(" or text == "[":
      inc nest
    elif (text == ")" or text == "]") and nest > 0:
      dec nest
    elif nest == 0 and text == ",":
      if typed and idents.len > 0 and not isKeyword(tokens[idents[^1]].text):
        let nameAt = idents[^1]
        scope.add((tokens[nameAt].text, depth, mutableCharObject(tokens, nameAt, charTd, ptrTd, depth)))
      idents.setLen(0)
      typed = false
    elif nest == 0 and tokens[k].kind == tkIdent:
      idents.add(k)
      if isKeyword(text) or idents.len > 1:
        typed = true
    elif nest == 0 and text == "*":
      typed = true
    inc k
  if typed and idents.len > 0 and not isKeyword(tokens[idents[^1]].text):
    let nameAt = idents[^1]
    scope.add((tokens[nameAt].text, depth, mutableCharObject(tokens, nameAt, charTd, ptrTd, depth)))

proc liveMutable(scope: seq[tuple[name: string, depth: int, mutable: bool]],
                 name: string): bool =
  ## The innermost declaration of name is a mutable `char *`.
  for i in countdown(scope.len - 1, 0):
    if scope[i].name == name:
      return scope[i].mutable
  false

proc forInitName(tokens: seq[Tok], nameAt: int): bool =
  ## The name is a declarator in `for (decl;;)`. A `;` before the `(` is
  ## the condition or the increment.
  var depth = 0
  var k = nameAt - 1
  while k >= 0:
    if tokens[k].kind == tkPp:
      dec k
      continue
    let text = tokens[k].text
    if text in [")", "]", "}"]:
      inc depth
    elif text in ["(", "[", "{"] and depth > 0:
      dec depth
    elif depth == 0 and text == "(":
      if wrapsDeclarator(tokens, k, nameAt):
        dec k
        continue
      let before = prevSig(tokens, k - 1)
      return before >= 0 and tokens[before].text == "for"
    elif depth == 0 and text in [";", "{", "}"]:
      return false
    dec k
  false

proc noteCharTypedef(charTd, ptrTd: var seq[CharTd], tokens: seq[Tok], at, brace: int) =
  ## `typedef char Name`, `typedef const char Name`, and `typedef char *Name`.
  ## A typedef already recorded here is that same specifier. Two stars and
  ## an array typedef are not recorded.
  var depth = 0
  var i = at + 1
  var sawChar = false
  var constOnChar = false
  var sawPtr = false
  var ptrPlain = false
  var stars = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text in ["(", "[", "{"]:
      inc depth
    elif text in [")", "]", "}"] and depth > 0:
      dec depth
    elif depth == 0 and (text == ";" or text == "{"):
      break
    elif depth == 0 and text == ",":
      stars = 0
    elif depth == 0 and text == "*":
      inc stars
    elif depth == 0 and text == "char" and stars == 0:
      sawChar = true
    elif depth == 0 and text == "const" and stars == 0:
      constOnChar = true
    elif depth == 0 and tokens[i].kind == tkIdent and not isKeyword(text):
      let nxt = sig(tokens, i + 1, tokens.len)
      let nxtText = if nxt < tokens.len: tokens[nxt].text else: ""
      let asChar = charTdKind(charTd, text, brace)
      let asPtr = charTdKind(ptrTd, text, brace)
      if stars == 0 and not sawChar and not sawPtr and (asChar >= 0 or asPtr >= 0) and
          nxtText notin [";", ",", "(", "["]:
        if asChar >= 0:
          sawChar = true
          if asChar == 0:
            constOnChar = true
        else:
          sawPtr = true
          ptrPlain = asPtr == 1
      elif nxtText notin ["(", "["]:
        if sawPtr and stars == 0:
          ptrTd.add((text, brace, ptrPlain))
        elif sawChar and stars == 0:
          charTd.add((text, brace, not constOnChar))
        elif sawChar and stars == 1:
          ptrTd.add((text, brace, not constOnChar))
    elif depth == 0 and text notin ["volatile", "signed", "unsigned", "inline",
        "const", "static"]:
      sawChar = false
      sawPtr = false
    inc i

proc citeStringAssign(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 7.4. A string literal assigned to a mutable `char *`,
  ## in the declaration or in a later `name = "..."`. A name after a comma
  ## shares that type. `for (char *name = "...")` is that declaration, and
  ## a later store in the braced body sees the name. Parentheses around
  ## the name are the same object. A typedef for char already declared in
  ## this file is that char. `typedef char *Name` is a mutable `char *`.
  ## A typedef of one of those names is the same type. Two stars, a
  ## declarator after a comma in a for, and a function or array declarator,
  ## stay not decided. A parameter `char *(name)`, `char (*name)`, or
  ## `CharPtr (name)` is that object. An unbraced body keeps the name
  ## until that statement ends. `else` continues it, including after
  ## a braced then.
  var scope: seq[tuple[name: string, depth: int, mutable: bool]] = @[]
  var charTd: seq[CharTd] = @[]
  var ptrTd: seq[CharTd] = @[]
  var brace = 0
  var paren = 0
  var bareFor = false
  var bareBrace = 0
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text == "{":
      let prev = prevSig(tokens, i - 1)
      var open = -1
      if prev >= 0 and tokens[prev].text == ")":
        open = parenOpen(tokens, prev)
      inc brace
      if open >= 0:
        let before = prevSig(tokens, open - 1)
        if before >= 0 and tokens[before].kind == tkIdent and
            not isKeyword(tokens[before].text):
          noteCharParams(scope, tokens, open, prev, brace, charTd, ptrTd)
      inc i
      continue
    if text == "}":
      if brace > 0:
        dec brace
      var n = scope.len
      while n > 0 and scope[n - 1].depth > brace:
        dec n
      scope.setLen(n)
      n = charTd.len
      while n > 0 and charTd[n - 1].depth > brace:
        dec n
      charTd.setLen(n)
      n = ptrTd.len
      while n > 0 and ptrTd[n - 1].depth > brace:
        dec n
      ptrTd.setLen(n)
      if bareFor and paren == 0 and (brace == 0 or brace == bareBrace):
        let nxt = sig(tokens, i + 1, tokens.len)
        if brace == 0 or nxt >= tokens.len or tokens[nxt].text != "else":
          var kept: seq[tuple[name: string, depth: int, mutable: bool]] = @[]
          for item in scope:
            if item.depth >= 0:
              kept.add(item)
          scope = kept
          bareFor = false
      inc i
      continue
    if text == "(":
      inc paren
      inc i
      continue
    if text == ")":
      if paren > 0:
        dec paren
      if paren == 0:
        let open = parenOpen(tokens, i)
        if open >= 0:
          let before = prevSig(tokens, open - 1)
          if before >= 0 and tokens[before].text == "for":
            let nxt = sig(tokens, i + 1, tokens.len)
            if nxt >= tokens.len or tokens[nxt].text != "{":
              bareFor = true
              bareBrace = brace
              for n in 0 ..< scope.len:
                if scope[n].depth > brace:
                  scope[n] = (scope[n].name, -1, scope[n].mutable)
      inc i
      continue
    if text == "typedef" and paren == 0:
      noteCharTypedef(charTd, ptrTd, tokens, i, brace)
    if paren == 0 and tokens[i].kind == tkIdent:
      let mutable = mutableCharObject(tokens, i, charTd, ptrTd, brace)
      if declObject(tokens, i) or mutable:
        scope.add((text, brace, mutable))
    elif paren > 0 and tokens[i].kind == tkIdent and not isKeyword(text) and
        forInitName(tokens, i):
      let mutable = mutableCharObject(tokens, i, charTd, ptrTd, brace)
      if declObject(tokens, i) or mutable:
        scope.add((text, brace + 1, mutable))
    if text == ";" and paren == 0 and bareFor and brace == bareBrace:
      let nxt = sig(tokens, i + 1, tokens.len)
      if nxt >= tokens.len or tokens[nxt].text != "else":
        var kept: seq[tuple[name: string, depth: int, mutable: bool]] = @[]
        for item in scope:
          if item.depth >= 0 and item.depth <= brace:
            kept.add(item)
        scope = kept
        bareFor = false
    if paren == 0 and text in [";", ",", "="]:
      let prev = prevSig(tokens, i - 1)
      if prev >= 0 and tokens[prev].text == ")":
        let wrapped = plainName(tokens, prev)
        if wrapped >= 0:
          let mutable = mutableCharObject(tokens, wrapped, charTd, ptrTd, brace)
          if mutable or parenHides(tokens, wrapped, charTd, ptrTd, brace):
            scope.add((tokens[wrapped].text, brace, mutable))
    let eqPrev = if i > 0: tokens[i - 1].text else: ""
    if text == "=" and i + 1 < tokens.len and tokens[i + 1].kind == tkStr and
        eqPrev notin ["=", "!", "+", "-", "*", "/", "%", "&", "|", "^", "<", ">"] and
        (i + 2 >= tokens.len or tokens[i + 2].text != "="):
      var cite = mutableCharStar(tokens, i, charTd, ptrTd, brace)
      if not cite:
        let nameAt = prevSig(tokens, i - 1)
        if nameAt >= 0 and tokens[nameAt].kind == tkIdent and
            not isKeyword(tokens[nameAt].text):
          let before = prevSig(tokens, nameAt - 1)
          if before < 0 or tokens[before].text notin ["*", ".", ">"]:
            cite = liveMutable(scope, tokens[nameAt].text)
      if cite:
        findings.add(path, tokens[i].line, "7.4",
          "string literal assigned to char *", true)
    inc i

proc isOctal(text: string): bool =
  ## MISRA C:2012 7.1. A leading zero with more octal digits. Zero itself is allowed.
  if text.len < 2 or text[0] != '0':
    return false
  if text[1] in {'x', 'X', 'b', 'B', '.'}:
    return false
  var i = 1
  var digits = 0
  while i < text.len and text[i] in {'0' .. '7'}:
    inc digits
    inc i
  if digits == 0:
    return false
  while i < text.len and text[i] in {'u', 'U', 'l', 'L'}:
    inc i
  i == text.len

proc returnsValue(tokens: seq[Tok], nameAt: int): bool =
  ## False when the declarator is a void function, not void*.
  var star = false
  var k = nameAt - 1
  while k >= 0:
    let text = tokens[k].text
    if text == "*":
      star = true
    elif text == "void":
      return star
    elif text == ";" or text == "{" or text == "}":
      break
    dec k
  true

proc formatSlot(name: string): int =
  ## Which argument is the format. -1 is not a format call.
  ## swprintf and vswprintf use the C99 count (buffer, length, format).
  case name
  of "printf", "wprintf", "vprintf", "vwprintf", "scanf", "wscanf", "vscanf", "vwscanf":
    0
  of "fprintf", "sprintf", "dprintf", "fwprintf", "vfprintf", "vsprintf", "vdprintf",
     "fscanf", "sscanf", "fwscanf", "swscanf", "vfscanf", "vsscanf", "vfwscanf", "vswscanf":
    1
  of "snprintf", "vsnprintf", "swprintf", "vswprintf":
    2
  else:
    -1

proc argSpan(tokens: seq[Tok], openAt, nth: int): tuple[lo, hi: int] =
  ## Tokens of argument nth inside the call whose '(' is openAt.
  result = (-1, -1)
  let close = matchDelim(tokens, openAt, "(", ")")
  if close < 0:
    return
  var depth = 0
  var arg = 0
  var start = openAt + 1
  for i in openAt + 1 ..< close:
    let text = tokens[i].text
    if text == "(" or text == "[" or text == "{":
      inc depth
    elif (text == ")" or text == "]" or text == "}") and depth > 0:
      dec depth
    elif text == "," and depth == 0:
      if arg == nth:
        return (start, i)
      inc arg
      start = i + 1
  if arg == nth:
    return (start, close)

proc argSideEffect(tokens: seq[Tok], lo, hi: int, calls: bool): bool =
  ## An increment or an assignment. A call counts when `calls` is set.
  ## `==`, `!=`, `<=`, and `>=` are quiet. `<<=` and `>>=` count.
  ## `p + + q` is not an increment when a name follows the second sign.
  ## `sizeof` and the other keywords are not calls.
  var i = lo
  while i < hi:
    let text = tokens[i].text
    let nxt = if i + 1 < hi: tokens[i + 1].text else: ""
    if (text == "+" or text == "-") and nxt == text:
      let third = if i + 2 < hi: tokens[i + 2] else: tokens[i]
      if i + 2 >= hi or not (third.kind in {tkIdent, tkNum, tkStr} or third.text == "("):
        return true
    elif text == "=":
      let prev = if i > lo: tokens[i - 1].text else: ""
      let prev2 = if i > lo + 1: tokens[i - 2].text else: ""
      if nxt == "=" or prev == "=" or prev == "!":
        discard
      elif prev in ["<", ">"] and prev2 != prev:
        discard
      else:
        return true
    elif calls and tokens[i].kind == tkIdent and nxt == "(" and not isKeyword(text):
      return true
    inc i
  false

proc citeMacros(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## 20.7, 20.11, and 20.12 on a function-like macro in this file.
  ## PRE31-C is the same-file slice: a parameter used plainly more than once,
  ## and an argument with an increment, an assignment, or a call.
  var multi = initTable[string, seq[int]]()
  for tok in tokens:
    if tok.kind != tkPp:
      continue
    let mac = macroParams(tok.text)
    if mac.name.len == 0:
      continue
    var plain = newSeq[int](mac.params.len)
    var bare = newSeq[int](mac.params.len)
    var hashed = newSeq[int](mac.params.len)
    var pasted = newSeq[int](mac.params.len)
    var both = newSeq[int](mac.params.len)
    let body = mac.body
    var i = 0
    while i < body.len:
      if body[i] == '/' and i + 1 < body.len and body[i + 1] == '/':
        break
      if body[i] == '/' and i + 1 < body.len and body[i + 1] == '*':
        i += 2
        while i + 1 < body.len and not (body[i] == '*' and body[i + 1] == '/'):
          inc i
        if i + 1 < body.len:
          i += 2
        continue
      if body[i] == '"' or body[i] == '\'':
        let quote = body[i]
        inc i
        while i < body.len and body[i] != quote:
          if body[i] == '\\' and i + 1 < body.len:
            i += 2
          else:
            inc i
        if i < body.len:
          inc i
        continue
      let ident = identAt(body, i)
      if ident.name.len == 0:
        inc i
        continue
      let at = mac.params.find(ident.name)
      if at >= 0:
        var b = i - 1
        while b >= 0 and body[b] in {' ', '\t'}:
          dec b
        let after = skipMacroSpace(body, ident.nxt)
        let hashBefore = b >= 0 and body[b] == '#' and (b == 0 or body[b - 1] != '#')
        let pasteBefore = b >= 1 and body[b] == '#' and body[b - 1] == '#'
        let pasteAfter = after + 1 < body.len and body[after] == '#' and body[after + 1] == '#'
        if hashBefore and pasteAfter:
          inc both[at]
        elif hashBefore:
          inc hashed[at]
        elif pasteBefore or pasteAfter:
          inc pasted[at]
        else:
          inc plain[at]
          let wrapped = b >= 0 and body[b] == '(' and after < body.len and body[after] == ')'
          if not wrapped:
            inc bare[at]
      i = ident.nxt
    var repeats: seq[int] = @[]
    for n, param in mac.params:
      if bare[n] > 0:
        findings.add(path, tok.line, "20.7", "parameter '" & param & "' is not in parentheses", true)
      if both[n] > 0:
        findings.add(path, tok.line, "20.11", "parameter '" & param & "' follows # and ##", true)
      if (hashed[n] > 0 or pasted[n] > 0 or both[n] > 0) and plain[n] > 0:
        findings.add(path, tok.line, "20.12", "parameter '" & param & "' is both raw and expanded", true)
      if plain[n] > 1:
        repeats.add(n)
    if repeats.len > 0:
      multi[mac.name] = repeats
  var i = 0
  while i + 1 < tokens.len:
    if tokens[i].kind == tkIdent and tokens[i + 1].text == "(" and tokens[i].text in multi:
      let open = i + 1
      for n in multi[tokens[i].text]:
        let span = argSpan(tokens, open, n)
        if span.lo >= 0 and argSideEffect(tokens, span.lo, span.hi, true):
          findings.add(path, tokens[i].line, "PRE31-C",
            "macro argument is evaluated more than once", true)
    inc i

proc literalFormat(tokens: seq[Tok], lo, hi: int): bool =
  ## A format is a literal when it is only string tokens, a wide prefix,
  ## and parentheses. Contents are not read.
  if lo < 0 or hi <= lo:
    return false
  var saw = false
  var i = lo
  while i < hi:
    if tokens[i].kind == tkStr:
      saw = true
      inc i
    elif tokens[i].kind == tkPunct and (tokens[i].text == "(" or tokens[i].text == ")"):
      inc i
    elif tokens[i].kind == tkIdent and tokens[i].text in ["L", "u", "U", "u8"] and
        i + 1 < hi and tokens[i + 1].kind == tkStr:
      saw = true
      i += 2
    else:
      return false
  saw

proc resultIgnored(tokens: seq[Tok], calleeAt, openParen: int): bool =
  ## True when a call is a statement by itself, or cast to void.
  ## An assignment or a return uses the value. A surrounding expression does too.
  let close = matchDelim(tokens, openParen, "(", ")")
  if close < 0:
    return false
  var nxt = close + 1
  while nxt < tokens.len and tokens[nxt].kind == tkPp:
    inc nxt
  if nxt >= tokens.len or tokens[nxt].text != ";":
    return false
  var depth = 0
  var k = calleeAt - 1
  while k >= 0:
    let text = tokens[k].text
    if text == ")":
      inc depth
    elif text == "(":
      if depth == 0:
        break
      dec depth
    elif depth == 0:
      if text == "=" or text == "return":
        return false
      if text == ";" or text == "{" or text == "}":
        return true
    dec k
  true

proc badSuffix(text: string): bool =
  var i = 0
  while i < text.len and text[i] in {'0' .. '9', 'a' .. 'f', 'A' .. 'F', '.', 'x', 'X', '+', '-'}:
    inc i
  while i < text.len:
    if text[i] == 'l':
      return true
    inc i
  false

proc assignEq(tokens: seq[Tok], i: int): int =
  ## Index of the `=` in an assignment that starts at i, or -1.
  ## `==`, `!=`, `<=`, and `>=` are not assignments.
  if i < 0 or i >= tokens.len:
    return -1
  let text = tokens[i].text
  let nxt = if i + 1 < tokens.len: tokens[i + 1].text else: ""
  let prev = if i > 0: tokens[i - 1].text else: ""
  if text == "=":
    if nxt == "=" or prev == "=" or prev == "!":
      return -1
    if prev in ["+", "-", "*", "/", "%", "&", "|", "^", "<", ">"]:
      return -1
    return i
  if text in ["+", "-", "*", "/", "%", "&", "|", "^"] and nxt == "=":
    if (text == "+" or text == "-" or text == "&" or text == "|") and prev == text:
      return -1
    return i + 1
  if (text == "<" or text == ">") and i + 2 < tokens.len and
      tokens[i + 1].text == text and tokens[i + 2].text == "=" and prev != text:
    return i + 2
  -1

proc enumeratorEquals(tokens: seq[Tok], eqAt: int): bool =
  ## The `=` of an enumerator is not an assignment operator.
  var depth = 0
  var i = eqAt - 1
  while i >= 0:
    let text = tokens[i].text
    if text in ["}", ")", "]"]:
      inc depth
    elif text in ["{", "(", "["] and depth > 0:
      dec depth
    elif depth == 0 and text == "{":
      var k = prevSig(tokens, i - 1)
      if k >= 0 and tokens[k].kind == tkIdent and not isKeyword(tokens[k].text):
        k = prevSig(tokens, k - 1)
      return k >= 0 and tokens[k].text == "enum"
    elif depth == 0 and text == ";":
      return false
    dec i
  false

proc initializerEquals(tokens: seq[Tok], eqAt: int): bool =
  ## The `=` that introduces a declaration initializer, not a later assignment.
  var depth = 0
  var i = eqAt - 1
  while i >= 0:
    let text = tokens[i].text
    if text in [")", "]", "}"]:
      inc depth
    elif text in ["(", "[", "{"] and depth > 0:
      dec depth
    elif depth == 0:
      if text in [";", "{", "}", "(", ")"]:
        return false
      if assignEq(tokens, i) >= 0:
        return false
      if text in declSpecs:
        return true
    dec i
  false

proc forClause(tokens: seq[Tok], openAt, at: int): int =
  ## 0 init, 1 condition, 2 increment.
  result = 0
  var depth = 0
  var k = openAt + 1
  while k < at:
    let text = tokens[k].text
    if text in ["(", "[", "{"]:
      inc depth
    elif text in [")", "]", "}"] and depth > 0:
      dec depth
    elif depth == 0 and text == ";":
      inc result
    inc k

proc assignConsumed(tokens: seq[Tok], eqAt: int): bool =
  ## Something after this assignment reads it. A following `;` or `{` does not.
  var depth = 0
  var j = eqAt + 1
  while j < tokens.len:
    let text = tokens[j].text
    if text in ["(", "[", "{"]:
      inc depth
    elif text in [")", "]", "}"] and depth > 0:
      dec depth
    elif depth == 0 and text in [")", "]", "}"]:
      let nxt = sig(tokens, j + 1, tokens.len)
      if nxt >= tokens.len:
        return false
      return tokens[nxt].text notin [";", ",", ")", "]", "}", "{", ":"]
    elif depth == 0 and (text == ";" or text == ","):
      return false
    inc j
  false

proc assignResultUsed(tokens: seq[Tok], eqAt: int): bool =
  ## MISRA C:2012 13.4. A statement, a for-init, a for-increment, and a
  ## declaration initializer discard the result. `==` is not an assignment.
  if initializerEquals(tokens, eqAt) or enumeratorEquals(tokens, eqAt):
    return false
  var depth = 0
  var crossedComma = false
  var i = eqAt - 1
  while i >= 0:
    let text = tokens[i].text
    if text in [")", "]", "}"]:
      inc depth
    elif text in ["(", "[", "{"] and depth > 0:
      dec depth
    elif depth == 0:
      if text == "[":
        return true
      if text == "(":
        let prev = prevSig(tokens, i - 1)
        if prev >= 0 and tokens[prev].text in ["if", "while", "switch", "sizeof"]:
          return true
        if prev >= 0 and tokens[prev].text == "for":
          return forClause(tokens, i, eqAt) == 1
        if prev >= 0 and tokens[prev].text == ")" :
          return true
        if prev >= 0 and tokens[prev].kind == tkIdent and not isKeyword(tokens[prev].text):
          return true
      elif text == "?" or text == "return":
        return true
      elif text == "," :
        crossedComma = true
      elif text == ";" or text == "{":
        return assignConsumed(tokens, eqAt)
      else:
        let outer = assignEq(tokens, i)
        if outer >= 0 and outer < eqAt and not crossedComma:
          return true
    dec i
  assignConsumed(tokens, eqAt)

proc citeAssignUse(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  var i = 0
  while i < tokens.len:
    let eq = assignEq(tokens, i)
    if eq >= 0:
      if assignResultUsed(tokens, eq):
        findings.add(path, tokens[eq].line, "13.4", "assignment result is used", false)
      i = eq + 1
    else:
      inc i

proc logicalKind(tokens: seq[Tok], i: int): string =
  if i + 1 >= tokens.len:
    return ""
  let a = tokens[i].text
  let b = tokens[i + 1].text
  if a == "&" and b == "&": "&&" elif a == "|" and b == "|": "||" else: ""

proc logicalRhs(tokens: seq[Tok], start: int, kind: string): int =
  var depth = 0
  var j = start
  while j < tokens.len:
    let text = tokens[j].text
    if text in ["(", "[", "{"]:
      inc depth
    elif text in [")", "]", "}"] and depth > 0:
      dec depth
    elif depth == 0:
      if text in [")", "]", "}", ";", ",", "?"]:
        return j
      if j + 1 < tokens.len:
        let pair = logicalKind(tokens, j)
        if kind == "&&" and pair.len > 0:
          return j
        if kind == "||" and pair == "||":
          return j
    inc j
  tokens.len

proc derefGroup(tokens: seq[Tok], lo, hi: int): bool =
  ## Stars, parentheses, qualifiers, and one name. The first token is `*` or `(`.
  if lo >= hi or tokens[lo].text notin ["*", "("]:
    return false
  var stars = 0
  var idents = 0
  var depth = 0
  var i = lo
  while i < hi:
    let text = tokens[i].text
    if text == "*":
      inc stars
    elif text == "(":
      inc depth
    elif text == ")":
      if depth == 0:
        return false
      dec depth
    elif text in ["const", "volatile", "restrict"]:
      discard
    elif tokens[i].kind == tkIdent and not isKeyword(text):
      inc idents
    else:
      return false
    inc i
  stars > 0 and idents == 1 and depth == 0

proc starRunCall(tokens: seq[Tok], lo, hi: int): bool =
  ## `(*name)(` , a longer run of stars, and parentheses around or between
  ## those stars. A qualifier between the stars is that call.
  var i = lo
  while i + 4 < hi:
    if tokens[i].text == "(":
      let close = matchDelim(tokens, i, "(", ")")
      if close > i and close + 1 < hi and tokens[close + 1].text == "(" and
          derefGroup(tokens, i + 1, close):
        return true
    inc i
  false

proc fileFns(tokens: seq[Tok]): HashSet[string] =
  ## A function this file declares as `name(`. A parenthesized declarator is not.
  result = initHashSet[string]()
  var i = 0
  while i + 1 < tokens.len:
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text) and
        tokens[i + 1].text == "(":
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close >= 0:
        let tail = declaratorTail(tokens, close)
        if tail == "{" or tail == "knr" or
            (tail in [";", ","] and hasSpecifier(tokens, i)):
          result.incl(tokens[i].text)
    inc i

proc parenCall(tokens: seq[Tok], lo, hi: int, fns: HashSet[string]): bool =
  ## `(name)(` when `name` is a function this file declares. `(**name)()` is not.
  var i = lo
  while i + 3 < hi:
    if tokens[i].text == "(" and
        tokens[i + 1].kind == tkIdent and
        tokens[i + 1].text in fns and
        tokens[i + 2].text == ")" and
        tokens[i + 3].text == "(":
      return true
    inc i
  false

proc citeLogical(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## 13.5. The right operand of `&&` or `||` increments, assigns, or calls.
  ## `name && call()`, `name && (*name)()`, and any longer run of stars are
  ## cited, and so is `||`. `(name)()` counts when this file declares that
  ## function. Parentheses around `call()` count. A call on the left stays
  ## quiet. Parentheses may wrap those stars or sit between them.
  ## A qualifier between the stars is that call. A name this file does not
  ## declare is not seen.
  let fns = fileFns(tokens)
  var i = 0
  while i < tokens.len:
    let kind = logicalKind(tokens, i)
    if kind.len > 0:
      let hi = logicalRhs(tokens, i + 2, kind)
      if argSideEffect(tokens, i + 2, hi, true) or starRunCall(tokens, i + 2, hi) or
          parenCall(tokens, i + 2, hi, fns):
        findings.add(path, tokens[i].line, "13.5", "logical operand has a side effect", true)
      i += 2
    else:
      inc i

proc citeSizeof(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## 13.6, and CERT EXP44-C on the same operand. The operand in parentheses.
  ## An unparenthesized operand is not seen. EXP44-C also covers `_Alignof`
  ## and `alignof`. A `_Generic` controlling expression is not seen. A call
  ## counts only when this file declares that function at file scope, since a
  ## macro such as `ElfW(Sym)` may name a type.
  var fns = initHashSet[string]()
  var macros = initHashSet[string]()
  var depth = 0
  for j, tok in tokens:
    if tok.kind == tkPp:
      let mac = macroParams(tok.text)
      if mac.name.len > 0:
        macros.incl mac.name
    elif tok.text == "{":
      inc depth
    elif tok.text == "}":
      dec depth
    elif depth == 0 and tok.kind == tkIdent and not isKeyword(tok.text) and
        j > 0 and j + 1 < tokens.len and tokens[j + 1].text == "(" and
        (tokens[j - 1].text == "*" or (tokens[j - 1].kind == tkIdent and
          tokens[j - 1].text notin ["return", "sizeof", "case"])):
      let close = matchDelim(tokens, j + 1, "(", ")")
      if close > 0 and close + 1 < tokens.len and tokens[close + 1].text in [";", "{", ","]:
        fns.incl tok.text
  proc effect(lo, hi: int): bool =
    if argSideEffect(tokens, lo, hi, false):
      return true
    for m in lo ..< hi:
      if tokens[m].kind == tkIdent and tokens[m].text in fns and
          tokens[m].text notin macros and m + 1 < hi and tokens[m + 1].text == "(" and
          not (m > 0 and tokens[m - 1].text in [".", ">"]):
        return true
  var i = 0
  while i < tokens.len:
    let word = tokens[i].text
    if word in ["sizeof", "_Alignof", "alignof"]:
      let nxt = sig(tokens, i + 1, tokens.len)
      if nxt < tokens.len and tokens[nxt].text == "(":
        let close = matchDelim(tokens, nxt, "(", ")")
        if close > nxt and effect(nxt + 1, close):
          if word == "sizeof":
            findings.add(path, tokens[i].line, "13.6", "sizeof operand has a side effect", true)
          findings.add(path, tokens[i].line, "EXP44-C", "operand is never evaluated but has a side effect", true)
    inc i

proc citeSelectionAssign(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## CERT EXP45-C. The whole condition of `if` or `switch` is an assignment,
  ## once redundant outer parentheses are stripped. `if (a = b)`,
  ## `if ((a = b))`, and `switch (a += 1)` are cited. `if ((a = b) != 0)` and
  ## `a == b` are quiet. `while` and `for` are not seen.
  var i = 0
  while i < tokens.len:
    if tokens[i].text in ["if", "switch"] and tokens[i].kind == tkIdent:
      let open = sig(tokens, i + 1, tokens.len)
      if open < tokens.len and tokens[open].text == "(":
        var lo = open + 1
        var hi = matchDelim(tokens, open, "(", ")")
        if hi > open:
          while lo < hi and tokens[lo].text == "(" and matchDelim(tokens, lo, "(", ")") == hi - 1:
            inc lo
            dec hi
          var depth = 0
          var comma = false
          for k in lo ..< hi:
            let text = tokens[k].text
            if text in ["(", "[", "{"]:
              inc depth
            elif text in [")", "]", "}"]:
              dec depth
            elif depth == 0 and text == ",":
              comma = true
          depth = 0
          var k = if comma: hi else: lo
          while k < hi:
            let text = tokens[k].text
            if tokens[k].kind != tkPp:
              if text in ["(", "[", "{"]:
                inc depth
              elif text in [")", "]", "}"]:
                dec depth
              elif depth == 0 and text == "?":
                break
              elif depth == 0 and assignEq(tokens, k) >= 0:
                findings.add(path, tokens[i].line, "EXP45-C",
                  "assignment is the whole selection condition", true)
                break
            inc k
    inc i

proc citeMacroDirective(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## CERT PRE32-C. A preprocessor directive between the parentheses of a call
  ## to a function-like macro defined in this file, or to `memcpy`, `memmove`,
  ## `memset`, `strcpy`, or `printf`, which a library may implement as a macro.
  var macros = initHashSet[string]()
  for tok in tokens:
    if tok.kind == tkPp:
      let mac = macroParams(tok.text)
      if mac.name.len > 0:
        macros.incl(mac.name)
  var i = 0
  while i + 1 < tokens.len:
    if tokens[i].kind == tkIdent and tokens[i + 1].text == "(" and
        (tokens[i].text in macros or
         tokens[i].text in ["memcpy", "memmove", "memset", "strcpy", "printf"]):
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close > i + 1:
        for k in i + 2 ..< close:
          if tokens[k].kind == tkPp:
            findings.add(path, tokens[i].line, "PRE32-C",
              "preprocessor directive inside a macro call", true)
            if tokens[i].text in macros:
              findings.add(path, tokens[i].line, "20.6",
                "preprocessor directive inside a macro argument", true)
            break
    inc i

proc cutDirectiveComment(text: string): string =
  result = ""
  var i = 0
  var quote = false
  var angle = 0
  while i < text.len:
    let c = text[i]
    if quote:
      result.add c
      if c == '"':
        quote = false
      inc i
      continue
    if c == '"':
      quote = true
      result.add c
    elif c == '<':
      inc angle
      result.add c
    elif c == '>' and angle > 0:
      dec angle
      result.add c
    elif angle == 0 and c == '/' and i + 1 < text.len and text[i + 1] == '/':
      break
    elif angle == 0 and c == '/' and i + 1 < text.len and text[i + 1] == '*':
      i += 2
      while i + 1 < text.len and not (text[i] == '*' and text[i + 1] == '/'):
        inc i
      if i + 1 < text.len:
        i += 2
      continue
    else:
      result.add c
    inc i
  result = result.strip()

proc badHeaderName(name: string): bool =
  if '\'' in name or '"' in name or '\\' in name:
    return true
  var i = 0
  while i + 1 < name.len:
    if name[i] == '/' and (name[i + 1] == '/' or name[i + 1] == '*'):
      return true
    inc i
  false

proc citeIncludes(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## 20.2 a forbidden character in the header name.
  ## 20.3 the directive is not <name> or "name".
  for tok in tokens:
    if tok.kind != tkPp or directiveWord(tok.text) != "include":
      continue
    let rest = cutDirectiveComment(afterDirective(tok.text))
    if rest.len >= 2 and ((rest[0] == '<' and rest[^1] == '>') or
        (rest[0] == '"' and rest[^1] == '"')):
      let name = rest[1 ..< rest.len - 1]
      if badHeaderName(name):
        findings.add(path, tok.line, "20.2", "header name '" & name & "'", true)
    else:
      findings.add(path, tok.line, "20.3", "include is not a header name", true)

proc macroEndsSemi(body: string): bool =
  var i = 0
  var last = ' '
  while i < body.len:
    if body[i] in {' ', '\t'}:
      inc i
      continue
    if body[i] == '/' and i + 1 < body.len and body[i + 1] == '/':
      break
    if body[i] == '/' and i + 1 < body.len and body[i + 1] == '*':
      i += 2
      while i + 1 < body.len and not (body[i] == '*' and body[i + 1] == '/'):
        inc i
      if i + 1 < body.len:
        i += 2
      continue
    if body[i] == '"' or body[i] == '\'':
      let quote = body[i]
      last = quote
      inc i
      while i < body.len and body[i] != quote:
        if body[i] == '\\' and i + 1 < body.len:
          i += 2
        else:
          inc i
      if i < body.len:
        inc i
      continue
    last = body[i]
    inc i
  last == ';'

proc statementJumps(tokens: seq[Tok], lo, hi: int): bool =
  let how = clauseEnd(tokens, lo, hi)
  how == ceJump or how == ceBreak

proc labelStart(tokens: seq[Tok], i, hi: int): bool =
  if i >= hi:
    return false
  if tokens[i].text == "case" or tokens[i].text == "default":
    return true
  tokens[i].kind == tkIdent and i + 1 < hi and tokens[i + 1].text == ":"

proc hasGotoLabel(tokens: seq[Tok], lo, hi: int): bool =
  ## An identifier label a goto can enter. A case label is not one of those.
  ## A colon in `a ? b : c` is not one either.
  var k = lo
  var paren = 0
  while k < hi:
    let text = tokens[k].text
    if text == "(" or text == "[":
      inc paren
    elif text == ")" or text == "]":
      if paren > 0: dec paren
    elif paren == 0 and tokens[k].kind == tkIdent and k + 1 < hi and tokens[k + 1].text == ":":
      let prev = prevSig(tokens, k - 1)
      if prev < lo or tokens[prev].text in ["{", ";", "}"]:
        return true
    inc k
  false

proc citeReach(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int)

proc walkInner(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  var k = lo
  var paren = 0
  while k < hi:
    let text = tokens[k].text
    if text == "(" or text == "[":
      inc paren
    elif text == ")" or text == "]":
      if paren > 0: dec paren
    elif paren == 0 and text == "{":
      let close = matchDelim(tokens, k, "{", "}")
      if close < 0:
        return
      citeReach(findings, path, tokens, k + 1, close)
      k = close + 1
      continue
    inc k

proc conditionalDirective(text: string): bool =
  directiveWord(text) in ["if", "ifdef", "ifndef", "elif", "else", "endif"]

proc citeReach(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## MISRA C:2012 2.1. A statement after a jump in the same block, before a label.
  ## A goto label is an entry. A conditional directive starts a branch this
  ## walk cannot choose, so the dead flag clears. A value is not seen.
  var k = lo
  var dead = false
  while k < hi:
    while k < hi and tokens[k].kind == tkPp:
      if conditionalDirective(tokens[k].text):
        dead = false
      inc k
    if k >= hi:
      break
    if labelStart(tokens, k, hi):
      dead = false
      if tokens[k].text == "case" or tokens[k].text == "default":
        k = afterLabel(tokens, k, hi)
      else:
        k += 2
      continue
    if tokens[k].text == "{":
      let close = matchDelim(tokens, k, "{", "}")
      if close < 0:
        break
      citeReach(findings, path, tokens, k + 1, close)
      let entry = hasGotoLabel(tokens, k + 1, close)
      if dead and not entry:
        findings.add(path, tokens[k].line, "2.1", "unreachable code", true)
        k = close + 1
        continue
      dead = statementJumps(tokens, k, close + 1)
      k = close + 1
      continue
    if dead:
      findings.add(path, tokens[k].line, "2.1", "unreachable code", true)
      k = skipStmt(tokens, k, hi)
      continue
    let n = skipStmt(tokens, k, hi)
    walkInner(findings, path, tokens, k, n)
    dead = statementJumps(tokens, k, n)
    k = n

proc invariantSpan(tokens: seq[Tok], lo, hi: int): bool =
  ## True when the span is a numeric literal, with parentheses and a sign.
  var k = lo
  var depth = 0
  var saw = false
  while k < hi:
    k = sig(tokens, k, hi)
    if k >= hi:
      break
    let text = tokens[k].text
    if text == "(":
      if saw:
        return false
      inc depth
    elif text == ")":
      if depth == 0:
        return false
      dec depth
    elif not saw and (text == "+" or text == "-"):
      discard
    elif not saw and tokens[k].kind == tkNum:
      saw = true
    else:
      return false
    inc k
  saw and depth == 0

proc citeInvariant(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## MISRA C:2012 14.3. The controlling expression is a numeric literal.
  ## An empty for-condition is not an expression. A folded value is citeKnown.
  var i = lo
  while i < hi:
    let word = tokens[i].text
    if word == "if" or word == "while" or word == "switch":
      let paren = sig(tokens, i + 1, hi)
      if paren < hi and tokens[paren].text == "(":
        let close = matchDelim(tokens, paren, "(", ")")
        if close > paren and invariantSpan(tokens, paren + 1, close):
          findings.add(path, tokens[i].line, "14.3", "controlling expression is invariant", true)
    elif word == "for":
      let paren = sig(tokens, i + 1, hi)
      if paren < hi and tokens[paren].text == "(":
        let close = matchDelim(tokens, paren, "(", ")")
        if close > paren:
          var depth = 0
          var semis: seq[int] = @[]
          var k = paren + 1
          while k < close:
            if tokens[k].text == "(":
              inc depth
            elif tokens[k].text == ")":
              if depth > 0: dec depth
            elif depth == 0 and tokens[k].text == ";":
              semis.add(k)
            inc k
          if semis.len >= 2 and invariantSpan(tokens, semis[0] + 1, semis[1]):
            findings.add(path, tokens[i].line, "14.3", "controlling expression is invariant", true)
    inc i

proc forCounterFloat(tokens: seq[Tok], openAt, closeAt: int): bool =
  ## The for-init writes float or double on the counter, and the counter is not a pointer.
  var depth = 0
  var semi = -1
  var k = openAt + 1
  while k < closeAt:
    if tokens[k].text == "(":
      inc depth
    elif tokens[k].text == ")":
      if depth > 0: dec depth
    elif depth == 0 and tokens[k].text == ";":
      semi = k
      break
    inc k
  if semi < 0:
    return false
  var sawType = false
  var sawStar = false
  var beforeEq = true
  k = openAt + 1
  while k < semi:
    let text = tokens[k].text
    if text == "=":
      beforeEq = false
    elif beforeEq and (text == "float" or text == "double"):
      sawType = true
    elif beforeEq and text == "*":
      sawStar = true
    inc k
  sawType and not sawStar

proc citeFloatFor(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## MISRA C:2012 14.1 and CERT FLP30-C. The for-init says float or double.
  ## A typedef, and a counter declared outside the for, are not seen.
  var i = lo
  while i < hi:
    if tokens[i].text == "for":
      let paren = sig(tokens, i + 1, hi)
      if paren < hi and tokens[paren].text == "(":
        let close = matchDelim(tokens, paren, "(", ")")
        if close > paren and forCounterFloat(tokens, paren, close):
          findings.add(path, tokens[i].line, "14.1", "loop counter has floating type", true)
          findings.add(path, tokens[i].line, "FLP30-C", "floating loop counter", true)
    inc i

proc citeMacroSemi(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## CERT PRE11-C. A semicolon inside a string or a character constant is quiet.
  for tok in tokens:
    if tok.kind == tkPp and directiveWord(tok.text) == "define" and
        macroEndsSemi(defineBody(tok.text)):
      let name = defineName(tok.text)
      findings.add(path, tok.line, "PRE11-C", "macro '" & name & "' ends with a semicolon", true)

type Lit = object
  base: int
  value: uint64
  uSuffix: bool
  lSuffix: bool
  ok: bool

proc literalBits(text: string): Lit =
  ## An integer token, or ok false when it is a float or not a constant.
  if text.len == 0 or '.' in text or 'e' in text or 'E' in text or
      'p' in text or 'P' in text or 'f' in text or 'F' in text:
    return
  var i = 0
  var base = 10
  if text.len > 2 and text[0] == '0' and text[1] in {'x', 'X'}:
    base = 16
    i = 2
  elif text.len > 1 and text[0] == '0':
    base = 8
    i = 1
  elif text[0] in {'1' .. '9'}:
    base = 10
  else:
    return
  var n: uint64 = 0
  var saw = false
  while i < text.len:
    let c = text[i]
    var d = -1
    if c in {'0' .. '9'}:
      d = ord(c) - ord('0')
    elif c in {'a' .. 'f'}:
      d = ord(c) - ord('a') + 10
    elif c in {'A' .. 'F'}:
      d = ord(c) - ord('A') + 10
    elif c in {'u', 'U', 'l', 'L'}:
      break
    else:
      return
    if d < 0 or d >= base:
      return
    if n > (high(uint64) - uint64(d)) div uint64(base):
      return
    n = n * uint64(base) + uint64(d)
    saw = true
    inc i
  if not saw:
    return
  var u = false
  var ell = false
  while i < text.len:
    if text[i] in {'u', 'U'}:
      u = true
    elif text[i] in {'l', 'L'}:
      ell = true
    else:
      return
    inc i
  Lit(base: base, value: n, uSuffix: u, lSuffix: ell, ok: true)

proc citeUnsigned(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 7.2. An unsuffixed octal or hex constant whose type is
  ## unsigned on both LP64 and LLP64. A `u` is already quiet. A decimal
  ## constant, and a long suffix in the 32-bit unsigned range, stay not
  ## decided because the width of long is not one width.
  const intMax = 2147483647'u64
  const uintMax = 4294967295'u64
  const llMax = 9223372036854775807'u64
  for tok in tokens:
    if tok.kind != tkNum:
      continue
    let lit = literalBits(tok.text)
    if not lit.ok or lit.uSuffix or lit.base == 10:
      continue
    let small = lit.value > intMax and lit.value <= uintMax
    let huge = lit.value > llMax
    let hit = if lit.lSuffix: huge else: small or huge
    if hit:
      findings.add(path, tok.line, "7.2", "constant '" & tok.text & "' has no u suffix", true)

proc citeTrigraphs(findings: var seq[Finding], path, src: string) =
  ## MISRA C:2012 4.2. A trigraph is replaced before strings and comments exist.
  const arms = {'=', '(', '/', ')', '\'', '<', '!', '>', '-'}
  var line = 1
  var i = 0
  while i < src.len:
    if src[i] == '\n':
      inc line
      inc i
    elif i + 2 < src.len and src[i] == '?' and src[i + 1] == '?' and src[i + 2] in arms:
      findings.add(path, line, "4.2", "trigraph '??" & src[i + 2] & "'", false)
      i += 3
    else:
      inc i

proc citeStaticBound(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 17.6. static sits between the brackets of an array declarator.
  var i = 0
  while i + 1 < tokens.len:
    if tokens[i].text == "[" and tokens[i + 1].text == "static":
      findings.add(path, tokens[i].line, "17.6", "static between []", true)
    inc i

proc citeShifts(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 12.2 and CERT INT34-C. A literal count below 0 or at least 64
  ## does not fit in any standard integer. Any other count needs the left
  ## operand's width. A shift written in a macro is one directive, not seen.
  var i = 0
  while i < tokens.len:
    let text = tokens[i].text
    if (text == "<" or text == ">") and i + 1 < tokens.len and tokens[i + 1].text == text:
      var k = i + 2
      if k < tokens.len and tokens[k].text == "=":
        inc k
      var neg = false
      var depth = 0
      while k < tokens.len:
        if (tokens[k].text == "+" or tokens[k].text == "-") and
            not (k + 1 < tokens.len and tokens[k + 1].text == "="):
          if tokens[k].text == "-":
            neg = not neg
          inc k
        elif tokens[k].text == "(":
          inc depth
          inc k
        else:
          break
      if k < tokens.len and tokens[k].kind == tkNum:
        var closed = 0
        var c = k + 1
        while closed < depth and c < tokens.len and tokens[c].text == ")":
          inc closed
          inc c
        let lit = literalBits(tokens[k].text)
        if closed == depth and lit.ok and ((neg and lit.value > 0) or lit.value >= 64):
          findings.add(path, tokens[i].line, "12.2", "shift count is out of range", true)
          findings.add(path, tokens[i].line, "INT34-C", "shift count is out of range", true)
    inc i

const
  chObj = 1
  chPtr = 2
  chOther = 3

type IoScope = ref object
  aggregate: bool
  names: Table[string, int]

proc held(scopes: seq[IoScope], name: string): int =
  var i = scopes.len - 1
  while i >= 0:
    if name in scopes[i].names:
      return scopes[i].names[name]
    dec i
  0

proc noteChars(scopes: var seq[IoScope], tokens: seq[Tok], at, hi: int) =
  ## Record names declared from this `char`. A function and a cast are skipped.
  if scopes.len == 0 or scopes[^1].aggregate:
    return
  var k = at + 1
  while k < hi:
    var stars = 0
    while k < hi and tokens[k].text in ["*", "const", "volatile", "restrict"]:
      if tokens[k].text == "*":
        inc stars
      inc k
    if k >= hi or tokens[k].text == "(" or tokens[k].text == ")" or tokens[k].kind != tkIdent:
      return
    let name = tokens[k].text
    inc k
    var isArray = k < hi and tokens[k].text == "["
    if k < hi and tokens[k].text == "(":
      scopes[^1].names[name] = chOther
    elif stars == 0:
      scopes[^1].names[name] = chObj
    elif stars == 1 and not isArray:
      scopes[^1].names[name] = chPtr
    else:
      scopes[^1].names[name] = chOther
    var depth = 0
    while k < hi:
      if tokens[k].text == "(" or tokens[k].text == "[":
        inc depth
      elif tokens[k].text == ")" or tokens[k].text == "]":
        if depth > 0: dec depth
      elif depth == 0 and (tokens[k].text == "," or tokens[k].text == ";"):
        break
      inc k
    if k >= hi or tokens[k].text == ";":
      return
    inc k

proc citeStore(findings: var seq[Finding], path: string, tokens: seq[Tok],
               scopes: seq[IoScope], callAt, lo: int) =
  if callAt + 1 >= tokens.len or tokens[callAt + 1].text != "(":
    return
  var k = callAt - 1
  if k >= lo and tokens[k].text == ")":
    var depth = 1
    dec k
    while k >= lo and depth > 0:
      if tokens[k].text == ")":
        inc depth
      elif tokens[k].text == "(":
        dec depth
      dec k
  if k < lo or tokens[k].text != "=":
    return
  if (k > lo and tokens[k - 1].text == "=") or
      (k + 1 < tokens.len and tokens[k + 1].text == "="):
    return
  var lhs = k - 1
  var deref = false
  if lhs >= lo and tokens[lhs].text == "]":
    var depth = 1
    dec lhs
    while lhs >= lo and depth > 0:
      if tokens[lhs].text == "]":
        inc depth
      elif tokens[lhs].text == "[":
        dec depth
      if depth > 0:
        dec lhs
    dec lhs
  elif lhs > lo and tokens[lhs].kind == tkIdent and tokens[lhs - 1].text == "*":
    deref = true
  if lhs < lo or tokens[lhs].kind != tkIdent:
    return
  let kind = held(scopes, tokens[lhs].text)
  let intoChar = (kind == chObj and not deref) or (kind == chPtr and deref) or
    (kind == chPtr and lhs > lo and tokens[lhs + 1].text == "[") or
    (kind == chObj and lhs + 1 < tokens.len and tokens[lhs + 1].text == "[")
  if intoChar:
    findings.add(path, tokens[callAt].line, "FIO34-C", "character read stored in a char", true)

proc noteInts(ints: var HashSet[string], tokens: seq[Tok], at, hi: int) =
  ## Integer objects declared from this type word. A pointer, a function,
  ## and an array are not the return value.
  var k = at + 1
  while k < hi:
    var stars = 0
    while k < hi and tokens[k].text in ["*", "const", "volatile", "restrict",
        "int", "short", "long", "signed", "unsigned"]:
      if tokens[k].text == "*":
        inc stars
      inc k
    if k >= hi or tokens[k].kind != tkIdent or isKeyword(tokens[k].text):
      return
    let name = tokens[k].text
    inc k
    if stars == 0 and not (k < hi and tokens[k].text in ["(", "["]):
      ints.incl(name)
    var depth = 0
    while k < hi:
      if tokens[k].text == "(" or tokens[k].text == "[":
        inc depth
      elif (tokens[k].text == ")" or tokens[k].text == "]") and depth > 0:
        dec depth
      elif depth == 0 and (tokens[k].text == "," or tokens[k].text == ";"):
        break
      inc k
    if k >= hi or tokens[k].text == ";":
      return
    inc k

proc plainDest(tokens: seq[Tok], callAt, lo: int): string =
  ## The simple name in `name = callee(`. A store through `*` or `[]` is empty.
  result = ""
  if callAt + 1 >= tokens.len or tokens[callAt + 1].text != "(":
    return
  var k = callAt - 1
  if k >= lo and tokens[k].text == ")":
    var depth = 1
    dec k
    while k >= lo and depth > 0:
      if tokens[k].text == ")":
        inc depth
      elif tokens[k].text == "(":
        dec depth
      dec k
  if k < lo or tokens[k].text != "=":
    return
  if (k > lo and tokens[k - 1].text == "=") or
      (k + 1 < tokens.len and tokens[k + 1].text == "="):
    return
  let lhs = k - 1
  if lhs < lo or tokens[lhs].kind != tkIdent or isKeyword(tokens[lhs].text):
    return
  if lhs > lo and tokens[lhs - 1].text in ["*", ".", ">"]:
    return
  if lhs + 1 < tokens.len and tokens[lhs + 1].text == "[":
    return
  return tokens[lhs].text

proc isIntName(ints: seq[HashSet[string]], name: string): bool =
  var i = ints.len - 1
  while i >= 0:
    if name in ints[i]:
      return true
    dec i
  false

proc citeCharIo(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## CERT FIO34-C. getc, getchar, or fgetc stored into a char this function declares.
  ## `ch = n` is the same store when `n` is an integer that still holds that return.
  ## A typedef, a declaration in another file, and a call through a pointer stay not decided.
  var scopes = @[IoScope(aggregate: false, names: initTable[string, int]())]
  var ints = @[initHashSet[string]()]
  var fresh = initHashSet[string]()
  var pending = false
  var paren = 0
  var k = lo
  while k < hi:
    if tokens[k].kind == tkPp:
      fresh.clear()
      inc k
      continue
    let text = tokens[k].text
    if text == "(":
      if paren == 0 and k > lo and tokens[k - 1].kind == tkIdent and
          not isKeyword(tokens[k - 1].text) and
          tokens[k - 1].text notin ["getc", "getchar", "fgetc"]:
        fresh.clear()
      inc paren
    elif text == ")" and paren > 0:
      dec paren
    elif paren == 0 and text == "{":
      scopes.add(IoScope(aggregate: pending, names: initTable[string, int]()))
      ints.add(initHashSet[string]())
      fresh.clear()
      pending = false
    elif paren == 0 and text == "}":
      if scopes.len > 1:
        scopes.setLen(scopes.len - 1)
      if ints.len > 1:
        ints.setLen(ints.len - 1)
      fresh.clear()
      pending = false
    elif paren == 0 and text == ";":
      pending = false
    elif paren == 0 and text in ["struct", "union", "enum"]:
      pending = true
    elif text == "char":
      noteChars(scopes, tokens, k, hi)
    elif text in ["int", "short", "long", "signed", "unsigned"]:
      if not pending and not scopes[^1].aggregate:
        noteInts(ints[^1], tokens, k, hi)
    elif text in ["getc", "getchar", "fgetc"]:
      citeStore(findings, path, tokens, scopes, k, lo)
      let dest = plainDest(tokens, k, lo)
      if dest.len > 0 and isIntName(ints, dest):
        fresh.incl(dest)
    elif text in ["if", "for", "while", "do", "switch", "goto",
                  "break", "continue", "case", "default"]:
      fresh.clear()
    elif paren == 0 and tokens[k].kind == tkIdent and not isKeyword(text) and
        k + 1 < hi and tokens[k + 1].text == "=" and assignEq(tokens, k + 1) == k + 1:
      let before = prevSig(tokens, k - 1)
      if before < lo or tokens[before].text notin ["*", ".", ">"]:
        if k + 3 < hi and tokens[k + 2].kind == tkIdent and
            not isKeyword(tokens[k + 2].text) and
            tokens[k + 3].text in [";", ","] and tokens[k + 2].text in fresh:
          if held(scopes, text) == chObj and text != tokens[k + 2].text:
            findings.add(path, tokens[k].line, "FIO34-C",
              "character read stored in a char", true)
          elif isIntName(ints, text):
            fresh.incl(text)
          elif text in fresh:
            fresh.excl(text)
        elif text in fresh:
          fresh.excl(text)
    inc k

proc citeLexical(findings: var seq[Finding], path, src: string) =
  ## MISRA C:2012 3.1, 3.2, and 4.1. Comment markers in the raw file, a
  ## backslash that continues a // comment, and an escape that runs into the
  ## end of its literal or past three octal digits.
  let n = src.len
  var line = 1
  var i = 0
  while i < n:
    if src[i] == '\n':
      inc line
      inc i
      continue
    if src[i] == '/' and i + 1 < n and src[i + 1] == '/':
      i += 2
      while i < n:
        if src[i] == '\\' and i + 1 < n and src[i + 1] == '\n':
          findings.add(path, line, "3.2", "line splice in a // comment", true)
          inc line
          i += 2
          continue
        if src[i] == '\\' and i + 2 < n and src[i + 1] == '\r' and src[i + 2] == '\n':
          findings.add(path, line, "3.2", "line splice in a // comment", true)
          inc line
          i += 3
          continue
        if src[i] == '\n':
          inc line
          inc i
          break
        if src[i] == '/' and i + 1 < n and (src[i + 1] == '/' or src[i + 1] == '*'):
          let mark = if src[i + 1] == '/': "//" else: "/*"
          findings.add(path, line, "3.1", "comment contains '" & mark & "'", true)
          i += 2
          continue
        inc i
      continue
    if src[i] == '/' and i + 1 < n and src[i + 1] == '*':
      i += 2
      while i < n:
        if src[i] == '\n':
          inc line
          inc i
          continue
        if src[i] == '*' and i + 1 < n and src[i + 1] == '/':
          i += 2
          break
        if src[i] == '/' and i + 1 < n and (src[i + 1] == '/' or src[i + 1] == '*'):
          let mark = if src[i + 1] == '/': "//" else: "/*"
          findings.add(path, line, "3.1", "comment contains '" & mark & "'", true)
          i += 2
          continue
        inc i
      continue
    if src[i] == '"' or src[i] == '\'':
      let closer = src[i]
      inc i
      while i < n:
        if src[i] == '\n':
          break
        if src[i] != '\\':
          if src[i] == closer:
            inc i
            break
          inc i
          continue
        var j = i + 1
        if j < n and src[j] == '\r':
          inc j
        if j < n and src[j] == '\n':
          inc line
          i = j + 1
          continue
        if j < n and src[j] in {'x', 'X'}:
          var k = j + 1
          var digits = 0
          while k < n and src[k] in {'0' .. '9', 'a' .. 'f', 'A' .. 'F'}:
            inc digits
            inc k
          if digits > 0 and (k >= n or src[k] == closer):
            findings.add(path, line, "4.1", "hex escape is not terminated", true)
          i = if digits > 0: k else: j + 1
          continue
        if j < n and src[j] in {'0' .. '7'}:
          var k = j
          var digits = 0
          while digits < 3 and k < n and src[k] in {'0' .. '7'}:
            inc digits
            inc k
          if k < n and src[k] in {'0' .. '7'}:
            findings.add(path, line, "4.1", "octal escape is not terminated", true)
          i = k
          continue
        i = if j < n: j + 1 else: n
      continue
    inc i

proc citeInline(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 8.10. inline with no static on the same declaration.
  ## static inside the parameter list does not count.
  var i = 0
  while i < tokens.len:
    if tokens[i].text == "inline":
      var lo = i
      var depth = 0
      while lo > 0:
        let text = tokens[lo - 1].text
        if depth == 0 and (text == ";" or text == "{" or text == "}"):
          break
        if text == ")" or text == "]":
          inc depth
        elif (text == "(" or text == "[") and depth > 0:
          dec depth
        dec lo
      var hi = i
      depth = 0
      while hi < tokens.len:
        let text = tokens[hi].text
        if depth == 0 and (text == ";" or text == "{"):
          break
        if text == "(" or text == "[":
          inc depth
        elif (text == ")" or text == "]") and depth > 0:
          dec depth
        inc hi
      var saw = false
      depth = 0
      var k = lo
      while k < hi:
        let text = tokens[k].text
        if text == "(" or text == "[":
          inc depth
        elif (text == ")" or text == "]") and depth > 0:
          dec depth
        elif depth == 0 and text == "static":
          saw = true
        inc k
      if not saw:
        findings.add(path, tokens[i].line, "8.10", "inline without static", true)
    inc i

proc exprClass(tokens: seq[Tok], openAt, closeAt: int): string =
  ## "bool" when the loosest operator is equality, relational, &&, ||, or !.
  ## "scalar" when that operator is arithmetic, bitwise, shift, assignment,
  ## comma, or ?:, or when the expression is only a numeric literal.
  ## "bare" when it is a name, a call, or a member. "empty" when there is none.
  var lo = openAt + 1
  var hi = closeAt
  var changed = true
  while changed and lo < hi:
    changed = false
    if tokens[lo].text == "(" and tokens[hi - 1].text == ")":
      if matchDelim(tokens, lo, "(", ")") == hi - 1:
        inc lo
        dec hi
        changed = true
  var depth = 0
  var best = -1
  var bestBool = false
  var i = lo
  while i < hi:
    if tokens[i].text == "(" or tokens[i].text == "[":
      inc depth
      inc i
      continue
    if (tokens[i].text == ")" or tokens[i].text == "]") and depth > 0:
      dec depth
      inc i
      continue
    if depth != 0:
      inc i
      continue
    let t = tokens[i].text
    let nxt = if i + 1 < hi: tokens[i + 1].text else: ""
    var loose = -1
    var isBool = false
    var eat = 1
    if t == "-" and nxt == ">":
      if i > lo and tokens[i - 1].text == "-":
        loose = 2
      else:
        eat = 2
    elif t == ".":
      discard
    elif t == ",":
      loose = 13
    elif t == "?" or t == ":":
      loose = 12
    elif t == "=" and nxt == "=":
      loose = 5
      isBool = true
      eat = 2
    elif t == "=":
      loose = 14
    elif t == "|" and nxt == "|":
      loose = 10
      isBool = true
      eat = 2
    elif t == "|":
      loose = 8
    elif t == "&" and nxt == "&":
      loose = 9
      isBool = true
      eat = 2
    elif t == "&":
      loose = 6
    elif t == "^":
      loose = 7
    elif t == "!" and nxt == "=":
      loose = 5
      isBool = true
      eat = 2
    elif t == "!":
      loose = 0
      isBool = true
    elif (t == "<" or t == ">") and nxt == t:
      loose = 3
      eat = 2
    elif (t == "<" or t == ">") and nxt == "=":
      loose = 4
      isBool = true
      eat = 2
    elif t == "<" or t == ">":
      loose = 4
      isBool = true
    elif nxt == "=" and t in ["+", "-", "*", "/", "%", "^"]:
      loose = 14
      eat = 2
    elif t == "+" or t == "-":
      loose = 2
    elif t == "*" or t == "/" or t == "%":
      loose = 1
    elif t == "~":
      loose = 0
    if loose > best:
      best = loose
      bestBool = isBool
    i += eat
  if best >= 0:
    return if bestBool: "bool" else: "scalar"
  var nums = 0
  var other = 0
  var depth2 = 0
  var j = lo
  while j < hi:
    if tokens[j].text == "(" or tokens[j].text == "[":
      inc depth2
    elif (tokens[j].text == ")" or tokens[j].text == "]") and depth2 > 0:
      dec depth2
    elif depth2 == 0 and tokens[j].kind != tkPp:
      if tokens[j].kind == tkNum:
        inc nums
      else:
        inc other
    inc j
  if nums == 0 and other == 0:
    return "empty"
  if other == 0:
    return "scalar"
  "bare"

proc rootBoolean(tokens: seq[Tok], openAt, closeAt: int): bool =
  exprClass(tokens, openAt, closeAt) == "bool"

proc forCondition(tokens: seq[Tok], openAt, closeAt: int): tuple[lo, hi: int] =
  ## The middle clause of `for (init; cond; step)`.
  result = (lo: -1, hi: -1)
  var depth = 0
  var semis: seq[int] = @[]
  for k in openAt + 1 ..< closeAt:
    let text = tokens[k].text
    if text == "(" or text == "[":
      inc depth
    elif (text == ")" or text == "]") and depth > 0:
      dec depth
    elif depth == 0 and text == ";":
      semis.add(k)
  if semis.len >= 2:
    result = (lo: semis[0], hi: semis[1])

proc citeBoolCtrl(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 14.4. The controlling expression of if, while, or for is
  ## not boolean. A comparison, &&, ||, and ! are quiet. A name, a call, and
  ## a member stay not decided. `for (;;)` has no expression.
  var i = 0
  while i < tokens.len:
    let word = tokens[i].text
    if word in ["if", "while", "for"]:
      let paren = sig(tokens, i + 1, tokens.len)
      if paren < tokens.len and tokens[paren].text == "(":
        let close = matchDelim(tokens, paren, "(", ")")
        if close > paren:
          var lo = paren
          var hi = close
          if word == "for":
            let mid = forCondition(tokens, paren, close)
            lo = mid.lo
            hi = mid.hi
          if lo >= 0 and hi > lo:
            let kind = exprClass(tokens, lo, hi)
            if kind == "scalar":
              findings.add(path, tokens[i].line, "14.4",
                "controlling expression is not boolean", true)
            elif kind == "bare":
              noteNear("14.4")
    inc i

proc citeBoolSwitch(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 16.7. A switch expression whose loosest operator is boolean.
  ## An identifier, and a comparison under + or ?, are not seen.
  var i = 0
  while i < tokens.len:
    if tokens[i].text == "switch":
      let paren = sig(tokens, i + 1, tokens.len)
      if paren < tokens.len and tokens[paren].text == "(":
        let close = matchDelim(tokens, paren, "(", ")")
        if close > paren and rootBoolean(tokens, paren, close):
          findings.add(path, tokens[i].line, "16.7", "switch expression is boolean", true)
    inc i

proc typedefDeclNames(tokens: seq[Tok], start: int): seq[int]
proc nestedFuncName(tokens: seq[Tok], openAt, close: int): int

type
  LevelSide = object
    before: Table[string, int]
    sides: seq[Table[string, int]]

proc copyLevels(src: Table[string, int]): Table[string, int] =
  result = initTable[string, int]()
  for key, depth in src:
    result[key] = depth

proc branchLevels(stack: var seq[LevelSide], current: var Table[string, int],
    word: string) =
  ## A pointer level kept only when every side that names it agrees.
  ## A side that disagrees, including with the level from before the `#if`,
  ## drops the name. A name that only one side declares is kept.
  if word in ["if", "ifdef", "ifndef"]:
    stack.add(LevelSide(before: copyLevels(current), sides: @[]))
  elif word in ["else", "elif", "elifdef", "elifndef"]:
    if stack.len == 0:
      return
    stack[^1].sides.add(copyLevels(current))
    current = copyLevels(stack[^1].before)
  elif word == "endif":
    if stack.len == 0:
      return
    var top = stack[^1]
    stack.setLen(stack.len - 1)
    top.sides.add(copyLevels(current))
    current = copyLevels(top.before)
    var names = initHashSet[string]()
    for side in top.sides:
      for key in side.keys:
        names.incl(key)
    for key in names:
      var agreed = true
      var depth = 0
      var saw = false
      for side in top.sides:
        if key in side:
          if not saw:
            depth = side[key]
            saw = true
          elif side[key] != depth:
            agreed = false
      if not saw:
        continue
      if not agreed or (key in top.before and top.before[key] != depth):
        if key in current:
          current.del(key)
      else:
        current[key] = depth

proc branchTop(stack: var seq[LevelSide], scopes: var seq[Table[string, int]],
    word: string) =
  var current = copyLevels(scopes[^1])
  branchLevels(stack, current, word)
  scopes[^1] = current

proc declaratorStars(tokens: seq[Tok], nameAt: int): int =
  ## Stars that apply to this declarator. A qualifier and a wrapping
  ## parenthesis are skipped. The count stops at the specifier.
  ## `typedef int *(*name)(void)` is two stars. The `(void)` is after the name.
  var k = prevSig(tokens, nameAt - 1)
  while k >= 0:
    let text = tokens[k].text
    if text == "*":
      inc result
    elif text in ["const", "volatile", "restrict", "("]:
      discard
    else:
      break
    k = prevSig(tokens, k - 1)

proc typedefBase(tokens: seq[Tok], start: int, levels: Table[string, int]): int =
  ## Pointer levels already stored for the type this typedef names.
  ## A type word, a tag, and an unknown name contribute none.
  var k = sig(tokens, start + 1, tokens.len)
  while k < tokens.len:
    let text = tokens[k].text
    if text in ["const", "volatile", "restrict", "static", "extern",
        "inline", "auto", "register"]:
      k = sig(tokens, k + 1, tokens.len)
      continue
    if text in ["struct", "union", "enum"]:
      return 0
    if text in declWords:
      return 0
    if tokens[k].kind == tkIdent and not isKeyword(text) and text in levels:
      return levels[text]
    return 0
  0

proc atFileDecl(tokens: seq[Tok], at: int): bool =
  ## This name starts a declaration, including one inside a function.
  ## A typedef, a parameter, and a for-init do not.
  var k = prevSig(tokens, at - 1)
  while k >= 0 and tokens[k].text in ["const", "volatile", "restrict"]:
    k = prevSig(tokens, k - 1)
  if k < 0:
    return true
  tokens[k].text in [";", "{", "}", "static", "extern", "auto", "register", "inline"]

proc opensCast(tokens: seq[Tok], openAt: int): bool

proc forSpec(tokens: seq[Tok], at: int): bool =
  ## This typedef name starts the declaration in a for-init.
  ## A name after the first semicolon is the condition or the increment.
  var k = prevSig(tokens, at - 1)
  while k >= 0 and tokens[k].text in ["const", "volatile", "restrict"]:
    k = prevSig(tokens, k - 1)
  if k < 0 or tokens[k].text != "(":
    return false
  let prev = prevSig(tokens, k - 1)
  prev >= 0 and tokens[prev].text == "for"

proc matchParenBack(tokens: seq[Tok], closeAt: int): int

proc insideCall(tokens: seq[Tok], openAt: int): bool =
  ## An outer `(` is a call. A declaration keeps its specifier.
  var depth = 0
  var k = openAt - 1
  while k >= 0:
    if tokens[k].kind == tkPp:
      dec k
      continue
    let text = tokens[k].text
    if text == ")":
      inc depth
    elif text == "(":
      if depth == 0:
        let prev = prevSig(tokens, k - 1)
        if prev >= 0 and tokens[prev].kind == tkIdent and
            not isKeyword(tokens[prev].text) and not hasSpecifier(tokens, prev):
          return true
      else:
        dec depth
    dec k
  false

proc fnPtrParams(tokens: seq[Tok], openAt: int): bool =
  ## `int (*name)(One **p)`, `int (name)(One **p)`, and the same parameter
  ## of a function. A call that writes those tokens is not this form.
  let prev = prevSig(tokens, openAt - 1)
  if prev < 0 or tokens[prev].text != ")":
    return false
  let grouped = matchParenBack(tokens, prev)
  if grouped < 0 or not hasSpecifier(tokens, grouped):
    return false
  not insideCall(tokens, openAt)

proc paramSpec(tokens: seq[Tok], at: int): bool =
  ## This typedef name specifies a parameter. A cast, a call, and a for-init
  ## are not this form. `int (*name)(One **p)` is.
  var depth = 0
  var k = at - 1
  while k >= 0:
    if tokens[k].kind == tkPp:
      dec k
      continue
    let text = tokens[k].text
    if text == ")":
      inc depth
    elif text == "(":
      if depth == 0:
        if opensCast(tokens, k):
          return false
        let prev = prevSig(tokens, k - 1)
        if prev >= 0 and tokens[prev].kind == tkIdent and
            not isKeyword(tokens[prev].text) and hasSpecifier(tokens, prev):
          return true
        return fnPtrParams(tokens, k)
      dec depth
    dec k
  false

proc useDeclarators(tokens: seq[Tok], start: int, stopComma: bool): seq[int] =
  ## Declarator names from this specifier. An initializer is not a name.
  ## A parameter stops at the comma. A `)` at depth 0 ends the list.
  var paren = 0
  var k = start + 1
  while k < tokens.len:
    if tokens[k].kind == tkPp:
      inc k
      continue
    let text = tokens[k].text
    if text == "{":
      return
    if text == "(":
      if paren == 0:
        let grouped = parenObject(tokens, k)
        if grouped.nameAt >= 0:
          result.add(grouped.nameAt)
        else:
          let close = matchDelim(tokens, k, "(", ")")
          if close > k:
            let nested = nestedFuncName(tokens, k, close)
            if nested >= 0:
              result.add(nested)
      inc paren
    elif text == "[":
      inc paren
    elif (text == ")" or text == "]") and paren > 0:
      dec paren
    elif paren == 0 and (text == ";" or text == "=" or text == ")" or
        (stopComma and text == ",")):
      return
    elif paren == 0 and tokens[k].kind == tkIdent and not isKeyword(text):
      let prev = prevSig(tokens, k - 1)
      if prev < 0 or tokens[prev].text notin ["struct", "union", "enum"]:
        result.add(k)
    inc k

proc typeBefore(tokens: seq[Tok], at: int): bool =
  ## A type word before this star. Parentheses that only wrap the declarator
  ## are skipped, and so are `const` and `volatile`, so `int const (***name)`
  ## is that type. A `)` is a cast.
  var k = at
  while k >= 0 and (tokens[k].text == "(" or
      tokens[k].text in ["const", "volatile", "restrict"]):
    k = prevSig(tokens, k - 1)
  if k < 0:
    return false
  let text = tokens[k].text
  if text in declWords or text in ["restrict", "extern", "typedef", "inline", "register", "auto"]:
    return true
  if tokens[k].kind == tkIdent:
    let prev = prevSig(tokens, k - 1)
    return prev >= 0 and tokens[prev].text in ["struct", "union", "enum"]
  false

proc citeNest(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 18.5. Three or more stars before a declarator name.
  ## Parentheses may wrap that run, and a parenthesis may sit between the
  ## stars, until the name. `int (*(**name))` and `int (*(*(*name)))` count.
  ## `const` or `volatile` may sit before the stars.
  ## A file-scope typedef adds its levels: `typedef int *One` then `One **name`,
  ## `typedef int ***Three` then `Three name`, and `typedef int Plain` then
  ## `Plain ***name`, including a declaration inside a function, a parameter
  ## `void f(One **name)`, and a for-init `for (One **name;;)`.
  ## A typedef of a typedef adds those levels. `One *name` stays quiet.
  ## A typedef declared inside a function counts until that brace closes,
  ## including a nested brace. After the brace the name is gone.
  ## `int (*name)(One **p)` and `int (name)(One **p)` count, including when
  ## that function is itself a parameter. A call that writes those tokens stays
  ## quiet. A typedef in the condition or the increment of a for, a level that
  ## differs across `#if`, and a macro are not seen.
  var scopes = @[initTable[string, int]()]
  var pp: seq[LevelSide] = @[]
  var brace = 0
  var paren = 0
  var i = 0
  proc enterBrace() =
    inc brace
    scopes.add(copyLevels(scopes[^1]))
  proc leaveBrace() =
    if brace == 0:
      return
    dec brace
    if scopes.len > 1:
      scopes.setLen(scopes.len - 1)
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      let word = directiveWord(tokens[i].text)
      if word in ["if", "ifdef", "ifndef", "else", "elif", "elifdef", "elifndef", "endif"]:
        branchTop(pp, scopes, word)
      inc i
      continue
    let text = tokens[i].text
    if text == "{":
      enterBrace()
    elif text == "}":
      leaveBrace()
    elif text == "(":
      inc paren
    elif text == ")" and paren > 0:
      dec paren
    if text == "typedef" and paren == 0:
      let base = typedefBase(tokens, i, scopes[^1])
      for nameAt in typedefDeclNames(tokens, i):
        scopes[^1][tokens[nameAt].text] = base + declaratorStars(tokens, nameAt)
    elif tokens[i].kind == tkIdent and not isKeyword(text) and text in scopes[^1]:
      let inParam = paren > 0 and paramSpec(tokens, i)
      let inFor = forSpec(tokens, i)
      if (paren == 0 and atFileDecl(tokens, i)) or inParam or inFor:
        let base = scopes[^1][text]
        for nameAt in useDeclarators(tokens, i, inParam):
          if base + declaratorStars(tokens, nameAt) > 2:
            findings.add(path, tokens[nameAt].line, "18.5",
              "more than two pointer levels", false)
    if text == "*":
      if typeBefore(tokens, prevSig(tokens, i - 1)):
        var stars = 0
        var depth = 0
        var k = i
        while k < tokens.len:
          let word = tokens[k].text
          if word == "*":
            inc stars
          elif word in ["const", "volatile", "restrict"]:
            discard
          elif word == "(":
            inc depth
          elif word == ")" and depth > 0:
            dec depth
          elif tokens[k].kind == tkIdent and not isKeyword(word):
            if stars > 2:
              findings.add(path, tokens[i].line, "18.5",
                "more than two pointer levels", false)
            break
          else:
            break
          inc k
        var j = i + 1
        while j < k:
          if tokens[j].kind != tkPp:
            let skipped = tokens[j].text
            if skipped == "{":
              enterBrace()
            elif skipped == "}":
              leaveBrace()
            elif skipped == "(":
              inc paren
            elif skipped == ")" and paren > 0:
              dec paren
          inc j
        i = k
        continue
    inc i

proc citeExternArray(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 8.11. extern array with an empty outer bound.
  ## A bound inside a parameter list is not this declaration.
  var i = 0
  while i < tokens.len:
    if tokens[i].text == "extern":
      var depth = 0
      var k = i + 1
      while k < tokens.len:
        let text = tokens[k].text
        if text == "(" or text == "[":
          if depth == 0 and text == "[" and k + 1 < tokens.len and tokens[k + 1].text == "]":
            findings.add(path, tokens[k].line, "8.11", "extern array has no size", false)
          inc depth
        elif (text == ")" or text == "]") and depth > 0:
          dec depth
        elif depth == 0 and (text == ";" or text == "{"):
          break
        inc k
    inc i

proc tagRefs(path: string, tokens: seq[Tok]): seq[TagRef] =
  ## A declaration is a tag name followed by { or ;. Any other naming is a use.
  var i = 0
  while i < tokens.len:
    let text = tokens[i].text
    if text in ["struct", "union", "enum"]:
      let nxt = sig(tokens, i + 1, tokens.len)
      if nxt < tokens.len and tokens[nxt].kind == tkIdent:
        let after = sig(tokens, nxt + 1, tokens.len)
        let decl = after < tokens.len and tokens[after].text in ["{", ";"]
        result.add TagRef(path: path, line: tokens[nxt].line, kind: text,
          name: tokens[nxt].text, decl: decl)
    inc i

proc typedefRefs(path: string, tokens: seq[Tok]): seq[TypedefRef] =
  ## Every declarator name of one typedef. A tag is not a declarator.
  ## Two declarators in one typedef are both names. `live` means an earlier
  ## declaration of that name is still visible, so a `#else` arm does not
  ## make a second name.
  var seen = initHashSet[string]()
  var pp: seq[PpNames] = @[]
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      let word = directiveWord(tokens[i].text)
      if word in ["if", "ifdef", "ifndef", "else", "elif", "elifdef", "elifndef", "endif"]:
        branchNames(pp, seen, word)
      inc i
      continue
    if tokens[i].text == "typedef":
      for nameAt in typedefDeclNames(tokens, i):
        let name = tokens[nameAt].text
        let live = name in seen
        if not live:
          seen.incl(name)
        result.add TypedefRef(path: path, line: tokens[nameAt].line, name: name, live: live)
    inc i

proc declStorage(tokens: seq[Tok], nameAt: int): tuple[isStatic, isExtern, isTypedef: bool] =
  var depth = 0
  var k = nameAt - 1
  while k >= 0:
    let text = tokens[k].text
    if text == ")" or text == "]":
      inc depth
    elif text == "(" or text == "[":
      if depth == 0:
        break
      dec depth
    elif depth == 0 and text in [";", "{", "}"]:
      break
    elif depth == 0 and text == "static":
      result.isStatic = true
    elif depth == 0 and text == "extern":
      result.isExtern = true
    elif depth == 0 and text == "typedef":
      result.isTypedef = true
    dec k

proc hasInit(tokens: seq[Tok], nameAt: int): bool =
  var depth = 0
  var k = nameAt + 1
  while k < tokens.len:
    if tokens[k].kind == tkPp:
      inc k
      continue
    let text = tokens[k].text
    if text == "(" or text == "[" or text == "{":
      inc depth
    elif (text == ")" or text == "]" or text == "}") and depth > 0:
      dec depth
    elif depth == 0 and (text == "," or text == ";"):
      return false
    elif depth == 0 and text == "=":
      return true
    inc k
  false

proc objectDecl(tokens: seq[Tok], nameAt: int): bool
proc laterDeclarator(tokens: seq[Tok], nameAt: int): bool

proc specBefore(tokens: seq[Tok], nameAt: int): bool =
  ## A declaration specifier sits before this name. Typedef names count.
  var k = nameAt - 1
  var depth = 0
  while k >= 0:
    let text = tokens[k].text
    if text == ")" or text == "]":
      inc depth
    elif text == "(" or text == "[":
      if depth == 0:
        return false
      dec depth
    elif depth == 0 and text in [";", "{", "}", ","]:
      return false
    elif depth == 0 and (text in declSpecs or text in ["*", "const", "volatile", "restrict"]):
      return true
    elif depth != 0 or tokens[k].kind != tkIdent or isKeyword(text):
      return false
    dec k
  false

proc fileObject(tokens: seq[Tok], nameAt: int): bool =
  ## The declarator, not a typedef name used as its type.
  let nxt = sig(tokens, nameAt + 1, tokens.len)
  if nxt < tokens.len and tokens[nxt].text in ["*", "const", "volatile", "restrict"]:
    return false
  if nxt < tokens.len and tokens[nxt].kind == tkIdent and not isKeyword(tokens[nxt].text):
    return false
  if nxt < tokens.len and tokens[nxt].text == "(":
    return false
  if objectDecl(tokens, nameAt) or laterDeclarator(tokens, nameAt):
    return true
  if nxt < tokens.len and tokens[nxt].text == "[" and hasSpecifier(tokens, nameAt):
    return true
  nxt < tokens.len and tokens[nxt].text in [";", "=", ",", "["] and specBefore(tokens, nameAt)

proc parenFileObject(tokens: seq[Tok], openAt: int): int =
  ## The name in a file-scope `int (name)`, `int ((name))`, `int (*name)`,
  ## `int *(name)`, `int (name)[N]`, or `int (name[N])`. A function declarator
  ## and a typedef name before the parentheses are not this object.
  result = -1
  let grouped = parenObject(tokens, openAt)
  if grouped.nameAt < 0:
    return
  let close = matchDelim(tokens, openAt, "(", ")")
  if close < 0:
    return
  let nxt = sig(tokens, close + 1, tokens.len)
  if nxt < tokens.len and tokens[nxt].text == "(" and not grouped.star:
    return
  var k = openAt - 1
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    dec k
  if k < 0:
    return
  let spec = tokens[k].text
  if spec in ["struct", "union", "enum"]:
    return
  if spec in declWords or spec in ["extern", "static", "auto", "register", "inline", "typedef"]:
    return grouped.nameAt

proc parenTypedefObject(tokens: seq[Tok], openAt: int, typedefs: HashSet[string]): int =
  ## `HideTd (name)` when `HideTd` is a typedef already declared in this file.
  ## A function tail is not an object.
  result = -1
  if typedefs.len == 0:
    return
  let grouped = parenObject(tokens, openAt)
  if grouped.nameAt < 0:
    return
  let close = matchDelim(tokens, openAt, "(", ")")
  if close < 0:
    return
  let nxt = sig(tokens, close + 1, tokens.len)
  if nxt < tokens.len and tokens[nxt].text == "(" and not grouped.star:
    return
  var k = openAt - 1
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    dec k
  if k >= 0 and tokens[k].text in typedefs:
    return grouped.nameAt

proc extObjs(path: string, tokens: seq[Tok]): seq[ExtObj] =
  ## A file-scope object. `static` is internal linkage. `extern` without an
  ## initializer is not a definition. A second tentative in this file is the
  ## same object, so `live` is only a repeated sighting. A name in parentheses
  ## is that object. `static` there is internal. `HideTd (name)` is that
  ## object when `HideTd` is already a typedef. A function declarator stays out.
  var seen = initHashSet[string]()
  var seenStatic = initHashSet[string]()
  var knownTd = initHashSet[string]()
  var pp: seq[PpNames] = @[]
  var ppStatic: seq[PpNames] = @[]
  var ppTd: seq[PpNames] = @[]
  var brace = 0
  var paren = 0
  var knr = false
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      if brace == 0:
        let word = directiveWord(tokens[i].text)
        if word in ["if", "ifdef", "ifndef", "else", "elif", "elifdef", "elifndef", "endif"]:
          branchNames(pp, seen, word)
          branchNames(ppStatic, seenStatic, word)
          branchNames(ppTd, knownTd, word)
      inc i
      continue
    let text = tokens[i].text
    if text == "{":
      knr = false
      inc brace
    elif text == "}":
      if brace > 0:
        dec brace
    elif brace == 0 and paren == 0 and text == "typedef":
      for tdAt in typedefDeclNames(tokens, i):
        knownTd.incl(tokens[tdAt].text)
    elif text == "(" or text == "[":
      if text == "(" and brace == 0 and paren == 0 and not knr:
        var nameAt = parenFileObject(tokens, i)
        if nameAt < 0:
          nameAt = parenTypedefObject(tokens, i, knownTd)
        if nameAt >= 0:
          let store = declStorage(tokens, i)
          let init = hasInit(tokens, nameAt)
          let objName = tokens[nameAt].text
          if not store.isTypedef and (store.isStatic or not store.isExtern or init):
            let live = if store.isStatic: objName in seenStatic else: objName in seen
            if store.isStatic:
              if not live:
                seenStatic.incl(objName)
            elif not live:
              seen.incl(objName)
            result.add ExtObj(path: path, line: tokens[nameAt].line, name: objName,
              tentative: not init, live: live, internal: store.isStatic)
      inc paren
    elif text == ")" or text == "]":
      if paren > 0:
        dec paren
    elif brace == 0 and paren == 0 and tokens[i].kind == tkIdent and not isKeyword(text) and
        i + 1 < tokens.len and tokens[i + 1].text == "(":
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close >= 0 and declaratorTail(tokens, close) == "knr":
        knr = true
    elif brace == 0 and paren == 0 and not knr and tokens[i].kind == tkIdent and
        not isKeyword(text) and fileObject(tokens, i):
      let store = declStorage(tokens, i)
      let init = hasInit(tokens, i)
      if not store.isTypedef and (store.isStatic or not store.isExtern or init):
        let live = if store.isStatic: text in seenStatic else: text in seen
        if store.isStatic:
          if not live:
            seenStatic.incl(text)
        elif not live:
          seen.incl(text)
        result.add ExtObj(path: path, line: tokens[i].line, name: text,
          tentative: not init, live: live, internal: store.isStatic)
    inc i

proc dupTypedefs*(items: seq[TypedefRef]): seq[Finding] =
  ## MISRA C:2012 5.6. The same typedef name, or the same first 31 characters,
  ## in the files that were passed. A pair split by `#else` is one name.
  ## A file that was not passed is not seen.
  var group = initTable[string, seq[TypedefRef]]()
  for item in items:
    var key = item.name
    if key.len > 31:
      key = key[0 ..< 31]
    group.mgetOrPut(key, @[]).add(item)
  for _, rows in group:
    var names = initHashSet[string]()
    var paths = initHashSet[string]()
    var live = false
    for row in rows:
      names.incl(row.name)
      paths.incl(row.path)
      if row.live:
        live = true
    if names.len > 1 or paths.len > 1 or live:
      for row in rows:
        result.add Finding(path: row.path, line: row.line, rule: "5.6",
          text: "typedef '" & row.name & "' is not unique", required: true)

proc unusedTags*(tags: seq[TagRef]): seq[Finding] =
  ## MISRA C:2012 2.4. A tag declaration that no passed file uses again.
  ## `struct dirent *` is a use, so a system tag with no declaration is quiet.
  var used = initCountTable[string]()
  for tag in tags:
    if not tag.decl:
      used.inc(tag.kind & "\t" & tag.name)
  for tag in tags:
    let key = tag.kind & "\t" & tag.name
    if tag.decl and used[key] == 0:
      result.add Finding(path: tag.path, line: tag.line, rule: "2.4",
        text: "unused tag '" & tag.kind & " " & tag.name & "'", required: false)

proc zeroToken(text: string): bool =
  if text.len == 0 or text[0] != '0':
    return false
  if text.len > 1 and text[1] in {'x', 'X', '0' .. '9'}:
    return false
  for i in 1 ..< text.len:
    if text[i] notin {'u', 'U', 'l', 'L'}:
      return false
  true

proc enumMag(text: string): tuple[ok: bool, value: uint64] =
  if zeroToken(text):
    return (ok: true, value: 0'u64)
  let lit = literalBits(text)
  if lit.ok: (ok: true, value: lit.value) else: (ok: false, value: 0'u64)

proc toSigned(neg: bool, mag: uint64): tuple[ok: bool, value: int64] =
  let limit = uint64(high(int64))
  if not neg:
    if mag > limit:
      return
    return (ok: true, value: int64(mag))
  if mag > limit + 1:
    return
  if mag == limit + 1:
    return (ok: true, value: low(int64))
  (ok: true, value: -int64(mag))

proc readEnumValue(tokens: seq[Tok], i, hi: int): tuple[ok: bool, value: int64, next: int] =
  ## One integer literal, with an optional sign and wrapping parentheses.
  var k = i
  var depth = 0
  while k < hi and tokens[k].text == "(":
    inc depth
    inc k
  var neg = false
  if k < hi and (tokens[k].text == "+" or tokens[k].text == "-"):
    neg = tokens[k].text == "-"
    inc k
  if k >= hi or tokens[k].kind != tkNum:
    return
  let mag = enumMag(tokens[k].text)
  if not mag.ok:
    return
  let signed = toSigned(neg, mag.value)
  if not signed.ok:
    return
  inc k
  while depth > 0:
    if k >= hi or tokens[k].text != ")":
      return
    dec depth
    inc k
  (ok: true, value: signed.value, next: k)

proc enumComma(tokens: seq[Tok], i, hi: int): int =
  ## The comma at parenthesis depth 0, hi at the end, or -1 on a directive.
  var depth = 0
  var k = i
  while k < hi:
    if tokens[k].kind == tkPp:
      return -1
    if tokens[k].text == "(":
      inc depth
    elif tokens[k].text == ")" and depth > 0:
      dec depth
    elif depth == 0 and tokens[k].text == ",":
      return k
    inc k
  hi

type Enumer = object
  line: int
  name: string
  implicit: bool
  known: bool
  value: int64

proc citeEnumList(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## MISRA C:2012 8.12. An implicit enumerator whose value is not unique.
  ## An explicit repeat is quiet. A non-literal or a preprocessor line is not seen.
  for tok in tokens[lo ..< hi]:
    if tok.kind == tkPp:
      return
  var items: seq[Enumer] = @[]
  var havePrev = false
  var prev: int64 = 0
  var j = lo
  while j < hi:
    if tokens[j].text == ",":
      inc j
      continue
    if tokens[j].kind != tkIdent:
      return
    var item = Enumer(line: tokens[j].line, name: tokens[j].text)
    let n = j + 1
    if n < hi and tokens[n].text == "=":
      let lit = readEnumValue(tokens, n + 1, hi)
      let comma = enumComma(tokens, n + 1, hi)
      if comma < 0:
        return
      item.implicit = false
      if lit.ok and lit.next == comma:
        item.known = true
        item.value = lit.value
        havePrev = true
        prev = lit.value
      else:
        havePrev = false
      items.add item
      j = if comma == hi: hi else: comma + 1
    else:
      if n < hi and tokens[n].text != ",":
        return
      item.implicit = true
      if items.len == 0 and not havePrev:
        item.known = true
        item.value = 0
        havePrev = true
        prev = 0
      elif havePrev and prev < high(int64):
        item.known = true
        item.value = prev + 1
        prev = item.value
      else:
        havePrev = false
      items.add item
      j = if n < hi: n + 1 else: hi
  for item in items:
    if not item.known:
      return
  var count = initCountTable[int64]()
  for item in items:
    count.inc(item.value)
  for item in items:
    if item.implicit and count[item.value] > 1:
      findings.add(path, item.line, "8.12",
        "implicit enumerator '" & item.name & "' repeats a value", true)

proc isNullWord(tok: Tok): bool =
  tok.text == "0" or tok.text == "NULL" or tok.text == "nullptr"

proc isDeclarator(tokens: seq[Tok], nameAt, lo: int): bool =
  ## A name in a declaration, including `int *p` and `foo *p`.
  var k = prevSig(tokens, nameAt - 1)
  while k >= lo:
    let text = tokens[k].text
    if text in ["*", "const", "volatile", "restrict"]:
      k = prevSig(tokens, k - 1)
      continue
    if text in declWords or text in ["extern", "typedef", "inline", "register", "auto"]:
      return true
    if tokens[k].kind == tkIdent and not isKeyword(text):
      return true
    break
  false

proc starIsDeref(tokens: seq[Tok], starAt, lo: int): bool =
  ## Unary `*` loads or stores. A declaration, `sizeof`, and `a * p` are quiet.
  let prev = prevSig(tokens, starAt - 1)
  if prev < lo:
    return true
  let text = tokens[prev].text
  if text == "sizeof" or text in declWords:
    return false
  if tokens[prev].kind in {tkNum, tkStr}:
    return false
  if tokens[prev].kind == tkIdent and not isKeyword(text):
    return false
  if text in [")", "]"]:
    return false
  true

proc modifiedIdent(tokens: seq[Tok], i, hi: int): int =
  ## The ident of a `++` or `--` that starts at i, or -1.
  ## `a + + b` is two pluses, not an increment.
  result = -1
  if i < 0 or i >= hi:
    return
  if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text) and
      i + 2 < hi and tokens[i + 1].text in ["+", "-"] and
      tokens[i + 2].text == tokens[i + 1].text:
    let followed = i + 3 < hi and
      (tokens[i + 3].kind in {tkIdent, tkNum, tkStr} or tokens[i + 3].text == "(")
    if not followed:
      return i
  if tokens[i].text in ["+", "-"] and i + 2 < hi and
      tokens[i + 1].text == tokens[i].text and
      tokens[i + 2].kind == tkIdent and not isKeyword(tokens[i + 2].text):
    let binary = i > 0 and (tokens[i - 1].kind in {tkIdent, tkNum, tkStr} or
      tokens[i - 1].text in [")", "]"])
    if not binary:
      return i + 2

proc citeNull(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## CERT EXP34-C, the straight line. `p = 0`, `p = NULL`, or `p = nullptr`,
  ## then `*p`, `p->`, or `p[` before a call, a conditional, or a nested brace.
  ## The null atom lives in the straight-line lattice. A `#if` keeps the atom
  ## only when every side still has it.
  var flow: Flow
  var brace = 0
  var paren = 0
  var bracket = 0
  var j = lo
  while j < hi:
    let tok = tokens[j]
    if tok.kind == tkPp:
      let word = directiveWord(tok.text)
      if word in ["if", "ifdef", "ifndef", "else", "elif", "elifdef", "elifndef", "endif"]:
        branchAtoms(flow, word, nearMiss)
      else:
        clearFlow(flow)
      inc j
      continue
    if tok.text == "{":
      inc brace
      inc j
      continue
    if tok.text == "}":
      if brace > 0:
        dec brace
      if brace == 0 and paren == 0 and bracket == 0:
        clearFlow(flow)
      inc j
      continue
    if tok.text == "(":
      if brace == 0 and paren == 0 and bracket == 0 and j > lo and
          tokens[j - 1].kind == tkIdent and not isKeyword(tokens[j - 1].text):
        clearFlow(flow)
      inc paren
      inc j
      continue
    if tok.text == ")":
      if paren > 0:
        dec paren
      inc j
      continue
    if tok.text == "[":
      inc bracket
      inc j
      continue
    if tok.text == "]":
      if bracket > 0:
        dec bracket
      inc j
      continue
    if brace != 0 or paren != 0 or bracket != 0:
      inc j
      continue
    let text = tok.text
    if text in ["if", "for", "while", "do", "switch", "goto", "return",
                "break", "continue", "case", "default"]:
      clearFlow(flow)
      inc j
      continue
    if tok.kind == tkIdent and not isKeyword(text) and j + 1 < hi and tokens[j + 1].text == ":":
      let prev = prevSig(tokens, j - 1)
      if prev < lo or tokens[prev].text in [";", "{", "}"]:
        clearFlow(flow)
        inc j
        continue
    if text == "*" and j + 1 < hi and tokens[j + 1].kind == tkIdent and
        hasAtom(flow, tokens[j + 1].text, atNull) and starIsDeref(tokens, j, lo):
      findings.add(path, tokens[j].line, "EXP34-C",
        "null pointer '" & tokens[j + 1].text & "' is dereferenced", true)
    if tok.kind == tkIdent and hasAtom(flow, text, atNull) and j + 1 < hi:
      if tokens[j + 1].text == "[":
        findings.add(path, tok.line, "EXP34-C",
          "null pointer '" & text & "' is dereferenced", true)
      elif tokens[j + 1].text == "-" and j + 2 < hi and tokens[j + 2].text == ">":
        findings.add(path, tok.line, "EXP34-C",
          "null pointer '" & text & "' is dereferenced", true)
    let modAt = modifiedIdent(tokens, j, hi)
    if modAt >= 0:
      dropAtom(flow, tokens[modAt].text, atNull)
    let eq = assignEq(tokens, j)
    if eq >= j and eq < hi and j > 0 and tokens[j - 1].kind == tkIdent and
        not isKeyword(tokens[j - 1].text):
      let nameAt = j - 1
      let name = tokens[nameAt].text
      let before = prevSig(tokens, nameAt - 1)
      let thru = before >= lo and tokens[before].text in ["*", ".", ">"]
      if isDeclarator(tokens, nameAt, lo) or not thru:
        if j == eq and eq + 2 < hi and isNullWord(tokens[eq + 1]) and
            tokens[eq + 2].text in [";", ","]:
          putAtom(flow, name, atNull)
        elif j == eq and eq + 2 < hi and tokens[eq + 1].kind == tkIdent and
            not isKeyword(tokens[eq + 1].text) and
            hasAtom(flow, tokens[eq + 1].text, atNull) and
            tokens[eq + 2].text in [";", ","]:
          putAtom(flow, name, atNull)
        else:
          dropAtom(flow, name, atNull)
    inc j

proc storedInt(tokens: seq[Tok], at, hi: int): tuple[ok: bool, value: int64] =
  ## A literal, or a unary minus and a literal, used as a stored value.
  var k = at
  var neg = false
  if k + 1 < hi and tokens[k].text == "-" and tokens[k + 1].kind == tkNum:
    neg = true
    inc k
  if k >= hi or tokens[k].kind != tkNum:
    return
  if isIntZero(tokens[k].text):
    result.ok = true
    result.value = 0
    return
  let lit = literalBits(tokens[k].text)
  if not lit.ok or lit.value > high(int64).uint64:
    return
  result.ok = true
  if neg and lit.value > 0:
    result.value = -int64(lit.value)
  else:
    result.value = int64(lit.value)

proc addOk(a, b: int64): tuple[ok: bool, value: int64] =
  if b > 0 and a > high(int64) - b:
    return
  if b < 0 and a < low(int64) - b:
    return
  result.ok = true
  result.value = a + b

proc subOk(a, b: int64): tuple[ok: bool, value: int64] =
  if b < 0 and a > high(int64) + b:
    return
  if b > 0 and a < low(int64) + b:
    return
  result.ok = true
  result.value = a - b

proc mulOk(a, b: int64): tuple[ok: bool, value: int64] =
  ## The mathematical product, or nothing when it does not fit in int64.
  if a == 0 or b == 0:
    result.ok = true
    result.value = 0
    return
  if a == low(int64):
    if b == 1:
      result.ok = true
      result.value = a
    return
  if b == low(int64):
    if a == 1:
      result.ok = true
      result.value = b
    return
  if a > 0:
    if b > 0:
      if a > high(int64) div b:
        return
    elif b < low(int64) div a:
      return
  elif b > 0:
    if a < low(int64) div b:
      return
  elif a < high(int64) div b:
    return
  result.ok = true
  result.value = a * b

proc divOk(a, b: int64): tuple[ok: bool, value: int64] =
  ## Toward zero, as in C. A zero divisor and `low / -1` are not a value.
  if b == 0 or (a == low(int64) and b == -1):
    return
  result.ok = true
  result.value = a div b

proc modOk(a, b: int64): tuple[ok: bool, value: int64] =
  ## The sign follows the dividend, as in C. The same cases as `divOk` drop.
  if b == 0 or (a == low(int64) and b == -1):
    return
  result.ok = true
  result.value = a mod b

proc foldBin(op: string, a, b: int64): tuple[ok: bool, value: int64] =
  if op == "+":
    return addOk(a, b)
  if op == "-":
    return subOk(a, b)
  if op == "*":
    return mulOk(a, b)
  if op == "/":
    return divOk(a, b)
  if op == "%":
    return modOk(a, b)
  if op == "&":
    result.ok = true
    result.value = a and b
    return
  if op == "|":
    result.ok = true
    result.value = a or b
    return
  if op == "^":
    result.ok = true
    result.value = a xor b
    return

proc shiftOk(op: string, a, b: int64): tuple[ok: bool, value: int64] =
  ## `<<` or `>>`. A negative left side, a count outside 0..63, and a left
  ## shift that does not fit in int64 are not a value.
  if a < 0 or b < 0 or b > 63:
    return
  if op == ">":
    result.ok = true
    result.value = a shr b
    return
  if op != "<":
    return
  if b > 0 and a > high(int64) shr b:
    return
  result.ok = true
  result.value = a shl b

proc parenExpr(tokens: seq[Tok], at, ends: int,
              known: Table[string, int64]): tuple[ok: bool, value: int64, next: int]

proc termAt(tokens: seq[Tok], at, hi: int, known: Table[string, int64]): tuple[ok: bool, value: int64, next: int] =
  ## A known value. A parenthesized fold is a value. A leading `+`, `-`, `~`,
  ## or `!` applies to the next term, including `!!` and `~~`. `--`, `++`, `!=`, `~=`, and
  ## negation of low(int64) are not a value. `~` is the int64 bits. `!` is 0 or 1.
  if at < hi and tokens[at].text == "(":
    return parenExpr(tokens, at, hi, known)
  if at < hi and tokens[at].text in ["+", "-", "~", "!"] and at + 1 < hi:
    let sign = tokens[at].text
    let nxt = tokens[at + 1].text
    if nxt != "=" and not ((sign == "+" or sign == "-") and nxt == sign):
      let inner = termAt(tokens, at + 1, hi, known)
      if inner.ok:
        if sign == "~" or sign == "!":
          result.ok = true
          result.next = inner.next
          if sign == "~":
            result.value = not inner.value
          elif inner.value == 0:
            result.value = 1
          else:
            result.value = 0
          return
        if sign == "+":
          return inner
        if inner.value == low(int64):
          return
        result.ok = true
        result.value = -inner.value
        result.next = inner.next
        return
  let lit = storedInt(tokens, at, hi)
  if lit.ok:
    var n = at
    if tokens[at].text == "-" and at + 1 < hi and tokens[at + 1].kind == tkNum:
      n = at + 1
    result.ok = true
    result.value = lit.value
    result.next = n + 1
    return
  if at < hi and tokens[at].kind == tkIdent and not isKeyword(tokens[at].text) and
      tokens[at].text in known:
    result.ok = true
    result.value = known[tokens[at].text]
    result.next = at + 1

proc mulAt(tokens: seq[Tok], at, ends: int,
           known: Table[string, int64]): tuple[ok: bool, fits: bool, divFits: bool, value: int64, next: int] =
  ## A left-associative chain of `*`, `/`, and `%`. `ok` means every term is
  ## known. `fits` means every step fits in int64. `divFits` is false when a
  ## `/` or `%` does not. `*=`, `/=`, `%=`, and a doubled operator are not this.
  let start = sig(tokens, at, ends)
  let left = termAt(tokens, start, ends, known)
  if not left.ok:
    return
  result.ok = true
  result.fits = true
  result.divFits = true
  result.value = left.value
  result.next = left.next
  while true:
    let opAt = sig(tokens, result.next, ends)
    if opAt >= ends:
      return
    let op = tokens[opAt].text
    if op notin ["*", "/", "%"]:
      return
    if opAt + 1 >= ends or tokens[opAt + 1].text == "=" or tokens[opAt + 1].text == op:
      result.ok = false
      return
    let right = termAt(tokens, opAt + 1, ends, known)
    if not right.ok:
      result.ok = false
      return
    let step = foldBin(op, result.value, right.value)
    if step.ok:
      if result.fits:
        result.value = step.value
    else:
      result.fits = false
      if op in ["/", "%"]:
        result.divFits = false
    result.next = right.next

proc sumAt(tokens: seq[Tok], at, ends: int,
           known: Table[string, int64]): tuple[ok: bool, fits: bool, divFits: bool, value: int64, next: int] =
  ## `+` and `-`, left to right, whose operands are `mulAt` chains.
  ## `*` `/` `%` bind tighter. `++`, `+=`, and a doubled sign are not this.
  let left = mulAt(tokens, at, ends, known)
  if not left.ok:
    return
  result.ok = true
  result.fits = left.fits
  result.divFits = left.divFits
  result.value = left.value
  result.next = left.next
  while true:
    let opAt = sig(tokens, result.next, ends)
    if opAt >= ends:
      return
    let op = tokens[opAt].text
    if op notin ["+", "-"]:
      return
    if opAt + 1 >= ends or tokens[opAt + 1].text == "=" or tokens[opAt + 1].text == op:
      result.ok = false
      return
    let right = mulAt(tokens, opAt + 1, ends, known)
    if not right.ok:
      result.ok = false
      return
    if not right.divFits:
      result.divFits = false
    if result.fits and right.fits:
      let step = foldBin(op, result.value, right.value)
      if step.ok:
        result.value = step.value
      else:
        result.fits = false
    else:
      result.fits = false
    result.next = right.next

proc shiftExpr(tokens: seq[Tok], at, ends: int,
               known: Table[string, int64]): tuple[ok: bool, fits: bool, divFits: bool, shiftFits: bool, value: int64, next: int] =
  ## `+` `-` over `*` `/` `%`, then `<<` or `>>` looser than those, left to
  ## right. `<<=` and `>>=` are not this. A negative left side, a count
  ## outside 0..63, and a left shift that does not fit clear `shiftFits`.
  ## The caller rejects a token after `next`.
  let base = sumAt(tokens, at, ends, known)
  if not base.ok:
    return
  result.ok = true
  result.fits = base.fits
  result.divFits = base.divFits
  result.shiftFits = true
  result.value = base.value
  result.next = base.next
  while true:
    let opAt = sig(tokens, result.next, ends)
    if opAt + 1 >= ends or tokens[opAt].text notin ["<", ">"] or
        tokens[opAt + 1].text != tokens[opAt].text:
      return
    if opAt + 2 < ends and tokens[opAt + 2].text == "=":
      result.ok = false
      return
    let count = sumAt(tokens, opAt + 2, ends, known)
    if not count.ok:
      result.ok = false
      return
    if not count.divFits:
      result.divFits = false
    if not count.fits or not result.fits:
      result.fits = false
      result.shiftFits = false
    else:
      let step = shiftOk(tokens[opAt].text, result.value, count.value)
      if step.ok:
        result.value = step.value
      else:
        result.fits = false
        result.shiftFits = false
    result.next = count.next

proc relExpr(tokens: seq[Tok], at, ends: int,
            known: Table[string, int64]): tuple[ok: bool, value: int64, next: int] =
  ## A shift, or a left-associative chain of `<` `>` `<=` `>=` over shifts,
  ## as 0 or 1 once a comparison appears. `a < b < c` is `(a < b) < c`.
  ## `==` and `!=` are not this. `<<` and `>>` stay in the shift. A zero
  ## divisor, a shift that does not fit, and an overflow are not a value.
  let left = shiftExpr(tokens, at, ends, known)
  if not left.ok or not left.fits or not left.divFits or not left.shiftFits:
    return
  result.ok = true
  result.value = left.value
  result.next = left.next
  while true:
    let opAt = sig(tokens, result.next, ends)
    if opAt >= ends:
      return
    let op = tokens[opAt].text
    let nxt = if opAt + 1 < ends: tokens[opAt + 1].text else: ""
    var eat = 0
    if (op == "<" or op == ">") and nxt == "=":
      eat = 2
    elif (op == "<" or op == ">") and nxt != op:
      eat = 1
    if eat == 0 or opAt + eat > ends:
      return
    let right = shiftExpr(tokens, opAt + eat, ends, known)
    if not right.ok or not right.fits or not right.divFits or not right.shiftFits:
      result.ok = false
      return
    var yes = false
    if eat == 2 and op == "<":
      yes = result.value <= right.value
    elif eat == 2 and op == ">":
      yes = result.value >= right.value
    elif op == "<":
      yes = result.value < right.value
    elif op == ">":
      yes = result.value > right.value
    else:
      result.ok = false
      return
    if yes:
      result.value = 1
    else:
      result.value = 0
    result.next = right.next

proc eqExpr(tokens: seq[Tok], at, ends: int,
           known: Table[string, int64]): tuple[ok: bool, value: int64, next: int] =
  ## `==` and `!=` over relational chains, left to right, as 0 or 1 once one
  ## appears. `a == b < c` is `a == (b < c)`. `a < b == c` is `(a < b) == c`.
  ## `a == b == c` is `(a == b) == c`. A zero divisor is not a value.
  let left = relExpr(tokens, at, ends, known)
  if not left.ok:
    return
  result.ok = true
  result.value = left.value
  result.next = left.next
  while true:
    let opAt = sig(tokens, result.next, ends)
    if opAt + 1 >= ends:
      return
    let op = tokens[opAt].text
    if (op != "=" and op != "!") or tokens[opAt + 1].text != "=":
      return
    let right = relExpr(tokens, opAt + 2, ends, known)
    if not right.ok:
      result.ok = false
      return
    var yes = false
    if op == "=":
      yes = result.value == right.value
    else:
      yes = result.value != right.value
    if yes:
      result.value = 1
    else:
      result.value = 0
    result.next = right.next

proc bitAndAt(tokens: seq[Tok], at, ends: int,
              known: Table[string, int64]): tuple[ok: bool, value: int64, next: int] =
  ## A left-associative chain of `&` over comparisons, shifts, and sums.
  ## Relational and equality bind tighter than `&`, and so do `<<` `>>` and
  ## `+` `-` `*` `/` `%`. `&&` and `&=` stop this chain. A zero divisor, a
  ## shift that does not fit, and an overflow in an operand are not a value.
  ## The caller rejects a token after `next`.
  let start = sig(tokens, at, ends)
  let left = eqExpr(tokens, start, ends, known)
  if not left.ok:
    return
  result.ok = true
  result.value = left.value
  result.next = left.next
  while true:
    let opAt = sig(tokens, result.next, ends)
    if opAt >= ends or tokens[opAt].text != "&":
      return
    if opAt + 1 >= ends or tokens[opAt + 1].text in ["&", "="]:
      return
    let right = eqExpr(tokens, opAt + 1, ends, known)
    if not right.ok:
      result.ok = false
      return
    result.value = result.value and right.value
    result.next = right.next

proc bitXorAt(tokens: seq[Tok], at, ends: int,
              known: Table[string, int64]): tuple[ok: bool, value: int64, next: int] =
  ## `^` over `&`, whose operands are comparisons, shifts, and sums.
  ## `^=` stops this chain.
  let left = bitAndAt(tokens, at, ends, known)
  if not left.ok:
    return
  result.ok = true
  result.value = left.value
  result.next = left.next
  while true:
    let opAt = sig(tokens, result.next, ends)
    if opAt >= ends or tokens[opAt].text != "^":
      return
    if opAt + 1 >= ends or tokens[opAt + 1].text in ["^", "="]:
      return
    let right = bitAndAt(tokens, opAt + 1, ends, known)
    if not right.ok:
      result.ok = false
      return
    result.value = result.value xor right.value
    result.next = right.next

proc bitOrAt(tokens: seq[Tok], at, ends: int,
             known: Table[string, int64]): tuple[ok: bool, value: int64, next: int] =
  ## `|` over `^` over `&`, whose operands are comparisons, shifts, and sums.
  ## `||` and `|=` stop this chain.
  let left = bitXorAt(tokens, at, ends, known)
  if not left.ok:
    return
  result.ok = true
  result.value = left.value
  result.next = left.next
  while true:
    let opAt = sig(tokens, result.next, ends)
    if opAt >= ends or tokens[opAt].text != "|":
      return
    if opAt + 1 >= ends or tokens[opAt + 1].text in ["|", "="]:
      return
    let right = bitXorAt(tokens, opAt + 1, ends, known)
    if not right.ok:
      result.ok = false
      return
    result.value = result.value or right.value
    result.next = right.next

proc commaExpr(tokens: seq[Tok], at, ends: int,
              known: Table[string, int64]): tuple[ok: bool, value: int64, next: int]

proc knownBin(tokens: seq[Tok], at, hi: int, known: Table[string, int64]): tuple[ok: bool, value: int64] =
  ## One known term, `|` over `^` over `&` of shifts and sums, or `<<` `>>`
  ## over `+` `-` over `*` `/` `%`. Parentheses around the whole right-hand
  ## side are fine. A leading shift or sum with a bitwise operator left over
  ## is not this; the caller stores that. `++`, `+=`, `&&`, `||`, a zero
  ## divisor, and parentheses around a subexpression are not this.
  var lo = at
  var ends = hi
  while true:
    let open = sig(tokens, lo, ends)
    if open >= ends or tokens[open].text != "(":
      break
    let close = matchDelim(tokens, open, "(", ")")
    if close > open and close + 1 < hi and tokens[close + 1].text in [";", ","]:
      lo = open + 1
      ends = close
    else:
      break
  let left = termAt(tokens, lo, ends, known)
  if not left.ok:
    return
  let opAt = sig(tokens, left.next, ends)
  if opAt >= ends or (ends == hi and tokens[opAt].text in [";", ","]):
    if ends == hi and (opAt >= hi or tokens[opAt].text notin [";", ","]):
      return
    result.ok = true
    result.value = left.value
    return
  if opAt + 1 >= ends:
    return
  let op = tokens[opAt].text
  if op in ["+", "-", "*", "/", "%"] or
      ((op == "<" or op == ">") and opAt + 1 < ends and tokens[opAt + 1].text == op and
       not (opAt + 2 < ends and tokens[opAt + 2].text == "=")):
    let shifted = shiftExpr(tokens, lo, ends, known)
    if shifted.ok and shifted.fits:
      let after = sig(tokens, shifted.next, ends)
      if ends == hi:
        if after < ends and tokens[after].text in [";", ","]:
          result.ok = true
          result.value = shifted.value
      elif after >= ends:
        result.ok = true
        result.value = shifted.value
    return
  if op in ["&", "|", "^"]:
    let bits = bitOrAt(tokens, lo, ends, known)
    if bits.ok:
      let after = sig(tokens, bits.next, ends)
      if ends == hi:
        if after < ends and tokens[after].text in [";", ","]:
          result.ok = true
          result.value = bits.value
      elif after >= ends:
        result.ok = true
        result.value = bits.value
    return
  if ends != hi:
    let commas = commaExpr(tokens, lo, ends, known)
    if commas.ok and sig(tokens, commas.next, ends) >= ends:
      var sawComma = false
      var k = lo
      while k < commas.next:
        if tokens[k].text == ",":
          sawComma = true
          break
        inc k
      if sawComma:
        result.ok = true
        result.value = commas.value

proc knownNameSpan(tokens: seq[Tok], lo, hi: int, known: Table[string, int64]): bool =
  ## The span is one name whose value is known, with parentheses.
  var k = lo
  var depth = 0
  var saw = false
  while k < hi:
    k = sig(tokens, k, hi)
    if k >= hi:
      break
    let text = tokens[k].text
    if text == "(":
      if saw:
        return false
      inc depth
    elif text == ")":
      if depth == 0:
        return false
      dec depth
    elif not saw and tokens[k].kind == tkIdent and not isKeyword(text) and text in known:
      saw = true
    else:
      return false
    inc k
  saw and depth == 0

proc cmpBits(tokens: seq[Tok], lo, hi: int, known: Table[string, int64]): tuple[ok: bool, value: int64] =
  ## A comparison, or a left-associative chain, as 0 or 1. `<` `>` `<=` `>=`
  ## bind tighter than `==` `!=`. `a < b < c` is `(a < b) < c`.
  ## `a == b < c` is `a == (b < c)`. Parentheses around it are fine. A bitwise
  ## operator and `&&` do not. A zero divisor on either side is not a value.
  var a = lo
  var b = hi
  var changed = true
  while changed and a < b:
    changed = false
    let open = sig(tokens, a, b)
    if open >= b or tokens[open].text != "(":
      break
    var close = b - 1
    while close > open and tokens[close].kind == tkPp:
      dec close
    if tokens[close].text == ")" and matchDelim(tokens, open, "(", ")") == close:
      a = open + 1
      b = close
      changed = true
  let rel = eqExpr(tokens, a, b, known)
  if not rel.ok or sig(tokens, rel.next, b) < b:
    return
  let opAt = sig(tokens, a, b)
  if opAt >= b:
    return
  var saw = false
  var k = opAt
  while k < rel.next:
    let text = tokens[k].text
    if text in ["<", ">", "=", "!"]:
      saw = true
      break
    inc k
  if not saw:
    return
  result.ok = true
  result.value = rel.value

proc knownCmpSpan(tokens: seq[Tok], lo, hi: int, known: Table[string, int64]): bool =
  ## A comparison chain of known values, with parentheses.
  ## `==`, `!=`, `<`, `>`, `<=`, and `>=` count. A bitwise operator does not.
  cmpBits(tokens, lo, hi, known).ok

proc knownAddSpan(tokens: seq[Tok], lo, hi: int, known: Table[string, int64]): bool =
  ## One `+`, `-`, `*`, `/`, `%`, `&`, `|`, or `^` of known values,
  ## `|` over `^` over `&` of comparisons, shifts, and sums, or `<<` `>>`
  ## over `+` `-` over `*` `/` `%`. Parentheses around the whole span are
  ## fine. `++`, `--`, `&&`, `||`, `+=`, and a zero divisor are not.
  var a = lo
  var b = hi
  var changed = true
  while changed and a < b:
    changed = false
    let open = sig(tokens, a, b)
    if open >= b or tokens[open].text != "(":
      break
    var close = b - 1
    while close > open and tokens[close].kind == tkPp:
      dec close
    if tokens[close].text == ")" and matchDelim(tokens, open, "(", ")") == close:
      a = open + 1
      b = close
      changed = true
  let left = termAt(tokens, a, b, known)
  if not left.ok or left.next >= b:
    return false
  let opAt = sig(tokens, left.next, b)
  if opAt + 1 >= b:
    return false
  let op = tokens[opAt].text
  let nxtCh = if opAt + 1 < b: tokens[opAt + 1].text else: ""
  let shiftOp = (op == "<" or op == ">") and nxtCh == op and
      not (opAt + 2 < b and tokens[opAt + 2].text == "=")
  let cmpOp = ((op == "=" or op == "!") and nxtCh == "=") or
      ((op == "<" or op == ">") and nxtCh == "=") or
      ((op == "<" or op == ">") and nxtCh != op)
  if op in ["+", "-", "*", "/", "%"] or shiftOp:
    let shifted = shiftExpr(tokens, a, b, known)
    if shifted.ok and shifted.divFits and shifted.shiftFits and
        sig(tokens, shifted.next, b) >= b:
      return true
  if op in ["&", "|", "^", "+", "-", "*", "/", "%"] or shiftOp or cmpOp:
    let bits = bitOrAt(tokens, a, b, known)
    if bits.ok and sig(tokens, bits.next, b) >= b:
      return true
  false

proc knownUnarySpan(tokens: seq[Tok], lo, hi: int, known: Table[string, int64]): bool =
  ## One leading `+`, `-`, `~`, or `!` on a known term, with parentheses.
  ## A `+` or `-` on a literal stays with citeInvariant.
  ## `--`, `++`, `!=`, `!!`, and `~=` are not this.
  var a = lo
  var b = hi
  var changed = true
  while changed and a < b:
    changed = false
    let open = sig(tokens, a, b)
    if open >= b or tokens[open].text != "(":
      break
    var close = b - 1
    while close > open and tokens[close].kind == tkPp:
      dec close
    if tokens[close].text == ")" and matchDelim(tokens, open, "(", ")") == close:
      a = open + 1
      b = close
      changed = true
  if a >= b or tokens[a].text notin ["+", "-", "~", "!"]:
    return false
  let one = termAt(tokens, a, b, known)
  if not one.ok or sig(tokens, one.next, b) < b:
    return false
  if tokens[a].text in ["~", "!"]:
    return true
  var k = a + 1
  while k < one.next:
    if tokens[k].kind == tkIdent and tokens[k].text in known:
      return true
    inc k
  false

proc andChain(tokens: seq[Tok], at, ends: int,
             known: Table[string, int64]): tuple[ok: bool, value: int64, next: int] =
  ## A chain of `&&` over bitwise operands, as 0 or 1 once `&&` appears.
  ## `||` stops this chain. `&&=` is not this.
  let left = bitOrAt(tokens, at, ends, known)
  if not left.ok:
    return
  result.ok = true
  result.value = left.value
  result.next = left.next
  while true:
    let opAt = sig(tokens, result.next, ends)
    if opAt + 1 >= ends or tokens[opAt].text != "&" or tokens[opAt + 1].text != "&":
      return
    if opAt + 2 < ends and tokens[opAt + 2].text in ["=", "&"]:
      result.ok = false
      return
    let right = bitOrAt(tokens, opAt + 2, ends, known)
    if not right.ok:
      result.ok = false
      return
    if result.value != 0 and right.value != 0:
      result.value = 1
    else:
      result.value = 0
    result.next = right.next

proc logicExpr(tokens: seq[Tok], at, ends: int,
              known: Table[string, int64]): tuple[ok: bool, value: int64, next: int] =
  ## `||` over `&&` over bitwise, shifts, and sums. A lone sum is a value.
  ## Stops at `?`, `:`, and any other operator. A nested `?:` is not consumed.
  let left = andChain(tokens, at, ends, known)
  if not left.ok:
    return
  result.ok = true
  result.value = left.value
  result.next = left.next
  while true:
    let opAt = sig(tokens, result.next, ends)
    if opAt + 1 >= ends or tokens[opAt].text != "|" or tokens[opAt + 1].text != "|":
      return
    if opAt + 2 < ends and tokens[opAt + 2].text in ["=", "|"]:
      result.ok = false
      return
    let right = andChain(tokens, opAt + 2, ends, known)
    if not right.ok:
      result.ok = false
      return
    if result.value != 0 or right.value != 0:
      result.value = 1
    else:
      result.value = 0
    result.next = right.next

proc andBits(tokens: seq[Tok], lo, hi: int, known: Table[string, int64]): tuple[ok: bool, value: int64] =
  ## `||` over `&&`, as 0 or 1. `a && b || c` is `(a && b) || c`.
  ## `a || b && c` is `a || (b && c)`. An operand of `&&` may be a comparison,
  ## a bitwise expression, a shift, or a sum. Parentheses around the whole
  ## expression are fine. An unknown side, an increment, an assignment, and
  ## a call are not.
  var a = lo
  var b = hi
  var changed = true
  while changed and a < b:
    changed = false
    let open = sig(tokens, a, b)
    if open >= b or tokens[open].text != "(":
      break
    var close = b - 1
    while close > open and tokens[close].kind == tkPp:
      dec close
    if tokens[close].text == ")" and matchDelim(tokens, open, "(", ")") == close:
      a = open + 1
      b = close
      changed = true
  let folded = logicExpr(tokens, a, b, known)
  if not folded.ok or sig(tokens, folded.next, b) < b:
    return
  var saw = false
  var k = a
  while k < folded.next:
    if tokens[k].text == "&" or tokens[k].text == "|":
      saw = true
      break
    inc k
  if not saw:
    return
  result.ok = true
  result.value = folded.value

proc knownAndSpan(tokens: seq[Tok], lo, hi: int, known: Table[string, int64]): bool =
  ## `||` over `&&` of known comparisons, bitwise values, shifts, or sums.
  ## `a && b || c` is `(a && b) || c`.
  return andBits(tokens, lo, hi, known).ok

proc condExpr(tokens: seq[Tok], at, ends: int,
             known: Table[string, int64]): tuple[ok: bool, value: int64, next: int] =
  ## One `?:`, including a nested `?:` in either arm. The middle arm is an
  ## assignment or a comma. The right arm is not. `a ? b : c ? d : e` is
  ## `a ? b : (c ? d : e)`. `a ? b ? c : d : e` is `a ? (b ? c : d) : e`.
  proc armExpr(fromAt: int): tuple[ok: bool, value: int64, next: int] =
    let folded = logicExpr(tokens, fromAt, ends, known)
    if not folded.ok:
      return
    let qAt = sig(tokens, folded.next, ends)
    if qAt < ends and tokens[qAt].text == "?":
      return condExpr(tokens, fromAt, ends, known)
    result.ok = true
    result.value = folded.value
    result.next = folded.next
  let cond = logicExpr(tokens, at, ends, known)
  if not cond.ok:
    return
  let qAt = sig(tokens, cond.next, ends)
  if qAt >= ends or tokens[qAt].text != "?":
    return
  let mid = commaExpr(tokens, qAt + 1, ends, known)
  if not mid.ok:
    return
  let colon = sig(tokens, mid.next, ends)
  if colon >= ends or tokens[colon].text != ":":
    return
  let right = armExpr(colon + 1)
  if not right.ok:
    return
  result.ok = true
  result.next = right.next
  if cond.value != 0:
    result.value = mid.value
  else:
    result.value = right.value

proc exprStop(tokens: seq[Tok], nxt, hi: int): int =
  ## The `;` or `,` that ends this expression. A comma inside parentheses or
  ## in the middle of `?:` does not end it.
  result = nxt
  var tern = 0
  var depth = 0
  while result < hi:
    let t = tokens[result].text
    if t == "(" or t == "[":
      inc depth
    elif (t == ")" or t == "]") and depth > 0:
      dec depth
    elif depth == 0 and t == "?":
      inc tern
    elif depth == 0 and t == ":" and tern > 0:
      dec tern
    elif depth == 0 and tern == 0 and t in [";", ","]:
      return
    inc result

proc assignExpr(tokens: seq[Tok], at, ends: int,
               known: Table[string, int64]): tuple[ok: bool, value: int64, next: int] =
  ## A plain or compound assignment whose left side is one name, or anything
  ## tighter. Plain `=` keeps the right-hand side. `name op= rhs` keeps
  ## `name op rhs` when `name` is known. `==`, `++`, and `&&` are not this.
  ## A zero divisor on the right is not a value.
  let start = sig(tokens, at, ends)
  if start < ends and tokens[start].kind == tkIdent and
      not isKeyword(tokens[start].text):
    let opAt = sig(tokens, start + 1, ends)
    if opAt < ends:
      let eqAt = assignEq(tokens, opAt)
      if eqAt >= opAt and eqAt < ends:
        let rhs = assignExpr(tokens, eqAt + 1, ends, known)
        if not rhs.ok:
          return
        if eqAt == opAt:
          result.ok = true
          result.value = rhs.value
          result.next = rhs.next
          return
        if tokens[start].text notin known:
          return
        let op = tokens[opAt].text
        var folded: tuple[ok: bool, value: int64]
        if op == "<" or op == ">":
          folded = shiftOk(op, known[tokens[start].text], rhs.value)
        else:
          folded = foldBin(op, known[tokens[start].text], rhs.value)
        if not folded.ok:
          return
        result.ok = true
        result.value = folded.value
        result.next = rhs.next
        return
  let folded = logicExpr(tokens, start, ends, known)
  if not folded.ok:
    return
  let qAt = sig(tokens, folded.next, ends)
  if qAt < ends and tokens[qAt].text == "?":
    return condExpr(tokens, start, ends, known)
  result.ok = true
  result.value = folded.value
  result.next = folded.next

proc commaExpr(tokens: seq[Tok], at, ends: int,
              known: Table[string, int64]): tuple[ok: bool, value: int64, next: int] =
  ## The comma operator, left to right. The value is the rightmost operand.
  ## Each operand is an assignment or anything tighter. A zero divisor in an
  ## operand is not a value.
  proc oneOperand(fromAt: int): tuple[ok: bool, value: int64, next: int] =
    return assignExpr(tokens, fromAt, ends, known)
  let left = oneOperand(at)
  if not left.ok:
    return
  result.ok = true
  result.value = left.value
  result.next = left.next
  while true:
    let opAt = sig(tokens, result.next, ends)
    if opAt >= ends or tokens[opAt].text != ",":
      return
    let right = oneOperand(opAt + 1)
    if not right.ok:
      result.ok = false
      return
    result.value = right.value
    result.next = right.next

proc parenExpr(tokens: seq[Tok], at, ends: int,
              known: Table[string, int64]): tuple[ok: bool, value: int64, next: int] =
  ## The value inside one pair of parentheses. `at` is the `(`. A comma
  ## keeps the rightmost operand. A zero divisor or a shift that does not
  ## fit is not a value.
  if at >= ends or tokens[at].text != "(":
    return
  let close = matchDelim(tokens, at, "(", ")")
  if close <= at or close >= ends:
    return
  let folded = commaExpr(tokens, at + 1, close, known)
  if not folded.ok or sig(tokens, folded.next, close) < close:
    return
  result.ok = true
  result.value = folded.value
  result.next = close + 1

proc condAt(tokens: seq[Tok], lo, hi: int, known: Table[string, int64]): tuple[ok: bool, value: int64] =
  ## One `?:`, including a nested `?:`. The condition and each arm may be a
  ## sum, a shift, a comparison, a bitwise value, or `&&` / `||`. The value
  ## is the selected arm. Parentheses around the whole expression are fine.
  var a = lo
  var b = hi
  var changed = true
  while changed and a < b:
    changed = false
    let open = sig(tokens, a, b)
    if open >= b or tokens[open].text != "(":
      break
    var close = b - 1
    while close > open and tokens[close].kind == tkPp:
      dec close
    if tokens[close].text == ")" and matchDelim(tokens, open, "(", ")") == close:
      a = open + 1
      b = close
      changed = true
  let picked = condExpr(tokens, a, b, known)
  if not picked.ok or sig(tokens, picked.next, b) < b:
    return
  result.ok = true
  result.value = picked.value

proc knownCondSpan(tokens: seq[Tok], lo, hi: int, known: Table[string, int64]): bool =
  ## One `?:`, including a nested `?:` in either arm.
  return condAt(tokens, lo, hi, known).ok

proc knownCommaSpan(tokens: seq[Tok], lo, hi: int, known: Table[string, int64]): bool =
  ## A comma operator whose operands are known. The value is the rightmost.
  ## Parentheses around the span are fine. The span has to contain a comma.
  var a = lo
  var b = hi
  var changed = true
  while changed and a < b:
    changed = false
    let open = sig(tokens, a, b)
    if open >= b or tokens[open].text != "(":
      break
    var close = b - 1
    while close > open and tokens[close].kind == tkPp:
      dec close
    if tokens[close].text == ")" and matchDelim(tokens, open, "(", ")") == close:
      a = open + 1
      b = close
      changed = true
  let folded = commaExpr(tokens, a, b, known)
  if not folded.ok or sig(tokens, folded.next, b) < b:
    return false
  var k = a
  while k < folded.next:
    if tokens[k].text == ",":
      return true
    inc k
  false

proc knownAssignSpan(tokens: seq[Tok], lo, hi: int, known: Table[string, int64]): bool =
  ## A plain or compound assignment of a known value. The left side is one
  ## name. `==` is not this.
  let folded = assignExpr(tokens, lo, hi, known)
  if not folded.ok or sig(tokens, folded.next, hi) < hi:
    return false
  var k = lo
  while k < folded.next:
    let eqAt = assignEq(tokens, k)
    if eqAt >= k and eqAt < folded.next:
      return true
    inc k
  false

proc knownCtrl(tokens: seq[Tok], at, hi: int, known: Table[string, int64]): bool =
  ## The controlling expression of if, while, switch, or for is one known name,
  ## one comparison of two known values, one arithmetic, bitwise, or shift
  ## operator of two known values, `+` `-` over `*` `/` `%`, `|` over `^`
  ## over `&` of comparisons, shifts, and sums, `<<` or `>>` over a known sum, one `&&` or
  ## `||` of known comparisons, bitwise values, shifts, or sums, one `?:` of three known terms, or a unary
  ## `+`, `-`, `~`, or `!`.
  let paren = sig(tokens, at + 1, hi)
  if paren >= hi or tokens[paren].text != "(":
    return false
  let close = matchDelim(tokens, paren, "(", ")")
  if close <= paren:
    return false
  if tokens[at].text == "for":
    var depth = 0
    var semis: seq[int] = @[]
    var k = paren + 1
    while k < close:
      if tokens[k].text == "(":
        inc depth
      elif tokens[k].text == ")" and depth > 0:
        dec depth
      elif depth == 0 and tokens[k].text == ";":
        semis.add(k)
      inc k
    if semis.len < 2:
      return false
    let condLo = semis[0] + 1
    let condHi = semis[1]
    return knownNameSpan(tokens, condLo, condHi, known) or
      knownCmpSpan(tokens, condLo, condHi, known) or
      knownAddSpan(tokens, condLo, condHi, known) or
      knownUnarySpan(tokens, condLo, condHi, known) or
      knownAndSpan(tokens, condLo, condHi, known) or
      knownCondSpan(tokens, condLo, condHi, known) or
      knownCommaSpan(tokens, condLo, condHi, known) or
      knownAssignSpan(tokens, condLo, condHi, known)
  knownNameSpan(tokens, paren + 1, close, known) or
    knownCmpSpan(tokens, paren + 1, close, known) or
    knownAddSpan(tokens, paren + 1, close, known) or
    knownUnarySpan(tokens, paren + 1, close, known) or
    knownAndSpan(tokens, paren + 1, close, known) or
    knownCondSpan(tokens, paren + 1, close, known) or
    knownCommaSpan(tokens, paren + 1, close, known) or
    knownAssignSpan(tokens, paren + 1, close, known)

proc knownZeroDiv(tokens: seq[Tok], opAt, hi: int,
                 known: Table[string, int64]): string =
  ## Detail when this `/` or `%` divides by a known zero. A literal zero stays
  ## with citeZeroDiv. `/=` and `%=` stay with the compound assignment.
  ## The divisor may be a name, one `+` or `-` of a name, or parentheses
  ## around a known value. `++` and `--` are not this.
  if opAt + 1 >= hi or tokens[opAt].text notin ["/", "%"]:
    return
  let nxt = sig(tokens, opAt + 1, hi)
  if nxt >= hi or tokens[nxt].kind == tkNum or tokens[nxt].text == "=":
    return
  let term = termAt(tokens, nxt, hi, known)
  if not term.ok or term.value != 0:
    return
  var name = ""
  var many = false
  var k = nxt
  while k < term.next:
    if tokens[k].kind == tkIdent and not isKeyword(tokens[k].text):
      if name.len == 0:
        name = tokens[k].text
      elif name != tokens[k].text:
        many = true
    inc k
  if name.len > 0 and not many:
    return "division by zero '" & name & "'"
  "division by zero"

proc knownShiftCount(tokens: seq[Tok], at, hi: int,
                     known: Table[string, int64]): tuple[ok: bool, value: int64, next: int] =
  ## One known name, one `+` or `-` of that name, or parentheses around that.
  ## A sum, a product, and `++` are not a count here.
  let start = sig(tokens, at, hi)
  if start >= hi:
    return
  if tokens[start].text == "(":
    let inner = knownShiftCount(tokens, start + 1, hi, known)
    if not inner.ok:
      return
    let close = sig(tokens, inner.next, hi)
    if close >= hi or tokens[close].text != ")":
      return
    result.ok = true
    result.value = inner.value
    result.next = close + 1
    return
  if tokens[start].text in ["+", "-"] and start + 1 < hi and
      tokens[start + 1].text != tokens[start].text and tokens[start + 1].text != "=":
    let inner = knownShiftCount(tokens, start + 1, hi, known)
    if not inner.ok or (tokens[start].text == "-" and inner.value == low(int64)):
      return
    result.ok = true
    result.next = inner.next
    if tokens[start].text == "-":
      result.value = -inner.value
    else:
      result.value = inner.value
    return
  if tokens[start].kind == tkIdent and not isKeyword(tokens[start].text) and
      tokens[start].text in known:
    result.ok = true
    result.value = known[tokens[start].text]
    result.next = start + 1

proc outOfRangeCount(tokens: seq[Tok], at, hi: int, known: Table[string, int64]): bool =
  ## The shift count is a known value below 0 or at least 64, and it is not
  ## the start of a longer sum or product.
  let count = knownShiftCount(tokens, at, hi, known)
  if not count.ok:
    return false
  let after = sig(tokens, count.next, hi)
  if after < hi:
    let op = tokens[after].text
    let nxt = if after + 1 < hi: tokens[after + 1].text else: ""
    if op in ["+", "-"] and nxt == op:
      return false
    if op in ["+", "-", "*", "/", "%"] and nxt != "=":
      return false
  count.value < 0 or count.value >= 64

proc noteShiftCount(findings: var seq[Finding], path: string, tokens: seq[Tok],
                    j, hi: int, known: Table[string, int64]) =
  ## 12.2 and INT34-C when this token starts `<<` or `>>` and the count is
  ## a known value out of range. `<<=` and `>>=` skip the `=`.
  if j + 1 >= hi:
    return
  if tokens[j].text notin ["<", ">"] or tokens[j + 1].text != tokens[j].text:
    return
  var k = j + 2
  if k < hi and tokens[k].text == "=":
    inc k
  if outOfRangeCount(tokens, k, hi, known):
    findings.add(path, tokens[j].line, "12.2", "shift count is out of range", true)
    findings.add(path, tokens[j].line, "INT34-C", "shift count is out of range", true)

proc citeKnown(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## A straight-line integer. `n = 0` then `n` as a divisor is INT33-C.
  ## `n = 64` then `n` as a shift count is 12.2 and INT34-C. A copy of a
  ## known name keeps the value, and so does `+`, `-`, `*`, `/`, or `%` of two
  ## known values. A product that does not fit in int64 is dropped. A zero
  ## divisor is not a value. `if (n)`, `if (n == 0)`, `if (n + 1)`,
  ## `if (n * 1)`, and `if (-n)` are 14.3 when those values are known.
  ## `n = -m` keeps the negated value.
  ## A call, a conditional, a nested brace,
  ## and a preprocessor line clear the trail.
  var known = initTable[string, int64]()
  var brace = 0
  var paren = 0
  var bracket = 0
  var parenKind = newSeq[char]()
  var ternary = 0
  var j = lo
  while j < hi:
    let tok = tokens[j]
    if tok.text in ["if", "while", "switch", "for"] and knownCtrl(tokens, j, hi, known):
      findings.add(path, tok.line, "14.3", "controlling expression is invariant", true)
    if tok.kind == tkPp or tok.text in ["if", "for", "while", "do", "switch", "goto",
        "return", "break", "continue", "case", "default"]:
      known.clear()
      inc j
      continue
    if brace == 0 and bracket == 0 and tok.text == "?" :
      inc ternary
    elif brace == 0 and bracket == 0 and tok.text == ":" and ternary > 0:
      dec ternary
    if brace == 0 and bracket == 0 and tok.text == "?" :
      inc ternary
    elif brace == 0 and bracket == 0 and tok.text == ":" and ternary > 0:
      dec ternary
    if tok.text == "{":
      inc brace
      known.clear()
      inc j
      continue
    if tok.text == "}":
      if brace > 0:
        dec brace
      known.clear()
      inc j
      continue
    if tok.text == "(":
      var kind = 'g'
      if j > 0 and tokens[j - 1].kind == tkIdent and not isKeyword(tokens[j - 1].text):
        kind = 'c'
        if brace == 0 and paren == 0 and bracket == 0 and j > lo:
          known.clear()
      elif j > 0 and tokens[j - 1].text in ["if", "while", "for", "switch", "sizeof"]:
        kind = 'k'
      parenKind.add(kind)
      inc paren
      inc j
      continue
    if tok.text == ")":
      if paren > 0:
        dec paren
      if parenKind.len > 0:
        discard parenKind.pop()
      inc j
      continue
    if tok.text == "[":
      inc bracket
      inc j
      continue
    if tok.text == "]":
      if bracket > 0:
        dec bracket
      inc j
      continue
    if brace != 0 or bracket != 0:
      inc j
      continue
    if paren != 0:
      var grouping = parenKind.len > 0
      if grouping:
        for kind in parenKind:
          if kind != 'g':
            grouping = false
            break
      if grouping and ternary == 0 and j > 0 and tokens[j - 1].kind == tkIdent and
          not isKeyword(tokens[j - 1].text):
        let eqHere = assignEq(tokens, j)
        let name = tokens[j - 1].text
        let compound = eqHere > j and name in known and
          ((j + 1 == eqHere and
            tokens[j].text in ["+", "-", "*", "/", "%", "&", "|", "^"]) or
           (j + 2 == eqHere and (tokens[j].text == "<" or tokens[j].text == ">") and
            tokens[j + 1].text == tokens[j].text))
        if eqHere == j or compound:
          let fromAt = if eqHere == j: j + 1 else: eqHere + 1
          let rhs = assignExpr(tokens, fromAt, hi, known)
          if rhs.ok:
            let after = sig(tokens, rhs.next, hi)
            if after < hi and tokens[after].text in [")", ",", ";"]:
              if eqHere == j:
                known[name] = rhs.value
              else:
                var folded: tuple[ok: bool, value: int64]
                if tokens[j].text == "<" or tokens[j].text == ">":
                  folded = shiftOk(tokens[j].text, known[name], rhs.value)
                else:
                  folded = foldBin(tokens[j].text, known[name], rhs.value)
                if folded.ok:
                  known[name] = folded.value
                else:
                  known.del(name)
            elif name in known:
              known.del(name)
          elif name in known:
            known.del(name)
      if grouping and tok.text in ["/", "%"]:
        let detail = knownZeroDiv(tokens, j, hi, known)
        if detail.len > 0:
          findings.add(path, tok.line, "INT33-C", detail, true)
      if grouping:
        noteShiftCount(findings, path, tokens, j, hi, known)
      inc j
      continue
    let zeroDiv = knownZeroDiv(tokens, j, hi, known)
    if zeroDiv.len > 0:
      findings.add(path, tok.line, "INT33-C", zeroDiv, true)
    noteShiftCount(findings, path, tokens, j, hi, known)
    let eq = assignEq(tokens, j)
    if ternary == 0 and eq >= j and eq < hi and j > 0 and tokens[j - 1].kind == tkIdent and
        not isKeyword(tokens[j - 1].text):
      let name = tokens[j - 1].text
      let before = prevSig(tokens, j - 2)
      let thru = before >= lo and tokens[before].text in ["*", ".", ">"]
      if isDeclarator(tokens, j - 1, lo) or not thru:
        let nxt = eq + 1
        let lit = storedInt(tokens, nxt, hi)
        if j == eq and lit.ok and nxt + 1 < hi and tokens[nxt + 1].text in [";", ","]:
          known[name] = lit.value
        elif j == eq and nxt < hi and tokens[nxt].kind == tkIdent and
            not isKeyword(tokens[nxt].text) and tokens[nxt].text in known and
            nxt + 1 < hi and tokens[nxt + 1].text in [";", ","]:
          known[name] = known[tokens[nxt].text]
        elif j == eq:
          let one = termAt(tokens, nxt, hi, known)
          if one.ok and tokens[nxt].text in ["+", "-", "~", "!"] and one.next < hi and
              tokens[one.next].text in [";", ","]:
            known[name] = one.value
          else:
            let bin = knownBin(tokens, nxt, hi, known)
            if bin.ok:
              known[name] = bin.value
            else:
              let stop = exprStop(tokens, nxt, hi)
              let assigned = assignExpr(tokens, nxt, stop, known)
              if assigned.ok and sig(tokens, assigned.next, stop) >= stop:
                known[name] = assigned.value
              else:
                let cmp = cmpBits(tokens, nxt, stop, known)
                if cmp.ok:
                  known[name] = cmp.value
                else:
                  let bits = bitOrAt(tokens, nxt, stop, known)
                  if bits.ok and sig(tokens, bits.next, stop) >= stop:
                    known[name] = bits.value
                  else:
                    let conj = andBits(tokens, nxt, stop, known)
                    if conj.ok:
                      known[name] = conj.value
                    else:
                      let picked = condAt(tokens, nxt, stop, known)
                      if picked.ok:
                        known[name] = picked.value
                      elif name in known:
                        known.del(name)
        elif (j + 1 == eq and
            tokens[j].text in ["+", "-", "*", "/", "%", "&", "|", "^"]) or
            (j + 2 == eq and (tokens[j].text == "<" or tokens[j].text == ">") and
             tokens[j + 1].text == tokens[j].text):
          let stop = exprStop(tokens, eq + 1, hi)
          let rhs = assignExpr(tokens, eq + 1, stop, known)
          let whole = rhs.ok and sig(tokens, rhs.next, stop) >= stop
          if whole and tokens[j].text in ["/", "%"] and rhs.value == 0:
            let detail = if tokens[eq + 1].kind == tkIdent and
                sig(tokens, rhs.next, stop) <= eq + 2:
                "division by zero '" & tokens[eq + 1].text & "'"
              elif tokens[eq + 1].kind == tkNum:
                "division by literal zero"
              else:
                "division by zero"
            findings.add(path, tokens[j].line, "INT33-C", detail, true)
          if name in known:
            if whole:
              var folded: tuple[ok: bool, value: int64]
              if tokens[j].text == "<" or tokens[j].text == ">":
                folded = shiftOk(tokens[j].text, known[name], rhs.value)
              else:
                folded = foldBin(tokens[j].text, known[name], rhs.value)
              if folded.ok:
                known[name] = folded.value
              else:
                known.del(name)
            else:
              known.del(name)
        elif name in known:
          known.del(name)
    elif j > lo and (tok.text == "+" or tok.text == "-") and j + 1 < hi and
        tokens[j + 1].text == tok.text:
      # One `++` or `--`. Consume the second sign so `b++ + c` does not
      # treat the following `+` as another increment and drop `c`.
      let prev = tokens[j - 1]
      if prev.kind == tkIdent and not isKeyword(prev.text) and prev.text in known and
          prev.text != tok.text:
        known.del(prev.text)
      if j + 2 < hi and tokens[j + 2].kind == tkIdent and
          not isKeyword(tokens[j + 2].text) and tokens[j + 2].text in known:
        known.del(tokens[j + 2].text)
      inc j
    inc j

proc addUnseq(findings: var seq[Finding], path: string, line: int, name: string) =
  let text = "unsequenced modification of '" & name & "'"
  findings.add(path, line, "13.2", text, true)
  findings.add(path, line, "EXP30-C", text, true)

proc citeCallUnseq(findings: var seq[Finding], path: string, tokens: seq[Tok],
                   openAt, closeAt: int) =
  ## An argument increments a name that the same call also reads or increments.
  var depth = 0
  var bumped = initCountTable[string]()
  var seen = initCountTable[string]()
  var lineOf = initTable[string, int]()
  var j = openAt + 1
  while j < closeAt:
    let text = tokens[j].text
    if text == "(":
      inc depth
      inc j
      continue
    if text == ")" and depth > 0:
      dec depth
      inc j
      continue
    if depth == 0:
      let modAt = modifiedIdent(tokens, j, closeAt)
      if modAt == j and tokens[j].kind == tkIdent:
        bumped.inc(text)
        seen.inc(text)
        if text notin lineOf:
          lineOf[text] = tokens[j].line
        j += 3
        continue
      if modAt > j:
        let name = tokens[modAt].text
        bumped.inc(name)
        seen.inc(name)
        if name notin lineOf:
          lineOf[name] = tokens[modAt].line
        j = modAt + 1
        continue
      if tokens[j].kind == tkIdent and not isKeyword(text):
        seen.inc(text)
    inc j
  for name in bumped.keys:
    let n = bumped[name]
    if n > 1 or seen[name] > n:
      addUnseq(findings, path, lineOf[name], name)

proc citeUnseq(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 13.2 and CERT EXP30-C. `i = i++` and `f(i++, i)`.
  ## A `for` increment and `i = i + 1` are quiet. `sizeof(...)` is not evaluated.
  var i = 0
  while i < tokens.len:
    if tokens[i].text == "sizeof":
      let nxt = sig(tokens, i + 1, tokens.len)
      if nxt < tokens.len and tokens[nxt].text == "(":
        let close = matchDelim(tokens, nxt, "(", ")")
        if close > nxt:
          i = close + 1
          continue
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text) and
        i + 1 < tokens.len and assignEq(tokens, i + 1) == i + 1:
      let modAt = modifiedIdent(tokens, i + 2, tokens.len)
      if modAt >= 0 and tokens[modAt].text == tokens[i].text:
        addUnseq(findings, path, tokens[i].line, tokens[i].text)
    if tokens[i].text == "(" and i > 0 and tokens[i - 1].kind == tkIdent and
        not isKeyword(tokens[i - 1].text):
      let close = matchDelim(tokens, i, "(", ")")
      if close > i:
        citeCallUnseq(findings, path, tokens, i, close)
    inc i

proc bareArgName(tokens: seq[Tok], openAt, closeAt: int): string =
  ## The single identifier of a call, with wrapping parentheses allowed.
  result = ""
  if closeAt <= openAt:
    return
  var lo = openAt + 1
  var stop = closeAt
  while stop > lo + 1 and tokens[lo].text == "(" and tokens[stop - 1].text == ")":
    let inner = matchDelim(tokens, lo, "(", ")")
    if inner != stop - 1:
      break
    inc lo
    dec stop
  if stop == lo + 1 and tokens[lo].kind == tkIdent and not isKeyword(tokens[lo].text):
    return tokens[lo].text

proc takeUninit(tokens: seq[Tok], start, hi: int, uninit: var HashSet[string]): int =
  ## Locals declared without an initializer, from a type word through `;`.
  ## An array, a function, and a brace that opens a body are not taken.
  ## A call in the declaration drops the set: the callee may write.
  result = -1
  var paren = 0
  var bracket = 0
  var brace = 0
  var nameAt = -1
  var initialized = false
  var sawCall = false
  var j = start
  while j < hi:
    if tokens[j].kind == tkPp:
      break
    let text = tokens[j].text
    if text == "(":
      if paren == 0 and bracket == 0 and brace == 0:
        nameAt = -1
        initialized = false
        sawCall = true
      inc paren
    elif text == ")" and paren > 0:
      dec paren
    elif text == "[":
      if paren == 0 and bracket == 0 and brace == 0:
        nameAt = -1
        initialized = false
      inc bracket
    elif text == "]" and bracket > 0:
      dec bracket
    elif text == "{":
      if paren == 0 and bracket == 0 and brace == 0:
        if not initialized:
          return -1
        let close = matchDelim(tokens, j, "{", "}")
        if close < 0:
          return -1
        j = close + 1
        continue
      inc brace
    elif text == "}" and brace > 0:
      dec brace
    elif paren == 0 and bracket == 0 and brace == 0:
      if tokens[j].kind == tkIdent and not isKeyword(text):
        nameAt = j
        initialized = false
      elif text == "=":
        if nameAt >= 0:
          initialized = true
      elif text == "," or text == ";":
        if nameAt >= 0 and not initialized:
          uninit.incl(tokens[nameAt].text)
        nameAt = -1
        initialized = false
        if text == ";":
          if sawCall:
            uninit.clear()
          return j + 1
    inc j

proc storesMember(tokens: seq[Tok], nameAt, hi: int): bool =
  ## `s.x =`, `s.a[index].x =`, `(s).a.x =`, `(s.a).x =`,
  ## `(s.a[index]).x =`, `(s.a)[index].x =`, `s.a->x =`,
  ## `s.a[index]->x =`, and `s.a->b[index].x =` write a member.
  ## `s.x[i] =`, `s.x +=`, and `s->x` do not.
  var k = nameAt + 1
  if k < hi and tokens[k].text == ")" and k + 1 < hi and
      tokens[k + 1].text == ".":
    inc k
  if k >= hi or tokens[k].text != ".":
    return false
  while k + 1 < hi and tokens[k].text == "." and tokens[k + 1].kind == tkIdent:
    k += 2
    if k < hi and tokens[k].text == ")" and k + 1 < hi and
        tokens[k + 1].text == ".":
      inc k
    elif k < hi and tokens[k].text == ")" and k + 1 < hi and
        tokens[k + 1].text == "[":
      let endp = matchDelim(tokens, k + 1, "[", "]")
      if endp > k and endp + 1 < hi and tokens[endp + 1].text == ".":
        k = endp + 1
      elif endp > k and endp + 2 < hi and tokens[endp + 1].text == "-" and
          tokens[endp + 2].text == ">":
        k = endp + 1
    if k < hi and tokens[k].text == "[":
      let endb = matchDelim(tokens, k, "[", "]")
      if endb > k and endb + 1 < hi and tokens[endb + 1].text == ".":
        k = endb + 1
      elif endb > k and endb + 2 < hi and tokens[endb + 1].text == ")" and
          tokens[endb + 2].text == ".":
        k = endb + 2
      elif endb > k and endb + 2 < hi and tokens[endb + 1].text == "-" and
          tokens[endb + 2].text == ">":
        k = endb + 1
      elif endb > k and endb + 3 < hi and tokens[endb + 1].text == ")" and
          tokens[endb + 2].text == "-" and tokens[endb + 3].text == ">":
        k = endb + 2
    if k < hi and tokens[k].text == ")" and k + 2 < hi and
        tokens[k + 1].text == "-" and tokens[k + 2].text == ">":
      inc k
    if k + 2 < hi and tokens[k].text == "-" and tokens[k + 1].text == ">" and
        tokens[k + 2].kind == tkIdent:
      k += 3
      if k < hi and tokens[k].text == "[":
        let enda = matchDelim(tokens, k, "[", "]")
        if enda > k and enda + 1 < hi and tokens[enda + 1].text == ".":
          k = enda + 1
        elif enda > k and enda + 2 < hi and tokens[enda + 1].text == ")" and
            tokens[enda + 2].text == ".":
          k = enda + 2
  k < hi and tokens[k].text == "=" and assignEq(tokens, k) == k

proc citeUnread(findings: var seq[Finding], path: string, line: int, name: string) =
  let text = "uninitialized read of '" & name & "'"
  findings.add(path, line, "9.1", text, true)
  findings.add(path, line, "EXP33-C", text, true)

proc noteUninit(findings: var seq[Finding], path: string, tokens: seq[Tok],
                j, lo, hi: int, uninit: var HashSet[string]) =
  let name = tokens[j].text
  if name notin uninit:
    return
  let before = prevSig(tokens, j - 1)
  if before >= lo and tokens[before].text == "sizeof":
    return
  if before >= lo and tokens[before].text == "&":
    let earlier = prevSig(tokens, before - 1)
    if earlier < lo or tokens[earlier].text != "&":
      uninit.excl(name)
      return
  if storesMember(tokens, j, hi):
    return
  let thru = before >= lo and tokens[before].text in ["*", ".", ">"]
  if not thru and j + 1 < hi:
    let eq = assignEq(tokens, j + 1)
    if eq >= j + 1:
      if tokens[j + 1].text != "=" or eq != j + 1:
        citeUnread(findings, path, tokens[j].line, name)
      uninit.excl(name)
      return
  if modifiedIdent(tokens, j, hi) == j:
    uninit.excl(name)
  elif before >= lo and tokens[before].text in ["+", "-"] and
      before - 1 >= lo and tokens[before - 1].text == tokens[before].text:
    uninit.excl(name)
  citeUnread(findings, path, tokens[j].line, name)

proc citeUninit(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## MISRA C:2012 9.1 and CERT EXP33-C, the straight line. A scalar local
  ## with no initializer, read before a call, a conditional, or a nested brace.
  ## `q = p` keeps the fact when `p` is still uninitialized, including `p = p`.
  var uninit = initHashSet[string]()
  var brace = 0
  var paren = 0
  var bracket = 0
  var j = lo
  while j < hi:
    let tok = tokens[j]
    if tok.kind == tkPp:
      uninit.clear()
      inc j
      continue
    if tok.text == "{":
      inc brace
      inc j
      continue
    if tok.text == "}":
      if brace > 0:
        dec brace
      if brace == 0 and paren == 0 and bracket == 0:
        uninit.clear()
      inc j
      continue
    if tok.text == "(":
      if brace == 0 and paren == 0 and bracket == 0 and j > lo and
          tokens[j - 1].kind == tkIdent and not isKeyword(tokens[j - 1].text):
        uninit.clear()
      inc paren
      inc j
      continue
    if tok.text == ")":
      if paren > 0:
        dec paren
      inc j
      continue
    if tok.text == "[":
      inc bracket
      inc j
      continue
    if tok.text == "]":
      if bracket > 0:
        dec bracket
      inc j
      continue
    if brace != 0 or paren != 0 or bracket != 0:
      inc j
      continue
    let text = tok.text
    if text in ["if", "for", "while", "do", "switch", "goto", "return",
                "break", "continue", "case", "default"]:
      uninit.clear()
      inc j
      continue
    if tok.kind == tkIdent and not isKeyword(text) and j + 1 < hi and tokens[j + 1].text == ":":
      let prev = prevSig(tokens, j - 1)
      if prev < lo or tokens[prev].text in [";", "{", "}"]:
        uninit.clear()
        inc j
        continue
    if text in declWords:
      let prev = prevSig(tokens, j - 1)
      if prev < lo or tokens[prev].text in [";", "{", "}"]:
        let nxt = takeUninit(tokens, j, hi, uninit)
        if nxt > j:
          j = nxt
          continue
    if tok.kind == tkIdent:
      let wasUninit = text in uninit
      noteUninit(findings, path, tokens, j, lo, hi, uninit)
      if j + 3 < hi and tokens[j + 1].text == "=" and
          assignEq(tokens, j + 1) == j + 1 and
          tokens[j + 2].kind == tkIdent and not isKeyword(tokens[j + 2].text) and
          tokens[j + 3].text in [";", ","]:
        let rhs = tokens[j + 2].text
        if (rhs == text and wasUninit) or (rhs != text and rhs in uninit):
          uninit.incl(text)
    inc j

proc noteFreed(findings: var seq[Finding], path: string, tokens: seq[Tok],
               j, lo, hi: int, freed: var HashSet[string]) =
  let name = tokens[j].text
  if name notin freed:
    return
  let before = prevSig(tokens, j - 1)
  if before >= lo and tokens[before].text == "&":
    let earlier = prevSig(tokens, before - 1)
    if earlier < lo or tokens[earlier].text != "&":
      return
  let thru = before >= lo and tokens[before].text in ["*", ".", ">"]
  if not thru and j + 1 < hi:
    let eq = assignEq(tokens, j + 1)
    if eq == j + 1 and tokens[j + 1].text == "=":
      freed.excl(name)
      return
  findings.add(path, tokens[j].line, "MEM30-C",
    "use after free of '" & name & "'", true)

proc citeFreed(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## CERT MEM30-C, the straight line. `free(p)` then a use of `p`
  ## before a store, another call, a conditional, or a nested brace.
  var freed = initHashSet[string]()
  var brace = 0
  var paren = 0
  var bracket = 0
  var j = lo
  while j < hi:
    let tok = tokens[j]
    if tok.kind == tkPp:
      freed.clear()
      inc j
      continue
    if tok.text == "{":
      inc brace
      inc j
      continue
    if tok.text == "}":
      if brace > 0:
        dec brace
      if brace == 0 and paren == 0 and bracket == 0:
        freed.clear()
      inc j
      continue
    if tok.text == "(":
      if brace == 0 and paren == 0 and bracket == 0 and j > lo and
          tokens[j - 1].kind == tkIdent and not isKeyword(tokens[j - 1].text):
        if tokens[j - 1].text == "free":
          let close = matchDelim(tokens, j, "(", ")")
          if close > j:
            let name = bareArgName(tokens, j, close)
            if name.len > 0:
              if name in freed:
                findings.add(path, tokens[j - 1].line, "MEM30-C",
                  "use after free of '" & name & "'", true)
              else:
                freed.incl(name)
        else:
          freed.clear()
      inc paren
      inc j
      continue
    if tok.text == ")":
      if paren > 0:
        dec paren
      inc j
      continue
    if tok.text == "[":
      inc bracket
      inc j
      continue
    if tok.text == "]":
      if bracket > 0:
        dec bracket
      inc j
      continue
    if brace != 0 or paren != 0 or bracket != 0:
      inc j
      continue
    let text = tok.text
    if text in ["if", "for", "while", "do", "switch", "goto", "return",
                "break", "continue", "case", "default"]:
      freed.clear()
      inc j
      continue
    if tok.kind == tkIdent and not isKeyword(text) and j + 1 < hi and tokens[j + 1].text == ":":
      let prev = prevSig(tokens, j - 1)
      if prev < lo or tokens[prev].text in [";", "{", "}"]:
        freed.clear()
        inc j
        continue
    if tok.kind == tkIdent:
      noteFreed(findings, path, tokens, j, lo, hi, freed)
      if j + 3 < hi and tokens[j + 1].text == "=" and assignEq(tokens, j + 1) == j + 1 and
          tokens[j + 2].kind == tkIdent and not isKeyword(tokens[j + 2].text) and
          tokens[j + 2].text in freed and tokens[j + 3].text in [";", ","]:
        freed.incl(text)
    inc j

proc parenObject(tokens: seq[Tok], openAt: int): tuple[nameAt: int, star: bool, array: bool] =
  ## One declarator name in `()`, with stars, qualifiers, wrapping
  ## parentheses, and brackets. `star` means a `*` sits in the group, so a
  ## following `[` is the pointee unless the brackets are inside. `array`
  ## means a `[` sits inside, as in `int (a[2])` or `int (*a[2])`.
  ## A second name outside the brackets is not this form.
  ## The caller decides what a `(` after the close means.
  result = (-1, false, false)
  let close = matchDelim(tokens, openAt, "(", ")")
  if close < 0:
    return
  var nameAt = -1
  var star = false
  var array = false
  var depth = 0
  var brackets = 0
  var j = openAt + 1
  while j < close:
    if tokens[j].kind == tkPp:
      inc j
      continue
    let text = tokens[j].text
    if text == "[":
      array = true
      inc brackets
    elif text == "]" and brackets > 0:
      dec brackets
    elif brackets > 0:
      discard
    elif text == "(":
      inc depth
    elif text == ")":
      if depth == 0:
        return
      dec depth
    elif text == "*":
      star = true
    elif text == "const" or text == "volatile" or text == "restrict":
      discard
    elif tokens[j].kind == tkIdent and not isKeyword(text):
      if nameAt >= 0:
        return
      nameAt = j
    else:
      return
    inc j
  if nameAt < 0:
    return
  return (nameAt, star, array)

proc takeLocal(tokens: seq[Tok], start, hi: int, autos, persists,
    autoArr: var HashSet[string]): int =
  ## One declaration, from its first specifier through `;`.
  ## `static` and `extern` outlive the block. A tag before `{` is not an object.
  ## One name in parentheses is that object. A star there keeps a following
  ## `[` from making an array. Brackets inside the parentheses are an array.
  ## A star and a `(` after the group is a pointer to a function.
  ## No star there is a function and is not taken.
  ## A `[` after the name at depth 0 records an automatic array.
  result = -1
  var paren = 0
  var bracket = 0
  var brace = 0
  var nameAt = -1
  var kept = false
  var arrayName = false
  var pointeeBound = false
  var j = start
  while j < hi:
    if tokens[j].kind == tkPp:
      inc j
      continue
    let text = tokens[j].text
    if text == "(":
      if paren == 0 and bracket == 0 and brace == 0:
        let grouped = parenObject(tokens, j)
        if grouped.nameAt >= 0:
          let close = matchDelim(tokens, j, "(", ")")
          if close < 0:
            return -1
          var nxt = close + 1
          let funcTail = nxt < hi and tokens[nxt].text == "("
          if funcTail:
            let params = matchDelim(tokens, nxt, "(", ")")
            if params < 0:
              return -1
            nxt = params + 1
          if funcTail and not grouped.star:
            j = nxt
            continue
          nameAt = grouped.nameAt
          pointeeBound = grouped.star and not grouped.array
          if grouped.array:
            arrayName = true
          j = nxt
          continue
        nameAt = -1
        arrayName = false
        pointeeBound = false
      inc paren
    elif text == ")" and paren > 0:
      dec paren
    elif text == "[":
      if paren == 0 and bracket == 0 and brace == 0 and nameAt >= 0 and
          not pointeeBound:
        arrayName = true
      inc bracket
    elif text == "]" and bracket > 0:
      dec bracket
    elif text == "{":
      if paren == 0 and bracket == 0 and brace == 0:
        let prev = prevSig(tokens, j - 1)
        if prev < 0 or tokens[prev].text != "=":
          nameAt = -1
          arrayName = false
          pointeeBound = false
        let close = matchDelim(tokens, j, "{", "}")
        if close < 0:
          return -1
        j = close + 1
        continue
      inc brace
    elif text == "}" and brace > 0:
      dec brace
    elif paren == 0 and bracket == 0 and brace == 0:
      if text == "static" or text == "extern":
        kept = true
      elif tokens[j].kind == tkIdent and not isKeyword(text):
        nameAt = j
        pointeeBound = false
      elif text == "," or text == ";":
        if nameAt >= 0:
          let name = tokens[nameAt].text
          if kept:
            persists.incl(name)
          elif arrayName:
            autoArr.incl(name)
            autos.incl(name)
          else:
            autos.incl(name)
        arrayName = false
        nameAt = -1
        pointeeBound = false
        if text == ";":
          return j + 1
    inc j

proc pointerCastType(tokens: seq[Tok], openAt, closeAt: int): bool

proc returnedObject(tokens: seq[Tok], retAt, hi: int): int =
  ## The object of `return &name` or `return &name.member`, or -1.
  ## Wrapping parentheses and one pointer cast are allowed.
  ## `return &name.mid.member` is that same object. Up to five subscripts
  ## may follow those members. Two members may follow that subscript,
  ## and up to five subscripts may follow those members. One member
  ## after the later subscript is that same object, and so is a second
  ## member there. An arrow, an element, a third member, a sixth subscript,
  ## a third member after the first subscript, and a third member after
  ## the later subscript are quiet.
  result = -1
  var j = retAt + 1
  var paren = 0
  while j < hi and tokens[j].text == "(":
    let close = matchDelim(tokens, j, "(", ")")
    if close > j and pointerCastType(tokens, j, close):
      j = close + 1
      break
    inc paren
    inc j
  if j >= hi or tokens[j].text != "&":
    return
  if j + 1 < hi and tokens[j + 1].text == "&":
    return
  inc j
  while j < hi and tokens[j].text == "(":
    inc paren
    inc j
  if j >= hi or tokens[j].kind != tkIdent or isKeyword(tokens[j].text):
    return
  result = j
  inc j
  var members = 0
  while members < 2 and j + 1 < hi and tokens[j].text == "." and
      tokens[j + 1].kind == tkIdent and not isKeyword(tokens[j + 1].text):
    j = j + 2
    inc members
  if members > 0:
    var groups = 0
    while groups < 5 and j < hi and tokens[j].text == "[":
      let close = matchDelim(tokens, j, "[", "]")
      if close < 0:
        return -1
      j = close + 1
      inc groups
    if groups > 0:
      var after = 0
      while after < 2 and j + 1 < hi and tokens[j].text == "." and
          tokens[j + 1].kind == tkIdent and not isKeyword(tokens[j + 1].text):
        j = j + 2
        inc after
      if after > 0:
        var tail = 0
        while tail < 5 and j < hi and tokens[j].text == "[":
          let close = matchDelim(tokens, j, "[", "]")
          if close < 0:
            return -1
          j = close + 1
          inc tail
        if tail > 0:
          var late = 0
          while late < 2 and j + 1 < hi and tokens[j].text == "." and
              tokens[j + 1].kind == tkIdent and not isKeyword(tokens[j + 1].text):
            j = j + 2
            inc late
  var closed = 0
  while j < hi and closed < paren and tokens[j].text == ")":
    inc closed
    inc j
  if j < hi and tokens[j].text in [".", "[", "-"]:
    return -1
  if j >= hi or tokens[j].text != ";":
    return -1

proc returnedElement(tokens: seq[Tok], retAt, hi: int): int =
  ## The array of `return &name[index]`, or -1. Up to five subscripts.
  ## A pointer cast may sit in front. Two members may follow the
  ## subscripts. A sixth subscript, a third member, and an arrow stay quiet.
  result = -1
  var j = retAt + 1
  var paren = 0
  while j < hi and tokens[j].text == "(":
    let close = matchDelim(tokens, j, "(", ")")
    if close > j and pointerCastType(tokens, j, close):
      j = close + 1
      break
    inc paren
    inc j
  if j >= hi or tokens[j].text != "&":
    return
  if j + 1 < hi and tokens[j + 1].text == "&":
    return
  inc j
  while j < hi and tokens[j].text == "(":
    inc paren
    inc j
  if j >= hi or tokens[j].kind != tkIdent or isKeyword(tokens[j].text):
    return
  result = j
  inc j
  if j >= hi or tokens[j].text != "[":
    return -1
  var groups = 0
  while groups < 5 and j < hi and tokens[j].text == "[":
    let close = matchDelim(tokens, j, "[", "]")
    if close < 0:
      return -1
    j = close + 1
    inc groups
  var members = 0
  while members < 2 and j + 1 < hi and tokens[j].text == "." and
      tokens[j + 1].kind == tkIdent and not isKeyword(tokens[j + 1].text):
    j = j + 2
    inc members
  var closed = 0
  while j < hi and closed < paren and tokens[j].text == ")":
    inc closed
    inc j
  if j < hi and tokens[j].text in [".", "[", "-"]:
    return -1
  if j >= hi or tokens[j].text != ";":
    return -1

proc plainReturn(tokens: seq[Tok], retAt, hi: int): string =
  ## The ident of `return name`, with wrapping parentheses.
  ## `&`, a call, a member, and an element stay empty.
  result = ""
  var j = retAt + 1
  var paren = 0
  while j < hi and tokens[j].text == "(":
    inc paren
    inc j
  if j >= hi or tokens[j].kind != tkIdent or isKeyword(tokens[j].text):
    return
  result = tokens[j].text
  inc j
  var closed = 0
  while j < hi and closed < paren and tokens[j].text == ")":
    inc closed
    inc j
  if closed != paren:
    return ""
  if j < hi and tokens[j].text in [".", "[", "-", "("]:
    return ""
  if j >= hi or tokens[j].text != ";":
    return ""

proc parenParamNames(tokens: seq[Tok], openAt, closeAt: int): seq[string] =
  ## Parameter names written in parentheses. `int (x)`, `int ((x))`,
  ## `int (*p)`, `int *(p)`, and `int (a)[N]` are that parameter.
  ## A star and a `(` after the group is a pointer to a function.
  ## No star there is a function. Brackets inside still name that parameter.
  var depth = 0
  var k = openAt + 1
  while k < closeAt:
    let text = tokens[k].text
    if text == "(" or text == "[":
      if depth == 0 and text == "(":
        let close = matchDelim(tokens, k, "(", ")")
        if close > k and close < closeAt:
          let grouped = parenObject(tokens, k)
          if grouped.nameAt >= 0:
            var nxt = close + 1
            if nxt < closeAt and tokens[nxt].text == "(":
              let params = matchDelim(tokens, nxt, "(", ")")
              if params > nxt and params < closeAt:
                if grouped.star:
                  result.add(tokens[grouped.nameAt].text)
                k = params + 1
                continue
            result.add(tokens[grouped.nameAt].text)
            k = close + 1
            continue
      inc depth
    elif (text == ")" or text == "]") and depth > 0:
      dec depth
    inc k

proc citeDangling(findings: var seq[Finding], path: string, tokens: seq[Tok],
                  openAt, closeAt, bodyLo, bodyHi: int) =
  ## MISRA C:2012 18.6. `return &` of a non-static local or a parameter.
  ## `p = &name` or `p = &name.member` then `return p`, including `q = p`,
  ## on this straight line. `return &a[index]` is the same address when `a`
  ## is an automatic array. A pointer, a parameter array, a static array,
  ## an arrow, and a sixth subscript stay quiet. `return &name.member`,
  ## `return &name.mid.member`, and `return &array[index].mid.member` are
  ## the same address. A third member stays quiet. A parameter written
  ## `int (name)` is that parameter.
  var autos = initHashSet[string]()
  var persists = initHashSet[string]()
  var autoArr = initHashSet[string]()
  var params = initHashSet[string]()
  for name in simpleParamNames(tokens, openAt, closeAt):
    params.incl(name)
  for name in parenParamNames(tokens, openAt, closeAt):
    params.incl(name)
  proc outlives(name: string): bool =
    name in params or (name in autos and name notin persists)
  proc escapedName(at: int): int =
    result = returnedObject(tokens, at, bodyHi)
    if result >= 0 and outlives(tokens[result].text):
      return
    result = returnedElement(tokens, at, bodyHi)
    if result >= 0 and tokens[result].text in autoArr:
      return
    result = -1
  proc addressStore(eqAt: int): tuple[seen: bool, name: string] =
    ## `p = &name`, with parentheses around the address or after `&`.
    ## Two members, or up to five subscripts and two members. An arrow,
    ## a third member, a sixth subscript, and `&&` stay unseen.
    result = (false, "")
    var k = eqAt + 1
    var depth = 0
    while k < bodyHi and tokens[k].text == "(":
      let close = matchDelim(tokens, k, "(", ")")
      if close > k and pointerCastType(tokens, k, close):
        k = close + 1
        break
      inc depth
      inc k
    if k >= bodyHi or tokens[k].text != "&":
      return
    if k + 1 < bodyHi and tokens[k + 1].text == "&":
      return
    inc k
    while k < bodyHi and tokens[k].text == "(":
      inc depth
      inc k
    if k >= bodyHi or tokens[k].kind != tkIdent or isKeyword(tokens[k].text):
      return
    let obj = tokens[k].text
    inc k
    var indexed = false
    if k < bodyHi and tokens[k].text == "[":
      indexed = true
      var groups = 0
      while groups < 5 and k < bodyHi and tokens[k].text == "[":
        let close = matchDelim(tokens, k, "[", "]")
        if close < 0:
          return
        k = close + 1
        inc groups
    elif k + 1 < bodyHi and tokens[k].text == "." and
        tokens[k + 1].kind == tkIdent and not isKeyword(tokens[k + 1].text):
      var members = 0
      while members < 2 and k + 1 < bodyHi and tokens[k].text == "." and
          tokens[k + 1].kind == tkIdent and not isKeyword(tokens[k + 1].text):
        k = k + 2
        inc members
      var groups = 0
      while groups < 5 and k < bodyHi and tokens[k].text == "[":
        let close = matchDelim(tokens, k, "[", "]")
        if close < 0:
          return
        k = close + 1
        inc groups
      if groups > 0:
        var after = 0
        while after < 2 and k + 1 < bodyHi and tokens[k].text == "." and
            tokens[k + 1].kind == tkIdent and not isKeyword(tokens[k + 1].text):
          k = k + 2
          inc after
        if after > 0:
          var tail = 0
          while tail < 5 and k < bodyHi and tokens[k].text == "[":
            let close = matchDelim(tokens, k, "[", "]")
            if close < 0:
              return
            k = close + 1
            inc tail
          if tail > 0:
            var late = 0
            while late < 2 and k + 1 < bodyHi and tokens[k].text == "." and
                tokens[k + 1].kind == tkIdent and not isKeyword(tokens[k + 1].text):
              k = k + 2
              inc late
    if indexed:
      var members = 0
      while members < 2 and k + 1 < bodyHi and tokens[k].text == "." and
          tokens[k + 1].kind == tkIdent and not isKeyword(tokens[k + 1].text):
        k = k + 2
        inc members
    var closed = 0
    while k < bodyHi and closed < depth and tokens[k].text == ")":
      inc closed
      inc k
    if closed != depth:
      return
    if k < bodyHi and tokens[k].text in [".", "[", "-", "("]:
      return
    if k >= bodyHi or tokens[k].text notin [";", ","]:
      return
    result.seen = true
    if indexed:
      if obj in autoArr:
        result.name = obj
    elif outlives(obj):
      result.name = obj
  var paren = 0
  var bracket = 0
  var j = bodyLo
  while j < bodyHi:
    let text = tokens[j].text
    if text == "(":
      inc paren
    elif text == ")" and paren > 0:
      dec paren
    elif text == "[":
      inc bracket
    elif text == "]" and bracket > 0:
      dec bracket
    elif paren == 0 and bracket == 0 and text in declWords:
      let prev = prevSig(tokens, j - 1)
      if prev < bodyLo or tokens[prev].text in [";", "{", "}", ":"]:
        let nxt = takeLocal(tokens, j, bodyHi, autos, persists, autoArr)
        if nxt > j:
          j = nxt
          continue
    elif paren == 0 and bracket == 0 and text == "for":
      ## The init is inside `(`. A direct return of that object still cites.
      ## A copy in the body stays with the nested brace.
      let open = j + 1
      if open < bodyHi and tokens[open].text == "(":
        var k = open + 1
        while k < bodyHi and tokens[k].text != ";" and tokens[k].text != ")":
          if tokens[k].kind == tkPp:
            inc k
            continue
          if tokens[k].text in declWords:
            let prev = prevSig(tokens, k - 1)
            if prev < bodyLo or tokens[prev].text == "(":
              let nxt = takeLocal(tokens, k, bodyHi, autos, persists, autoArr)
              if nxt > k:
                break
          inc k
    inc j
  var held = initTable[string, string]()
  var brace = 0
  var depthParen = 0
  var depthBracket = 0
  j = bodyLo
  while j < bodyHi:
    let tok = tokens[j]
    if tok.kind == tkPp:
      held.clear()
      inc j
      continue
    if tok.text == "{":
      inc brace
      inc j
      continue
    if tok.text == "}":
      if brace > 0:
        dec brace
      if brace == 0 and depthParen == 0 and depthBracket == 0:
        held.clear()
      inc j
      continue
    if tok.text == "(":
      if brace == 0 and depthParen == 0 and depthBracket == 0 and j > bodyLo and
          tokens[j - 1].kind == tkIdent and not isKeyword(tokens[j - 1].text):
        held.clear()
      inc depthParen
      inc j
      continue
    if tok.text == ")":
      if depthParen > 0:
        dec depthParen
      inc j
      continue
    if tok.text == "[":
      inc depthBracket
      inc j
      continue
    if tok.text == "]":
      if depthBracket > 0:
        dec depthBracket
      inc j
      continue
    if brace != 0 or depthParen != 0 or depthBracket != 0:
      if tok.text == "return":
        let nameAt = escapedName(j)
        if nameAt >= 0:
          findings.add(path, tokens[j].line, "18.6",
            "address of '" & tokens[nameAt].text & "' outlives it", true)
      inc j
      continue
    let text = tok.text
    if text in ["if", "for", "while", "do", "switch", "goto",
                "break", "continue", "case", "default"]:
      held.clear()
      inc j
      continue
    if tok.kind == tkIdent and not isKeyword(text) and j + 1 < bodyHi and
        tokens[j + 1].text == ":":
      let prev = prevSig(tokens, j - 1)
      if prev < bodyLo or tokens[prev].text in [";", "{", "}"]:
        held.clear()
        inc j
        continue
    if text == "return":
      let nameAt = escapedName(j)
      if nameAt >= 0:
        findings.add(path, tokens[j].line, "18.6",
          "address of '" & tokens[nameAt].text & "' outlives it", true)
      else:
        let carried = plainReturn(tokens, j, bodyHi)
        if carried.len > 0 and carried in held:
          findings.add(path, tokens[j].line, "18.6",
            "address of '" & held[carried] & "' outlives it", true)
      held.clear()
      inc j
      continue
    if tok.kind == tkIdent and not isKeyword(text):
      let before = prevSig(tokens, j - 1)
      let thru = before >= bodyLo and tokens[before].text in ["*", ".", ">"]
      if not thru and j + 1 < bodyHi and tokens[j + 1].text == "=" and
          assignEq(tokens, j + 1) == j + 1:
        let got = addressStore(j + 1)
        if got.seen:
          if got.name.len > 0:
            held[text] = got.name
          elif text in held:
            held.del(text)
        elif j + 3 < bodyHi and tokens[j + 2].kind == tkIdent and
            not isKeyword(tokens[j + 2].text) and
            tokens[j + 3].text in [";", ","] and tokens[j + 2].text in held:
          held[text] = held[tokens[j + 2].text]
        elif text in held:
          held.del(text)
    inc j

proc freeOfAddress(tokens: seq[Tok], openAt, closeAt: int): bool =
  ## `free(&x)`, with wrapping parentheses. A cast and `&*` stay quiet.
  if closeAt <= openAt:
    return false
  var lo = openAt + 1
  var stop = closeAt
  while stop > lo + 1 and tokens[lo].text == "(" and tokens[stop - 1].text == ")":
    let inner = matchDelim(tokens, lo, "(", ")")
    if inner != stop - 1:
      break
    inc lo
    dec stop
  if lo >= stop or tokens[lo].text != "&":
    return false
  if lo + 1 < stop and tokens[lo + 1].text in ["&", "*"]:
    return false
  true

proc noteClosed(findings: var seq[Finding], path: string, tokens: seq[Tok],
                j, lo, hi: int, closed: var HashSet[string]) =
  let name = tokens[j].text
  if name notin closed:
    return
  let before = prevSig(tokens, j - 1)
  if before >= lo and tokens[before].text == "&":
    let earlier = prevSig(tokens, before - 1)
    if earlier < lo or tokens[earlier].text != "&":
      return
  let thru = before >= lo and tokens[before].text in ["*", ".", ">"]
  if not thru and j + 1 < hi:
    let eq = assignEq(tokens, j + 1)
    if eq == j + 1 and tokens[j + 1].text == "=":
      closed.excl(name)
      return
  let text = "use after close of '" & name & "'"
  findings.add(path, tokens[j].line, "22.6", text, true)
  findings.add(path, tokens[j].line, "FIO46-C", text, true)

proc citeClosed(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## MISRA C:2012 22.6 and CERT FIO46-C. `fclose(fp)` then a use of `fp`
  ## before a store, another call, a conditional, or a nested brace.
  var closed = initHashSet[string]()
  var brace = 0
  var paren = 0
  var bracket = 0
  var j = lo
  while j < hi:
    let tok = tokens[j]
    if tok.kind == tkPp:
      closed.clear()
      inc j
      continue
    if tok.text == "{":
      inc brace
      inc j
      continue
    if tok.text == "}":
      if brace > 0:
        dec brace
      if brace == 0 and paren == 0 and bracket == 0:
        closed.clear()
      inc j
      continue
    if tok.text == "(":
      if brace == 0 and paren == 0 and bracket == 0 and j > lo and
          tokens[j - 1].kind == tkIdent and not isKeyword(tokens[j - 1].text):
        if tokens[j - 1].text == "fclose":
          let close = matchDelim(tokens, j, "(", ")")
          if close > j:
            let name = bareArgName(tokens, j, close)
            if name.len > 0:
              let text = "use after close of '" & name & "'"
              if name in closed:
                findings.add(path, tokens[j - 1].line, "22.6", text, true)
                findings.add(path, tokens[j - 1].line, "FIO46-C", text, true)
              else:
                closed.incl(name)
        else:
          closed.clear()
      inc paren
      inc j
      continue
    if tok.text == ")":
      if paren > 0:
        dec paren
      inc j
      continue
    if tok.text == "[":
      inc bracket
      inc j
      continue
    if tok.text == "]":
      if bracket > 0:
        dec bracket
      inc j
      continue
    if brace != 0 or paren != 0 or bracket != 0:
      inc j
      continue
    let text = tok.text
    if text in ["if", "for", "while", "do", "switch", "goto", "return",
                "break", "continue", "case", "default"]:
      closed.clear()
      inc j
      continue
    if tok.kind == tkIdent and not isKeyword(text) and j + 1 < hi and tokens[j + 1].text == ":":
      let prev = prevSig(tokens, j - 1)
      if prev < lo or tokens[prev].text in [";", "{", "}"]:
        closed.clear()
        inc j
        continue
    if tok.kind == tkIdent:
      noteClosed(findings, path, tokens, j, lo, hi, closed)
      if j + 3 < hi and tokens[j + 1].text == "=" and assignEq(tokens, j + 1) == j + 1 and
          tokens[j + 2].kind == tkIdent and not isKeyword(tokens[j + 2].text) and
          tokens[j + 2].text in closed and tokens[j + 3].text in [";", ","]:
        closed.incl(text)
    inc j

proc staleFn(name: string): bool =
  name in ["getenv", "setlocale", "localeconv", "strerror",
           "asctime", "ctime", "gmtime", "localtime"]

proc declStar(tokens: seq[Tok], starAt: int): bool =
  ## The `*` at starAt belongs to a declarator. A dereference has no type
  ## word and no typedef name before it.
  var k = prevSig(tokens, starAt - 1)
  while k >= 0:
    let text = tokens[k].text
    if text == "(":
      let close = matchDelim(tokens, k, "(", ")")
      if close > starAt:
        k = prevSig(tokens, k - 1)
        continue
      return false
    if text in ["*", "const", "volatile", "restrict", "static", "extern",
                "auto", "register", "inline", "signed", "unsigned"]:
      k = prevSig(tokens, k - 1)
      continue
    if text in declWords:
      return true
    if tokens[k].kind == tkIdent and not isKeyword(text):
      return true
    return false
  false

proc callDest(tokens: seq[Tok], callAt: int): string =
  ## The name in `name = callee`. A member or a dereference is not that name.
  ## Parentheses around the name are that name when the star sits outside
  ## them: `char *(name) = callee` and `(name) = callee`. A star inside
  ## the declarator, `char (*name) = callee`, is that name. A star written
  ## before those parentheses, `*(name) =`, and `(*name) =`, are dereferences.
  result = ""
  let eq = prevSig(tokens, callAt - 1)
  if eq < 1 or tokens[eq].text != "=" or assignEq(tokens, eq) != eq:
    return
  let raw = prevSig(tokens, eq - 1)
  let nameAt = plainName(tokens, raw)
  if nameAt < 0 or tokens[nameAt].kind != tkIdent or isKeyword(tokens[nameAt].text):
    return
  let before = prevSig(tokens, nameAt - 1)
  if before >= 0 and tokens[before].text in [".", ">"]:
    return
  if before >= 0 and tokens[before].text == "*" and not declStar(tokens, before):
    return
  if raw >= 0 and raw != nameAt and tokens[raw].text == ")":
    let openAt = parenOpen(tokens, raw)
    if openAt >= 0:
      let ahead = prevSig(tokens, openAt - 1)
      if ahead >= 0 and tokens[ahead].text == "*" and not declStar(tokens, ahead):
        return
      if ahead >= 0 and tokens[ahead].text in [".", ">"]:
        return
  return tokens[nameAt].text

proc citeStaleUse(findings: var seq[Finding], path: string, line: int, name, fn: string) =
  let text = "pointer '" & name & "' from " & fn & " is used after another call"
  findings.add(path, line, "21.20", text, true)
  findings.add(path, line, "ENV34-C", text, true)

proc citeStale(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## MISRA C:2012 21.20 and CERT ENV34-C. A pointer stored from getenv,
  ## setlocale, localeconv, strerror, asctime, ctime, gmtime, or localtime,
  ## used after another call of that same function on this straight line.
  var source = initTable[string, string]()
  var stale = initTable[string, string]()
  var brace = 0
  var paren = 0
  var bracket = 0
  var j = lo
  while j < hi:
    let tok = tokens[j]
    if tok.kind == tkPp:
      source.clear()
      stale.clear()
      inc j
      continue
    if tok.text == "{":
      inc brace
      inc j
      continue
    if tok.text == "}":
      if brace > 0:
        dec brace
      if brace == 0 and paren == 0 and bracket == 0:
        source.clear()
        stale.clear()
      inc j
      continue
    if tok.text == "(":
      if brace == 0 and paren == 0 and bracket == 0 and j > lo and
          tokens[j - 1].kind == tkIdent and not isKeyword(tokens[j - 1].text) and
          staleFn(tokens[j - 1].text):
        let fn = tokens[j - 1].text
        let dest = callDest(tokens, j - 1)
        var drop: seq[string] = @[]
        for name, fromFn in source:
          if fromFn == fn and name != dest:
            drop.add(name)
        for name in drop:
          stale[name] = fn
          source.del(name)
        if dest.len > 0:
          source[dest] = fn
          if dest in stale:
            stale.del(dest)
      inc paren
      inc j
      continue
    if tok.text == ")":
      if paren > 0:
        dec paren
      inc j
      continue
    if tok.text == "[":
      inc bracket
      inc j
      continue
    if tok.text == "]":
      if bracket > 0:
        dec bracket
      inc j
      continue
    if brace != 0 or paren != 0 or bracket != 0:
      inc j
      continue
    let text = tok.text
    if text in ["if", "for", "while", "do", "switch", "goto", "return",
                "break", "continue", "case", "default"]:
      source.clear()
      stale.clear()
      inc j
      continue
    if tok.kind == tkIdent and not isKeyword(text) and j + 1 < hi and tokens[j + 1].text == ":":
      let prev = prevSig(tokens, j - 1)
      if prev < lo or tokens[prev].text in [";", "{", "}"]:
        source.clear()
        stale.clear()
        inc j
        continue
    if tok.kind == tkIdent and not isKeyword(text):
      let before = prevSig(tokens, j - 1)
      if before >= lo and tokens[before].text == "sizeof":
        inc j
        continue
      if before >= lo and tokens[before].text == "&":
        let earlier = prevSig(tokens, before - 1)
        if earlier < lo or tokens[earlier].text != "&":
          inc j
          continue
      let thru = before >= lo and tokens[before].text in ["*", ".", ">"]
      if not thru and j + 1 < hi:
        let eq = assignEq(tokens, j + 1)
        if eq == j + 1 and tokens[j + 1].text == "=":
          if j + 3 < hi and tokens[j + 2].kind == tkIdent and
              not isKeyword(tokens[j + 2].text) and tokens[j + 3].text in [";", ","]:
            let rhs = tokens[j + 2].text
            if rhs in stale:
              stale[text] = stale[rhs]
              if text in source:
                source.del(text)
            elif rhs in source:
              source[text] = source[rhs]
              if text in stale:
                stale.del(text)
            else:
              if text in source:
                source.del(text)
              if text in stale:
                stale.del(text)
          else:
            if text in source:
              source.del(text)
            if text in stale:
              stale.del(text)
          inc j
          continue
      if text in stale:
        citeStaleUse(findings, path, tok.line, text, stale[text])
    inc j

proc opensRecord(tokens: seq[Tok], braceAt: int): bool =
  ## `{` of a struct or union body. An initializer brace is not one.
  var k = prevSig(tokens, braceAt - 1)
  if k < 0:
    return false
  if tokens[k].text in ["struct", "union"]:
    return true
  if tokens[k].kind == tkIdent and not isKeyword(tokens[k].text):
    k = prevSig(tokens, k - 1)
    return k >= 0 and tokens[k].text in ["struct", "union"]
  false

proc bitBad(specs: seq[string]): bool =
  ## Plain int, char, short, long, float, double, and enum are not appropriate.
  ## unsigned, signed, and bool are. A lone typedef name is not judged.
  if specs.len == 0:
    return false
  var hasU = false
  var hasS = false
  var hasI = false
  var hasB = false
  var other = false
  var ident = false
  for spec in specs:
    if spec == "unsigned":
      hasU = true
    elif spec == "signed":
      hasS = true
    elif spec == "int":
      hasI = true
    elif spec == "_Bool" or spec == "bool":
      hasB = true
    elif spec in ["char", "short", "long", "float", "double", "void", "struct", "enum", "union"]:
      other = true
    elif isKeyword(spec):
      other = true
    else:
      ident = true
  if other:
    return true
  if ident and not hasU and not hasS and not hasI and not hasB:
    return false
  if ident:
    return true
  if hasB:
    return hasU or hasS or hasI
  if hasU and hasS:
    return true
  if hasU or hasS:
    return false
  hasI

proc bitSignedOne(specs: seq[string]): bool =
  ## signed, signed int, or plain int. unsigned, bool, and a typedef are quiet.
  if specs.len == 0:
    return false
  var hasU = false
  var hasS = false
  var hasI = false
  var hasB = false
  var other = false
  for spec in specs:
    if spec == "unsigned":
      hasU = true
    elif spec == "signed":
      hasS = true
    elif spec == "int":
      hasI = true
    elif spec == "_Bool" or spec == "bool":
      hasB = true
    else:
      other = true
  if other or hasU or hasB:
    return false
  hasS or hasI

proc citeBitField(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 6.1. A bit-field whose type is written and is not unsigned,
  ## signed, or bool. A typedef, a macro, and a ternary colon stay quiet.
  var brace = 0
  var paren = 0
  var bracket = 0
  var interiors: seq[int] = @[]
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text == "{":
      if opensRecord(tokens, i):
        interiors.add(brace + 1)
      inc brace
    elif text == "}":
      if interiors.len > 0 and interiors[^1] == brace:
        interiors.setLen(interiors.len - 1)
      if brace > 0:
        dec brace
    elif text == "(":
      inc paren
    elif text == ")":
      if paren > 0:
        dec paren
    elif text == "[":
      inc bracket
    elif text == "]":
      if bracket > 0:
        dec bracket
    elif text == ":" and paren == 0 and bracket == 0 and
        interiors.len > 0 and interiors[^1] == brace:
      var start = i - 1
      var ternary = false
      while start >= 0 and tokens[start].text notin [";", "{"]:
        if tokens[start].text == "?":
          ternary = true
        dec start
      var width = i + 1
      var widthParen = 0
      var isField = false
      while width < tokens.len:
        let w = tokens[width].text
        if w == "(":
          inc widthParen
        elif w == ")" and widthParen > 0:
          dec widthParen
        elif widthParen == 0 and w == "{":
          break
        elif widthParen == 0 and w in [";", ","]:
          isField = true
          break
        inc width
      if not ternary and isField:
        var specs: seq[string] = @[]
        var k = start + 1
        while k < i:
          let spec = tokens[k].text
          if tokens[k].kind == tkIdent and not isKeyword(spec):
            let nxt = k + 1
            if nxt < tokens.len and tokens[nxt].text == ":":
              inc k
              continue
            specs.add(spec)
          elif spec in ["unsigned", "signed", "int", "_Bool", "bool", "char", "short",
              "long", "float", "double", "void", "struct", "enum", "union"]:
            specs.add(spec)
          inc k
        let prev = prevSig(tokens, i - 1)
        let named = prev >= 0 and tokens[prev].kind == tkIdent and not isKeyword(tokens[prev].text)
        if bitBad(specs):
          var label = "bit-field is not an appropriate type"
          if named:
            label = "bit-field '" & tokens[prev].text & "' is not an appropriate type"
          findings.add(path, tokens[i].line, "6.1", label, true)
        let one = i + 1 < tokens.len and tokens[i + 1].kind == tkNum and
            tokens[i + 1].text == "1" and i + 2 < tokens.len and
            tokens[i + 2].text in [";", ","]
        if named and one and bitSignedOne(specs):
          findings.add(path, tokens[i].line, "6.2",
            "bit-field '" & tokens[prev].text & "' is a signed single bit", true)
    inc i

proc numericInit(tokens: seq[Tok], i: int): bool =
  var k = sig(tokens, i, tokens.len)
  if k < tokens.len and tokens[k].text in ["+", "-"]:
    k = sig(tokens, k + 1, tokens.len)
  k < tokens.len and tokens[k].kind == tkNum

proc aggregateDecl(tokens: seq[Tok], eqAt: int): bool =
  ## The declarator before `=` is an array, or a struct or union object.
  ## A pointer and a parenthesized declarator are not this slice.
  var k = eqAt - 1
  var paren = 0
  var bracket = 0
  while k >= 0:
    let text = tokens[k].text
    if text == ")" or text == "]":
      if text == ")": inc paren else: inc bracket
    elif text == "(" and paren > 0:
      dec paren
    elif text == "[" and bracket > 0:
      dec bracket
    elif paren == 0 and bracket == 0 and text in [",", ";", "{", "}", "("]:
      break
    dec k
  var lo = k + 1
  paren = 0
  bracket = 0
  var sawBracket = false
  var sawParen = false
  var sawStar = false
  var sawRecord = false
  while lo < eqAt:
    let text = tokens[lo].text
    if text == "(":
      if paren == 0 and bracket == 0:
        sawParen = true
      inc paren
    elif text == ")" and paren > 0:
      dec paren
    elif text == "[":
      if paren == 0:
        sawBracket = true
      inc bracket
    elif text == "]" and bracket > 0:
      dec bracket
    elif text == "*" and paren == 0 and bracket == 0:
      sawStar = true
    elif text in ["struct", "union"]:
      sawRecord = true
    inc lo
  if sawBracket and not sawParen:
    return true
  sawRecord and not sawStar and not sawParen

proc citeAggregate(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 9.2. An array, struct, or union initialized with a number.
  ## A brace, a string, a scalar, and a pointer stay quiet.
  var i = 0
  while i < tokens.len:
    if tokens[i].text == "=" and assignEq(tokens, i) == i and
        initializerEquals(tokens, i) and numericInit(tokens, i + 1) and
        aggregateDecl(tokens, i):
      findings.add(path, tokens[i].line, "9.2",
        "aggregate initializer is not a brace list", true)
    inc i

proc implicitPrefix(tokens: seq[Tok], nameAt: int): bool =
  ## Storage, a star, and a qualifier. A type word or another name is a type.
  var k = prevSig(tokens, nameAt - 1)
  while k >= 0:
    let text = tokens[k].text
    if text in [";", "{", "}"]:
      return true
    if text notin ["static", "extern", "inline", "auto", "register", "*",
        "const", "volatile", "restrict", "_Noreturn"]:
      return false
    k = prevSig(tokens, k - 1)
  true

proc citeImplicitInt(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 8.1. A file-scope function with no type and no typedef name.
  ## An object and a declaration inside a function are not seen.
  ## A typedef already declared in this file is a type, so `HideTd (name(...))`
  ## is not this function.
  var brace = 0
  var knownTd = initHashSet[string]()
  var ppTd: seq[PpNames] = @[]
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      let word = directiveWord(tokens[i].text)
      if word in ["if", "ifdef", "ifndef", "else", "elif", "elifdef", "elifndef", "endif"]:
        branchNames(ppTd, knownTd, word)
      inc i
      continue
    let text = tokens[i].text
    if text == "typedef" and brace == 0:
      for tdAt in typedefDeclNames(tokens, i):
        knownTd.incl(tokens[tdAt].text)
    if text == "{":
      inc brace
    elif text == "}" and brace > 0:
      dec brace
    elif brace == 0 and text notin knownTd and tokens[i].kind == tkIdent and
        not isKeyword(text) and i + 1 < tokens.len and tokens[i + 1].text == "(":
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close >= 0 and implicitPrefix(tokens, i):
        let tail = sig(tokens, close + 1, tokens.len)
        if tail < tokens.len and tokens[tail].text in ["{", ";"]:
          findings.add(path, tokens[i].line, "8.1",
            "no explicit type on '" & text & "'", true)
    inc i

proc isFilePtrDecl(tokens: seq[Tok], nameAt: int): bool =
  ## `FILE *name`, one star. A function that returns FILE * is not an object.
  if nameAt + 1 < tokens.len and tokens[nameAt + 1].text == "(":
    return false
  var stars = 0
  var k = nameAt - 1
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    if tokens[k].text == "*":
      inc stars
    dec k
  if stars != 1 or k < 0 or tokens[k].text != "FILE":
    return false
  let prev = prevSig(tokens, k - 1)
  prev < 0 or tokens[prev].text notin [".", ">"]

proc citeFileDeref(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 22.5. `*fp`, `fp->`, or `fp[` for a simple `FILE *`.
  ## A typedef and a `FILE **` are not seen.
  var brace = 0
  var paren = 0
  var bracket = 0
  var interiors: seq[int] = @[]
  var pending: seq[string] = @[]
  var live = initTable[string, int]()
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text == "{":
      let record = opensRecord(tokens, i)
      inc brace
      if record:
        interiors.add(brace)
        pending.setLen(0)
      else:
        for name in pending:
          live[name] = brace
        pending.setLen(0)
    elif text == "}":
      if interiors.len > 0 and interiors[^1] == brace:
        interiors.setLen(interiors.len - 1)
      if brace > 0:
        dec brace
      var drop: seq[string] = @[]
      for name, depth in live:
        if depth > brace:
          drop.add(name)
      for name in drop:
        live.del(name)
    elif text == "(":
      inc paren
    elif text == ")":
      if paren > 0:
        dec paren
    elif text == "[":
      inc bracket
    elif text == "]":
      if bracket > 0:
        dec bracket
    elif text == ";":
      pending.setLen(0)
    elif tokens[i].kind == tkIdent and not isKeyword(text) and isFilePtrDecl(tokens, i):
      let inside = interiors.len > 0 and brace >= interiors[^1]
      let nxt = if i + 1 < tokens.len: tokens[i + 1].text else: ""
      if not inside and paren > 0 and nxt in [",", ")"]:
        pending.add(text)
      elif not inside and paren == 0:
        live[text] = brace
    elif text == "*" and starIsDeref(tokens, i, 0):
      let nxt = sig(tokens, i + 1, tokens.len)
      if nxt < tokens.len and tokens[nxt].text in live:
        let after = nxt + 1
        let arrow = after + 1 < tokens.len and tokens[after].text == "-" and
          tokens[after + 1].text == ">"
        if not arrow:
          findings.add(path, tokens[nxt].line, "22.5",
            "dereference of FILE pointer '" & tokens[nxt].text & "'", true)
    elif tokens[i].kind == tkIdent and text in live:
      if i + 1 < tokens.len and tokens[i + 1].text == "[":
        findings.add(path, tokens[i].line, "22.5",
          "dereference of FILE pointer '" & text & "'", true)
      elif i + 2 < tokens.len and tokens[i + 1].text == "-" and tokens[i + 2].text == ">":
        findings.add(path, tokens[i].line, "22.5",
          "dereference of FILE pointer '" & text & "'", true)
    inc i

proc sharedQual(tokens: seq[Tok], commaAt: int): tuple[cnst: bool, vol: bool] =
  ## Pointee qualifiers of the declaration before this comma.
  ## `const char *a, *b` shares const. A qualifier after a star does not.
  result = (cnst: false, vol: false)
  var depth = 0
  var k = commaAt - 1
  var start = -1
  while k >= 0:
    if tokens[k].kind == tkPp:
      dec k
      continue
    let text = tokens[k].text
    if text in [")", "]", "}"]:
      inc depth
    elif text in ["(", "[", "{"] and depth > 0:
      dec depth
    elif depth == 0 and text in [";", "{", "}", "("]:
      start = k
      break
    dec k
  var stars = 0
  depth = 0
  var i = if start >= 0: start + 1 else: 0
  while i < commaAt:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text in ["(", "[", "{"]:
      inc depth
    elif text in [")", "]", "}"] and depth > 0:
      dec depth
    elif depth == 0:
      if text == "*":
        inc stars
      elif text == "const" and stars == 0:
        result.cnst = true
      elif text == "volatile" and stars == 0:
        result.vol = true
      elif text == ",":
        stars = 0
    inc i

proc memberPtr(tokens: seq[Tok], nameAt, lo: int): tuple[ok: bool, stars: int, cnst: bool, vol: bool] =
  ## A field `const T *name` with any number of stars. A qualifier after
  ## the star is on the pointer, not the pointee. Parentheses around the
  ## star or the name are the same field. A pointer to an array is that
  ## field. A declarator after a comma
  ## shares that pointee qualifier. A function stays quiet.
  if nameAt + 1 < tokens.len and tokens[nameAt + 1].text == "(":
    return
  var stars = 0
  var cnst = false
  var vol = false
  var messy = false
  var k = lo
  while k < nameAt:
    let text = tokens[k].text
    if text == "*":
      inc stars
    elif text == "const":
      if stars == 0: cnst = true
    elif text == "volatile":
      if stars == 0: vol = true
    elif text == "[":
      messy = true
    elif text == "(" and not wrapsDeclarator(tokens, k, nameAt, true):
      messy = true
    inc k
  if lo > 0 and tokens[lo - 1].text == ",":
    let shared = sharedQual(tokens, lo - 1)
    if shared.cnst: cnst = true
    if shared.vol: vol = true
  if messy or stars == 0 or not cnst and not vol:
    return
  (ok: true, stars: stars, cnst: cnst, vol: vol)

proc structMember(tokens: seq[Tok], nameAt, lo: int,
                  aliases: Table[string, string]): string =
  ## `struct Tag name` when Tag is a struct already recorded. A star stays "".
  result = ""
  var tag = ""
  var saw = false
  var stars = 0
  var k = lo
  while k < nameAt:
    if tokens[k].kind == tkPp:
      inc k
      continue
    let text = tokens[k].text
    if text == "*":
      inc stars
    elif text in ["struct", "union"]:
      saw = true
    elif text in ["const", "volatile"]:
      discard
    elif tokens[k].kind == tkIdent and not isKeyword(text):
      tag = text
    elif text in ["(", "["]:
      return
    inc k
  if stars != 0 or not saw or tag.len == 0 or tag notin aliases:
    return
  result = aliases[tag]

proc structArrow(tokens: seq[Tok], nameAt, lo: int,
                 aliases: Table[string, string]): tuple[stars: int, inner: string] =
  ## `struct Tag *name` with any number of stars, when Tag is already recorded.
  result = (stars: 0, inner: "")
  var tag = ""
  var saw = false
  var stars = 0
  var k = lo
  while k < nameAt:
    if tokens[k].kind == tkPp:
      inc k
      continue
    let text = tokens[k].text
    if text == "*":
      inc stars
    elif text in ["struct", "union"]:
      saw = true
    elif text in ["const", "volatile"]:
      discard
    elif tokens[k].kind == tkIdent and not isKeyword(text):
      tag = text
    elif text in ["(", "["]:
      return
    inc k
  if stars < 1 or not saw or tag.len == 0 or tag notin aliases:
    return
  result = (stars: stars, inner: aliases[tag])

proc volPtrHere(volTd: seq[CharTd], name: string, brace: int): bool

proc sharedTypeName(tokens: seq[Tok], commaAt: int,
                    ptrTd, volTd: seq[CharTd], brace: int): string

proc memberTdKind(tokens: seq[Tok], nameAt, lo: int,
                  ptrTd, volTd: seq[CharTd], brace: int):
    tuple[ok: bool, cnst: bool, vol: bool, stars: int] =
  ## A field whose type is a typedef for `const char *` or `volatile char *`
  ## already declared. The typedef is one star. Written stars add. A later
  ## field in `BoxTd a, b` or `BoxTd a, *b` shares that typedef. Parentheses
  ## around the name are the same field. A plain typedef stays empty.
  ## A function and a pointer to an array stay empty.
  result = (ok: false, cnst: false, vol: false, stars: 0)
  var stars = 0
  var typeName = ""
  var k = lo
  while k < nameAt:
    if tokens[k].kind == tkPp:
      inc k
      continue
    let text = tokens[k].text
    if text == "*":
      inc stars
    elif text == "[":
      return
    elif text == "(" and not wrapsDeclarator(tokens, k, nameAt):
      return
    elif tokens[k].kind == tkIdent and not isKeyword(text):
      typeName = text
    inc k
  if typeName.len == 0 and lo > 0 and tokens[lo - 1].text == ",":
    typeName = sharedTypeName(tokens, lo - 1, ptrTd, volTd, brace)
  if typeName.len == 0:
    return
  let kind = charTdKind(ptrTd, typeName, brace)
  let volP = volPtrHere(volTd, typeName, brace)
  if kind == 0 or volP:
    result = (ok: true, cnst: kind == 0, vol: volP, stars: stars + 1)

proc recordStruct(fields: var Table[string, Table[string, tuple[stars: int, cnst: bool, vol: bool]]],
    aliases: var Table[string, string],
    nests: var Table[string, Table[string, string]],
    arrows: var Table[string, Table[string, tuple[stars: int, inner: string]]],
    tokens: seq[Tok], structAt: int,
    ptrTd, volTd: seq[CharTd], brace: int) =
  var k = sig(tokens, structAt + 1, tokens.len)
  var tag = ""
  if k < tokens.len and tokens[k].kind == tkIdent and not isKeyword(tokens[k].text):
    tag = tokens[k].text
    k = sig(tokens, k + 1, tokens.len)
  if k >= tokens.len or tokens[k].text != "{":
    return
  let close = matchDelim(tokens, k, "{", "}")
  if close < 0:
    return
  var alias = ""
  let after = sig(tokens, close + 1, tokens.len)
  if after < tokens.len and tokens[after].kind == tkIdent and not isKeyword(tokens[after].text):
    alias = tokens[after].text
  var key = tag
  if key.len == 0:
    key = alias
  if key.len == 0:
    return
  if tag.len > 0:
    aliases[tag] = key
  if alias.len > 0:
    aliases[alias] = key
  if key notin fields:
    fields[key] = initTable[string, tuple[stars: int, cnst: bool, vol: bool]]()
  var j = k + 1
  var depth = 0
  var memberLo = k + 1
  while j < close:
    let text = tokens[j].text
    var nameAt = -1
    if depth == 0 and text == "(":
      let wrappedClose = matchDelim(tokens, j, "(", ")")
      let wrapped = if wrappedClose > j: plainName(tokens, wrappedClose, true) else: -1
      if wrapped > j and wrapsDeclarator(tokens, j, wrapped, true):
        nameAt = wrapped
        j = wrappedClose
    if nameAt < 0 and text in ["(", "[", "{"]:
      inc depth
    elif nameAt < 0 and text in [")", "]", "}"] and depth > 0:
      dec depth
    elif nameAt < 0 and depth == 0 and (text == ";" or text == ","):
      memberLo = j + 1
    elif nameAt >= 0 or (depth == 0 and tokens[j].kind == tkIdent and not isKeyword(text)):
      if nameAt < 0:
        nameAt = j
      let name = tokens[nameAt].text
      let fact = memberPtr(tokens, nameAt, memberLo)
      if fact.ok and fact.stars >= 1:
        fields[key][name] = (stars: fact.stars, cnst: fact.cnst, vol: fact.vol)
      else:
        let inner = structMember(tokens, nameAt, memberLo, aliases)
        if inner.len > 0 and inner != key:
          if key notin nests:
            nests[key] = initTable[string, string]()
          nests[key][name] = inner
        else:
          let tdFact = memberTdKind(tokens, nameAt, memberLo, ptrTd, volTd, brace)
          if tdFact.ok:
            fields[key][name] = (stars: tdFact.stars, cnst: tdFact.cnst, vol: tdFact.vol)
          else:
            let pointed = structArrow(tokens, nameAt, memberLo, aliases)
            if pointed.inner.len > 0 and pointed.inner != key:
              if key notin arrows:
                arrows[key] = initTable[string, tuple[stars: int, inner: string]]()
              arrows[key][name] = pointed
    inc j

proc volPtrHere(volTd: seq[CharTd], name: string, brace: int): bool =
  ## True when `name` is a typedef for `volatile char *` still in scope.
  for i in countdown(volTd.len - 1, 0):
    if volTd[i].name == name and volTd[i].depth <= brace:
      return true
  false

proc noteVolatilePtr(volTd: var seq[CharTd], tokens: seq[Tok], at, brace: int) =
  ## `typedef volatile char *Name`, with or without const. A typedef of
  ## that name is the same pointer. Two stars, and a star on that typedef,
  ## are not recorded.
  var depth = 0
  var i = at + 1
  var sawChar = false
  var volOnChar = false
  var sawVol = false
  var stars = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text in ["(", "[", "{"]:
      inc depth
    elif text in [")", "]", "}"] and depth > 0:
      dec depth
    elif depth == 0 and (text == ";" or text == "{"):
      break
    elif depth == 0 and text == ",":
      stars = 0
    elif depth == 0 and text == "*":
      inc stars
    elif depth == 0 and text == "char" and stars == 0:
      sawChar = true
    elif depth == 0 and text == "volatile" and stars == 0:
      volOnChar = true
    elif depth == 0 and tokens[i].kind == tkIdent and not isKeyword(text):
      let nxt = sig(tokens, i + 1, tokens.len)
      let nxtText = if nxt < tokens.len: tokens[nxt].text else: ""
      if nxtText notin ["(", "["] and sawChar and stars == 1 and volOnChar:
        volTd.add((text, brace, true))
      elif stars == 0 and not sawChar and not sawVol and
          volPtrHere(volTd, text, brace) and
          nxtText notin [";", ",", "(", "["]:
        sawVol = true
      elif nxtText notin ["(", "["] and sawVol and stars == 0:
        volTd.add((text, brace, true))
    elif depth == 0 and text notin ["const", "signed", "unsigned", "inline",
        "static", "volatile"]:
      sawChar = false
      volOnChar = false
      sawVol = false
    inc i

proc openGroups(tokens: seq[Tok], nameAt: int): int =
  ## Parentheses that wrap this declarator name, as in `(* const name)`.
  ## A parameter list and a function are not counted. A pointer to an array is.
  var k = nameAt - 1
  while k >= 0:
    let text = tokens[k].text
    if text in ["*", "const", "volatile", "restrict"]:
      dec k
      continue
    if text == "(" and wrapsDeclarator(tokens, k, nameAt, true):
      inc result
      dec k
      continue
    break

proc sharedTypeName(tokens: seq[Tok], commaAt: int,
                    ptrTd, volTd: seq[CharTd], brace: int): string =
  ## The pointer typedef in the specifier before this comma.
  ## `BoxTd a, b` shares BoxTd. A star on the later name is that typedef
  ## plus the star.
  result = ""
  var depth = 0
  var k = commaAt - 1
  var start = -1
  while k >= 0:
    if tokens[k].kind == tkPp:
      dec k
      continue
    let text = tokens[k].text
    if text in [")", "]", "}"]:
      inc depth
    elif text in ["(", "[", "{"] and depth > 0:
      dec depth
    elif depth == 0 and text in [";", "{", "}", "("]:
      start = k
      break
    dec k
  var stars = 0
  depth = 0
  var i = if start >= 0: start + 1 else: 0
  while i < commaAt:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text in ["(", "[", "{"]:
      inc depth
    elif text in [")", "]", "}"] and depth > 0:
      dec depth
    elif depth == 0:
      if text == "*":
        inc stars
      elif text == ",":
        stars = 0
      elif stars == 0 and result.len == 0 and
          tokens[i].kind == tkIdent and not isKeyword(text) and
          (charTdKind(ptrTd, text, brace) >= 0 or
            volPtrHere(volTd, text, brace)):
        result = text
    inc i

proc declFact(tokens: seq[Tok], nameAt: int, aliases: Table[string, string],
              ptrTd, volTd: seq[CharTd], brace: int):
    tuple[ok: bool, cnst: bool, vol: bool, stru: string, stars: int] =
  ## One star, or a typedef for `const char *` or `volatile char *` already
  ## declared in this file. Extra stars count. A qualifier after the star
  ## is on the pointer, not the pointee. Parentheses around the star or
  ## the name are the same declarator. A pointer to an array is that
  ## pointer. A declarator after a comma shares
  ## that pointee qualifier. A subscript that leaves one
  ## star is that pointer. A plain `char *` typedef stays quiet. A cast of
  ## the whole multi-star name, with no subscript, stays quiet. A function
  ## stays quiet. A typedef shared across a comma is that pointer. A star
  ## on that typedef is that pointer once a subscript leaves one star.
  ## The name with no subscript stays quiet. That typedef on a member is
  ## that field. Parentheses around that member are that field. A function
  ## and a pointer to an array stay quiet.
  if nameAt + 1 < tokens.len and tokens[nameAt + 1].text == "(":
    return
  var lo = nameAt
  var k = nameAt - 1
  var paren = 0
  var bracket = 0
  while k >= 0:
    let text = tokens[k].text
    if paren == 0 and bracket == 0 and text in [";", "{", "}", ",", "(", ")", "[", "]", "="]:
      if text == "(" and wrapsDeclarator(tokens, k, nameAt, true):
        dec k
        continue
      lo = k + 1
      break
    if text == ")":
      inc paren
    elif text == "]":
      inc bracket
    elif text == "(" and paren > 0:
      dec paren
    elif text == "[" and bracket > 0:
      dec bracket
    dec k
  if k < 0:
    lo = 0
  var stars = 0
  var cnst = false
  var vol = false
  var messy = false
  var typeName = ""
  var k2 = lo
  while k2 < nameAt:
    let text = tokens[k2].text
    if text == "*":
      inc stars
    elif text == "const":
      if stars == 0: cnst = true
    elif text == "volatile":
      if stars == 0: vol = true
    elif text == "[":
      messy = true
    elif text == "(" and not wrapsDeclarator(tokens, k2, nameAt, true):
      messy = true
    elif tokens[k2].kind == tkIdent and not isKeyword(text):
      typeName = text
    inc k2
  if messy:
    return
  if lo > 0 and tokens[lo - 1].text == ",":
    let shared = sharedQual(tokens, lo - 1)
    if shared.cnst: cnst = true
    if shared.vol: vol = true
    if typeName.len == 0:
      typeName = sharedTypeName(tokens, lo - 1, ptrTd, volTd, brace)
  var stru = ""
  if typeName.len > 0 and typeName in aliases:
    stru = aliases[typeName]
  if stars == 0:
    if stru.len > 0:
      return
    let kind = charTdKind(ptrTd, typeName, brace)
    let volP = volPtrHere(volTd, typeName, brace)
    if kind == 0 or volP:
      return (ok: true, cnst: kind == 0, vol: volP, stru: "", stars: 1)
    return
  if stru.len == 0 and typeName.len > 0:
    let kind = charTdKind(ptrTd, typeName, brace)
    let volP = volPtrHere(volTd, typeName, brace)
    if (kind == 0 or volP) and stars >= 1:
      return (ok: true, cnst: kind == 0, vol: volP, stru: "", stars: stars + 1)
  if stars != 1:
    if stru.len == 0 and stars > 1 and (cnst or vol):
      return (ok: true, cnst: cnst, vol: vol, stru: "", stars: stars)
    return
  if not cnst and not vol and stru.len == 0:
    return
  (ok: true, cnst: cnst, vol: vol, stru: stru, stars: 1)

proc returnsQualPtr(tokens: seq[Tok], nameAt: int,
                    ptrTd, volTd: seq[CharTd], brace: int):
    tuple[cnst: bool, vol: bool] =
  ## `const char *name(` or `volatile char *name(`, or a typedef for that
  ## pointer. A qualifier after the star does not hide the pointee.
  ## `char * const` stays quiet.
  result = (cnst: false, vol: false)
  if nameAt + 1 >= tokens.len or tokens[nameAt + 1].text != "(":
    return
  var lo = nameAt
  var k = nameAt - 1
  var paren = 0
  var bracket = 0
  while k >= 0:
    let text = tokens[k].text
    if paren == 0 and bracket == 0 and text in [";", "{", "}", ",", "(", ")", "[", "]", "="]:
      lo = k + 1
      break
    if text == ")":
      inc paren
    elif text == "]":
      inc bracket
    elif text == "(" and paren > 0:
      dec paren
    elif text == "[" and bracket > 0:
      dec bracket
    dec k
  if k < 0:
    lo = 0
  var stars = 0
  var cnst = false
  var vol = false
  var messy = false
  var typeName = ""
  var k2 = lo
  while k2 < nameAt:
    let text = tokens[k2].text
    if text == "*":
      inc stars
    elif text == "const":
      if stars == 0: cnst = true
    elif text == "volatile":
      if stars == 0: vol = true
    elif text == "(" or text == "[":
      messy = true
    elif tokens[k2].kind == tkIdent and not isKeyword(text):
      typeName = text
    inc k2
  if messy or stars > 1:
    return
  if stars == 1:
    return (cnst: cnst, vol: vol)
  if stars == 0 and typeName.len > 0:
    let kind = charTdKind(ptrTd, typeName, brace)
    let volP = volPtrHere(volTd, typeName, brace)
    if kind == 0 or volP:
      return (cnst: kind == 0, vol: volP)

proc fnPtrReturn(tokens: seq[Tok], nameAt: int,
                 ptrTd, volTd: seq[CharTd], brace: int):
    tuple[ok: bool, cnst: bool, vol: bool, stars: int] =
  ## `const char *(*name)(`, `const char *(**name)(`, or `const char *(***name)(`,
  ## or a typedef for that pointer. One, two, or three stars inside the
  ## parentheses. A qualifier on a star belongs to that pointer. Four stars
  ## stay quiet. The call needs at least one fewer star than the declarator,
  ## and no more stars than the declarator. A bare call of two or three stars
  ## stays quiet, and so does one star on three. A qualifier after the return
  ## star does not hide the pointee.
  result = (ok: false, cnst: false, vol: false, stars: 0)
  if nameAt + 2 >= tokens.len or tokens[nameAt + 1].text != ")" or
      tokens[nameAt + 2].text != "(":
    return
  var k = nameAt - 1
  var declStars = 0
  while k >= 0 and tokens[k].text in ["*", "const", "volatile"]:
    if tokens[k].text == "*":
      inc declStars
    dec k
  if k < 0 or tokens[k].text != "(" or declStars notin [1, 2, 3]:
    return
  let group = k
  var lo = group
  var j = group - 1
  var paren = 0
  var bracket = 0
  while j >= 0:
    let text = tokens[j].text
    if paren == 0 and bracket == 0 and
        text in [";", "{", "}", ",", "(", ")", "[", "]", "="]:
      lo = j + 1
      break
    if text == ")":
      inc paren
    elif text == "]":
      inc bracket
    elif text == "(" and paren > 0:
      dec paren
    elif text == "[" and bracket > 0:
      dec bracket
    dec j
  if j < 0:
    lo = 0
  var stars = 0
  var cnst = false
  var vol = false
  var messy = false
  var typeName = ""
  var k2 = lo
  while k2 < group:
    let text = tokens[k2].text
    if text == "*":
      inc stars
    elif text == "const":
      if stars == 0: cnst = true
    elif text == "volatile":
      if stars == 0: vol = true
    elif text == "(" or text == "[":
      messy = true
    elif tokens[k2].kind == tkIdent and not isKeyword(text):
      typeName = text
    inc k2
  if messy or stars > 1:
    return
  if stars == 1:
    if cnst or vol:
      return (ok: true, cnst: cnst, vol: vol, stars: declStars)
    return
  if stars == 0 and typeName.len > 0:
    let kind = charTdKind(ptrTd, typeName, brace)
    let volP = volPtrHere(volTd, typeName, brace)
    if kind == 0 or volP:
      return (ok: true, cnst: kind == 0, vol: volP, stars: declStars)

proc castPointee(tokens: seq[Tok], openAt: int): tuple[ok: bool, cnst: bool, vol: bool, closeAt: int] =
  ## `(const T *)`. `sizeof` and a function pointer are not casts of an object.
  let prev = prevSig(tokens, openAt - 1)
  if prev >= 0 and tokens[prev].text in ["sizeof", "_Alignof", "alignof", "alignas", "_Alignas"]:
    return
  var k = openAt + 1
  var cnst = false
  var vol = false
  var stars = 0
  var sawType = false
  while k < tokens.len and tokens[k].text != ")":
    let text = tokens[k].text
    if text == "*":
      inc stars
    elif text == "const":
      if stars == 0: cnst = true
    elif text == "volatile":
      if stars == 0: vol = true
    elif text == "(" or text == "[" or text == ",":
      return
    elif text in declWords or text in ["struct", "union", "enum"] or
        (tokens[k].kind == tkIdent and not isKeyword(text)):
      if stars > 0:
        return
      sawType = true
    elif tokens[k].kind == tkPp:
      discard
    else:
      return
    inc k
  if k >= tokens.len or tokens[k].text != ")" or stars != 1 or not sawType:
    return
  (ok: true, cnst: cnst, vol: vol, closeAt: k)

proc citeConstCast(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 11.8. A cast that drops const or volatile from a pointer
  ## the parse can name. One field, then each index, until one star remains.
  ## Two stars need one index, three need two, and four need three.
  ## `a->member.field` is that field when member is a struct object whose
  ## type was declared earlier in the file. `a->member->field` is one star,
  ## `a->member[i]->field` is two, `a->member[i][j]->field` is three, and
  ## `a->member[i][j][k]->field` is four, and one more index is five.
  ## The star count is not capped. `a->mid->member->field` is one more arrow,
  ## and `a->outer->mid->member->field` is the arrow after that. The arrow
  ## count is not capped. `a->member[i].field` is that field when the index
  ## leaves the object, and `a->member[i][j].field` is two stars. A dot while
  ## a pointer remains stays quiet. `sizeof(char *)` stays quiet.
  ## A typedef for `const char *` already declared in this file is that
  ## pointer. A plain `char *` typedef, a use before the typedef, a typedef
  ## after its block, and a bare cast of an extra star on that typedef stay quiet. A typedef for
  ## `volatile char *` already declared in this file is that pointer,
  ## including when const is also written. A cast that keeps the qualifiers,
  ## a use before that typedef, a typedef after its block, and a bare cast of
  ## an extra star on it stay quiet. A member whose type is that volatile typedef is that field.
  ## A cast that keeps volatile, a star on that member, and a struct that
  ## appears before the typedef stay quiet. A member whose type is the const
  ## typedef is that field. A plain
  ## typedef member, a star on that member, and a struct that appears
  ## before the typedef stay quiet. A call of a function this file
  ## declares as returning that pointer is the same cast. A plain return,
  ## a cast that keeps const, and a use before the declaration stay quiet.
  ## A function this file declares as returning `volatile char *`, or a
  ## typedef for that pointer, is that cast, including `const volatile`.
  ## A cast that keeps volatile, and a use before that declaration, stay
  ## quiet. A call through `const char *(*)()` or `volatile char *(*)()`
  ## already declared in this file is that cast, including a typedef,
  ## `const volatile`, and a qualifier after the return star. A plain
  ## function pointer, `char * const`, a cast that keeps the qualifiers,
  ## a use before the typedef, and four stars on the declarator stay quiet.
  ## A parenthesis around that call, or one or two stars inside it, is still
  ## the call, including `const char *(**name)()` and `(**name)()` when the
  ## declarator is `const char *(***name)()`. A bare call, and one star on
  ## that declarator, stay quiet. Three stars before the name stay quiet. A typedef of a typedef
  ## for `volatile char *` or `const char *` already declared in this file
  ## is that pointer. A use before it and a name after the block stay
  ## quiet. A star on that typedef, or two or more written stars, is that
  ## pointer once a subscript leaves one star. The name with no subscript
  ## stays quiet. A star on a member whose type is a pointer typedef is
  ## that field once a subscript leaves one star. The member with no
  ## subscript stays quiet. A qualifier after the star on an object does
  ## not hide the pointee. `char * const` stays quiet. A qualifier after
  ## the star on a member does not hide the pointee. `char * const` as a
  ## member stays quiet. Parentheses around the star or the name are the
  ## same declarator, on an object or a member. `char (* const name)` stays
  ## quiet. A pointer to an array is that pointer. `char (*name)[4]` stays
  ## quiet. A declarator after a comma
  ## shares the pointee qualifier. A typedef shared across a comma is that
  ## pointer. A star on that typedef is that pointer once a subscript
  ## leaves one star. The name with no subscript stays quiet. That typedef
  ## on a member is that field. Parentheses around that member are that
  ## field. A function and a pointer to an array stay quiet.
  var fields = initTable[string, Table[string, tuple[stars: int, cnst: bool, vol: bool]]]()
  var nests = initTable[string, Table[string, string]]()
  var arrows = initTable[string, Table[string, tuple[stars: int, inner: string]]]()
  var aliases = initTable[string, string]()
  var charTd: seq[CharTd] = @[]
  var ptrTd: seq[CharTd] = @[]
  var volTd: seq[CharTd] = @[]
  var fnConst = initHashSet[string]()
  var fnVol = initHashSet[string]()
  var pendingFp = initTable[string, tuple[cnst: bool, vol: bool, stars: int]]()
  var liveFp = initTable[string, tuple[depth: int, cnst: bool, vol: bool, stars: int]]()
  var scanChar: seq[CharTd] = @[]
  var scanPtr: seq[CharTd] = @[]
  var scanVol: seq[CharTd] = @[]
  var scanBrace = 0
  var s = 0
  while s < tokens.len:
    if tokens[s].kind == tkPp:
      inc s
      continue
    let scan = tokens[s].text
    if scan == "{":
      inc scanBrace
    elif scan == "}":
      if scanBrace > 0:
        dec scanBrace
      var nTd = scanChar.len
      while nTd > 0 and scanChar[nTd - 1].depth > scanBrace:
        dec nTd
      scanChar.setLen(nTd)
      nTd = scanPtr.len
      while nTd > 0 and scanPtr[nTd - 1].depth > scanBrace:
        dec nTd
      scanPtr.setLen(nTd)
      nTd = scanVol.len
      while nTd > 0 and scanVol[nTd - 1].depth > scanBrace:
        dec nTd
      scanVol.setLen(nTd)
    elif scan == "typedef":
      noteCharTypedef(scanChar, scanPtr, tokens, s, scanBrace)
      noteVolatilePtr(scanVol, tokens, s, scanBrace)
    elif scan in ["struct", "union"]:
      recordStruct(fields, aliases, nests, arrows, tokens, s, scanPtr, scanVol, scanBrace)
    inc s
  var brace = 0
  var paren = 0
  var interiors: seq[int] = @[]
  var pending = initTable[string, tuple[cnst: bool, vol: bool, stru: string, stars: int]]()
  var live = initTable[string, tuple[depth: int, cnst: bool, vol: bool, stru: string, stars: int]]()
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text == "{":
      let record = opensRecord(tokens, i)
      inc brace
      if record:
        interiors.add(brace)
        pending.clear()
        pendingFp.clear()
      else:
        for name, fact in pending:
          live[name] = (depth: brace, cnst: fact.cnst, vol: fact.vol, stru: fact.stru,
            stars: fact.stars)
        pending.clear()
        for name, fact in pendingFp:
          liveFp[name] = (depth: brace, cnst: fact.cnst, vol: fact.vol,
            stars: fact.stars)
        pendingFp.clear()
    elif text == "}":
      if interiors.len > 0 and interiors[^1] == brace:
        interiors.setLen(interiors.len - 1)
      if brace > 0:
        dec brace
      var drop: seq[string] = @[]
      for name, fact in live:
        if fact.depth > brace:
          drop.add(name)
      for name in drop:
        live.del(name)
      drop.setLen(0)
      for name, fact in liveFp:
        if fact.depth > brace:
          drop.add(name)
      for name in drop:
        liveFp.del(name)
      var nTd = charTd.len
      while nTd > 0 and charTd[nTd - 1].depth > brace:
        dec nTd
      charTd.setLen(nTd)
      nTd = ptrTd.len
      while nTd > 0 and ptrTd[nTd - 1].depth > brace:
        dec nTd
      ptrTd.setLen(nTd)
      nTd = volTd.len
      while nTd > 0 and volTd[nTd - 1].depth > brace:
        dec nTd
      volTd.setLen(nTd)
    elif text == "(":
      inc paren
      let form = castPointee(tokens, i)
      if form.ok:
        var op = form.closeAt + 1
        var wrapped = false
        var lead = 0
        if op < tokens.len and tokens[op].text == "(":
          let inner = matchDelim(tokens, op, "(", ")")
          if inner > op:
            wrapped = true
            inc op
            if tokens[op].text == "*":
              var stars = 0
              var s = op
              while s < tokens.len and tokens[s].text == "*":
                inc stars
                inc s
              while s < tokens.len and tokens[s].text in ["const", "volatile"]:
                inc s
              if stars in [1, 2] and s < tokens.len and tokens[s].kind == tkIdent and
                  not isKeyword(tokens[s].text):
                lead = stars
                op = s
        var lostC = false
        var lostV = false
        var label = ""
        if op < tokens.len and tokens[op].kind == tkIdent and not isKeyword(tokens[op].text):
          let base = tokens[op].text
          var n = op + 1
          var field = ""
          if n + 1 < tokens.len and tokens[n].text == "-" and tokens[n + 1].text == ">":
            n += 2
            if n < tokens.len and tokens[n].kind == tkIdent:
              field = tokens[n].text
              inc n
          elif n < tokens.len and tokens[n].text == ".":
            inc n
            if n < tokens.len and tokens[n].kind == tkIdent:
              field = tokens[n].text
              inc n
          if field.len > 0 and base in live and live[base].stru.len > 0:
            let stru = live[base].stru
            var factStars = 0
            var factC = false
            var factV = false
            var have = false
            var labelName = ""
            if stru in fields and field in fields[stru]:
              let fact = fields[stru][field]
              factStars = fact.stars
              factC = fact.cnst
              factV = fact.vol
              have = true
              labelName = field
            elif stru in nests and field in nests[stru] and
                n < tokens.len and tokens[n].text == ".":
              let inner = nests[stru][field]
              inc n
              if n < tokens.len and tokens[n].kind == tkIdent and
                  not isKeyword(tokens[n].text):
                let innerName = tokens[n].text
                inc n
                if inner in fields and innerName in fields[inner]:
                  let fact = fields[inner][innerName]
                  factStars = fact.stars
                  factC = fact.cnst
                  factV = fact.vol
                  have = true
                  labelName = innerName
            elif stru in arrows and field in arrows[stru]:
              var cur = stru
              var fname = field
              var at = n
              var steps = 0
              while cur in arrows and fname in arrows[cur]:
                let link = arrows[cur][fname]
                var left = link.stars
                var m = at
                while m < tokens.len and tokens[m].text == "[":
                  let close = matchDelim(tokens, m, "[", "]")
                  if close <= m:
                    break
                  dec left
                  m = close + 1
                if left == 1 and m + 1 < tokens.len and tokens[m].text == "-" and
                    tokens[m + 1].text == ">":
                  m += 2
                  if m < tokens.len and tokens[m].kind == tkIdent and
                      not isKeyword(tokens[m].text):
                    fname = tokens[m].text
                    cur = link.inner
                    at = m + 1
                    inc steps
                    continue
                elif left == 0 and m < tokens.len and tokens[m].text == ".":
                  inc m
                  if m < tokens.len and tokens[m].kind == tkIdent and
                      not isKeyword(tokens[m].text):
                    fname = tokens[m].text
                    cur = link.inner
                    at = m + 1
                    inc steps
                    continue
                break
              if steps > 0 and cur in fields and fname in fields[cur]:
                let fact = fields[cur][fname]
                factStars = fact.stars
                factC = fact.cnst
                factV = fact.vol
                have = true
                labelName = fname
                n = at
            if have:
              var level = factStars
              while n < tokens.len and tokens[n].text == "[":
                let close = matchDelim(tokens, n, "[", "]")
                if close <= n:
                  break
                dec level
                n = close + 1
              if level == 1 and not (n < tokens.len and tokens[n].text in [".", "-"]):
                lostC = factC and not form.cnst
                lostV = factV and not form.vol
                label = labelName
          elif field.len == 0 and base in live and live[base].stru.len == 0:
            var level = live[base].stars
            var m = n
            while m < tokens.len and tokens[m].text == "[":
              let close = matchDelim(tokens, m, "[", "]")
              if close <= m:
                break
              dec level
              m = close + 1
            if level == 1 and not (m < tokens.len and tokens[m].text in [".", "-"]):
              lostC = live[base].cnst and not form.cnst
              lostV = live[base].vol and not form.vol
              label = base
          elif field.len == 0 and base in live and live[base].stru.len > 0 and
              not (n < tokens.len and tokens[n].text in ["[", ".", "-"]):
            lostC = live[base].cnst and not form.cnst
            lostV = live[base].vol and not form.vol
            label = base
          elif field.len == 0 and
              (n < tokens.len and tokens[n].text == "(" or
                (wrapped and n + 1 < tokens.len and tokens[n].text == ")" and
                  tokens[n + 1].text == "(")) and
              (base in fnConst or base in fnVol or base in liveFp):
            var seen = true
            if base in liveFp:
              let need = liveFp[base].stars
              if need <= 1:
                seen = lead <= 2
              else:
                seen = lead >= need - 1 and lead <= need
            if seen:
              if base in liveFp:
                lostC = liveFp[base].cnst and not form.cnst
                lostV = liveFp[base].vol and not form.vol
              else:
                lostC = base in fnConst and not form.cnst
                lostV = base in fnVol and not form.vol
              label = base
        if label.len > 0 and (lostC or lostV):
          var which = "volatile"
          if lostC and lostV:
            which = "const and volatile"
          elif lostC:
            which = "const"
          findings.add(path, tokens[op].line, "11.8",
            "cast removes " & which & " from '" & label & "'", true)
    elif text == ")":
      if paren > 0:
        dec paren
    elif text == ";":
      pending.clear()
      pendingFp.clear()
    elif text == "typedef" and paren == 0:
      noteCharTypedef(charTd, ptrTd, tokens, i, brace)
      noteVolatilePtr(volTd, tokens, i, brace)
    elif tokens[i].kind == tkIdent and not isKeyword(text):
      let qual = returnsQualPtr(tokens, i, ptrTd, volTd, brace)
      if paren == 0 and brace == 0 and qual.cnst:
        fnConst.incl(text)
      if paren == 0 and brace == 0 and qual.vol:
        fnVol.incl(text)
      let fp = fnPtrReturn(tokens, i, ptrTd, volTd, brace)
      let inside = interiors.len > 0 and brace >= interiors[^1]
      if not inside and fp.ok:
        # The '(' of `(*name)` is already open. A parameter list is a paren
        # outside that one. A file-scope or block declarator has only that one.
        let depth = paren - 1
        if depth > 0:
          pendingFp[text] = (cnst: fp.cnst, vol: fp.vol, stars: fp.stars)
        elif depth == 0:
          liveFp[text] = (depth: brace, cnst: fp.cnst, vol: fp.vol, stars: fp.stars)
      if not inside:
        let fact = declFact(tokens, i, aliases, ptrTd, volTd, brace)
        if fact.ok:
          let nxt = if i + 1 < tokens.len: tokens[i + 1].text else: ""
          # Parentheses around `(* name)` are open here. A parameter list
          # is a parenthesis outside those.
          let depth = paren - openGroups(tokens, i)
          if depth > 0 and nxt in [",", ")"]:
            pending[text] = (cnst: fact.cnst, vol: fact.vol, stru: fact.stru,
              stars: fact.stars)
          elif depth == 0:
            live[text] = (depth: brace, cnst: fact.cnst, vol: fact.vol, stru: fact.stru,
              stars: fact.stars)
    inc i

proc citeInitList(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 13.1. A brace initializer that increments or assigns.
  ## `.name =` and `[0] =` are designators. A call is not seen.
  var i = 0
  while i + 1 < tokens.len:
    if tokens[i].text == "=" and assignEq(tokens, i) == i and tokens[i + 1].text == "{":
      let close = matchDelim(tokens, i + 1, "{", "}")
      if close > i:
        var j = i + 2
        while j < close:
          let modAt = modifiedIdent(tokens, j, close)
          if modAt >= 0:
            findings.add(path, tokens[modAt].line, "13.1",
              "initializer list has a side effect", true)
            j = modAt + 1
            continue
          if tokens[j].text == "=" and assignEq(tokens, j) == j:
            let prev = j - 1
            var designator = prev >= 0 and tokens[prev].text == "]"
            if prev >= 0 and tokens[prev].kind == tkIdent:
              let dot = prevSig(tokens, prev - 1)
              if dot >= 0 and tokens[dot].text == ".":
                designator = true
            if not designator:
              findings.add(path, tokens[j].line, "13.1",
                "initializer list has a side effect", true)
          inc j
        i = close
        continue
    inc i

proc citeEnumDup(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  var i = 0
  while i < tokens.len:
    if tokens[i].text == "enum":
      var k = sig(tokens, i + 1, tokens.len)
      if k < tokens.len and tokens[k].kind == tkIdent:
        k = sig(tokens, k + 1, tokens.len)
      if k < tokens.len and tokens[k].text == "{":
        let close = matchDelim(tokens, k, "{", "}")
        if close > k:
          citeEnumList(findings, path, tokens, k + 1, close)
          i = close
          continue
    inc i

proc gapHasChar(src: string, retLine, semiLine, nth: int): bool =
  ## True when the nth `return` on retLine has a character constant before
  ## its semicolon. Character constants are not tokens, so `return '\0';`
  ## looks like `return;`.
  var line = 1
  var start = 0
  var i = 0
  while i <= src.len:
    let atEnd = i == src.len or src[i] == '\n'
    if atEnd and line == retLine:
      let text = src[start ..< i]
      var seen = 0
      var c = 0
      while c + 6 <= text.len:
        let word = c == 0 or text[c - 1] notin {'a' .. 'z', 'A' .. 'Z', '_', '0' .. '9'}
        let tail = c + 6 < text.len and text[c + 6] in {'a' .. 'z', 'A' .. 'Z', '_', '0' .. '9'}
        if word and not tail and text[c ..< c + 6] == "return":
          if seen == nth:
            var j = c + 6
            var row = line
            var p = start + j
            while p < src.len and row <= semiLine:
              if src[p] == '\'':
                return true
              if src[p] == ';':
                return false
              if src[p] == '\n':
                inc row
              inc p
            return false
          inc seen
        inc c
      return false
    if i == src.len:
      break
    if src[i] == '\n':
      inc line
      start = i + 1
    inc i
  false

proc designatorKey(tokens: seq[Tok], at: int): string =
  ## `.name` or a one-token `[index]`, and only when `=` follows.
  result = ""
  if at >= tokens.len:
    return
  if tokens[at].text == ".":
    let name = at + 1
    if name + 1 < tokens.len and tokens[name].kind == tkIdent and tokens[name + 1].text == "=":
      return "." & tokens[name].text
    return
  if tokens[at].text != "[":
    return
  let close = matchDelim(tokens, at, "[", "]")
  if close != at + 2:
    return
  if tokens[at + 1].kind != tkNum and tokens[at + 1].kind != tkIdent:
    return
  if close + 1 >= tokens.len or tokens[close + 1].text != "=":
    return
  return "[" & tokens[at + 1].text & "]"

proc citeDesignatorBrace(findings: var seq[Finding], path: string, tokens: seq[Tok], openAt: int) =
  let close = matchDelim(tokens, openAt, "{", "}")
  if close < 0:
    return
  var seen = initHashSet[string]()
  var blocked = false
  var j = openAt + 1
  while j < close:
    if tokens[j].kind == tkPp:
      blocked = true
      inc j
      continue
    if tokens[j].text == "{":
      citeDesignatorBrace(findings, path, tokens, j)
      let inner = matchDelim(tokens, j, "{", "}")
      if inner > j:
        j = inner
      inc j
      continue
    if tokens[j].text == "(":
      let inner = matchDelim(tokens, j, "(", ")")
      if inner > j:
        j = inner
      inc j
      continue
    let prev = prevSig(tokens, j - 1)
    if prev >= openAt and tokens[prev].text in ["{", ","]:
      let key = designatorKey(tokens, j)
      if key.len > 0:
        if not blocked and key in seen:
          findings.add(path, tokens[j].line, "9.4",
            "initializer repeats '" & key & "'", true)
        if not blocked:
          seen.incl(key)
        if tokens[j].text == "[":
          let endb = matchDelim(tokens, j, "[", "]")
          if endb > j:
            j = endb
        elif tokens[j].text == ".":
          inc j
    inc j

proc citeDesignators(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 9.4. The same `.name` or simple `[index]` in one brace.
  ## A nested brace is another object. A positional overlap is not seen.
  var i = 0
  while i + 1 < tokens.len:
    if tokens[i].text == "=" and assignEq(tokens, i) == i and tokens[i + 1].text == "{":
      citeDesignatorBrace(findings, path, tokens, i + 1)
      let close = matchDelim(tokens, i + 1, "{", "}")
      if close > i:
        i = close
    inc i

proc mutableCharPtr(tokens: seq[Tok], nameAt: int): bool =
  ## `char *name`, `signed char *name`, `unsigned char *name`, or
  ## `char * const name`. const or volatile on the char is quiet.
  ## `char **` stays not decided.
  if nameAt + 1 < tokens.len and tokens[nameAt + 1].text in ["(", "["]:
    return false
  var stars = 0
  var qualified = false
  var k = nameAt - 1
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    if tokens[k].text == "*":
      inc stars
    elif tokens[k].text in ["const", "volatile"] and stars > 0:
      qualified = true
    dec k
  if stars != 1 or qualified or k < 0 or tokens[k].text != "char":
    return false
  var prev = prevSig(tokens, k - 1)
  while prev >= 0 and tokens[prev].text in ["signed", "unsigned"]:
    prev = prevSig(tokens, prev - 1)
  prev < 0 or tokens[prev].text notin ["const", "volatile", ".", ">"]

proc localeStoreFn(name: string): bool =
  name in ["getenv", "setlocale", "localeconv", "strerror"]

proc citeLocaleStore(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 21.19. A store of getenv, setlocale, localeconv, or strerror
  ## into a simple char * whose pointee is not const. `q = p` is that store
  ## when p still holds the pointer. A typedef for char or for `char *`
  ## already declared in this file is that type. A const typedef, a use
  ## before the typedef, and a typedef after its block stay quiet. A
  ## parenthesized declarator in a block is that object, including a star
  ## inside or outside the parentheses. An initializer is that store when
  ## the parentheses sit between the name and `=` and the star sits outside
  ## them. A star inside the declarator parentheses is that store.
  ## `*(name) =` and `(*name) =` are dereferences. A store
  ## through * or . is not that name. asctime and ctime stay on 21.20.
  var brace = 0
  var paren = 0
  var interiors: seq[int] = @[]
  var pending: seq[string] = @[]
  var live = initTable[string, int]()
  var held = initTable[string, tuple[fn: string, depth: int]]()
  var charTd: seq[CharTd] = @[]
  var ptrTd: seq[CharTd] = @[]
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      held.clear()
      inc i
      continue
    let text = tokens[i].text
    if text == "{":
      let record = opensRecord(tokens, i)
      inc brace
      if record:
        interiors.add(brace)
        pending.setLen(0)
      else:
        for name in pending:
          live[name] = brace
        pending.setLen(0)
    elif text == "}":
      if interiors.len > 0 and interiors[^1] == brace:
        interiors.setLen(interiors.len - 1)
      if brace > 0:
        dec brace
      var drop: seq[string] = @[]
      for name, depth in live:
        if depth > brace:
          drop.add(name)
      for name in drop:
        live.del(name)
      drop.setLen(0)
      for name, fact in held:
        if fact.depth > brace:
          drop.add(name)
      for name in drop:
        held.del(name)
      var n = charTd.len
      while n > 0 and charTd[n - 1].depth > brace:
        dec n
      charTd.setLen(n)
      n = ptrTd.len
      while n > 0 and ptrTd[n - 1].depth > brace:
        dec n
      ptrTd.setLen(n)
    elif text in ["if", "for", "while", "do", "switch", "goto",
                  "break", "continue", "case", "default"]:
      held.clear()
    elif text == "(":
      if i > 0 and tokens[i - 1].kind == tkIdent and localeStoreFn(tokens[i - 1].text):
        let dest = callDest(tokens, i - 1)
        if dest.len > 0:
          if dest in live:
            findings.add(path, tokens[i - 1].line, "21.19",
              "pointer from '" & tokens[i - 1].text & "' is not const", true)
          held[dest] = (fn: tokens[i - 1].text, depth: brace)
      inc paren
    elif text == ")":
      if paren > 0:
        dec paren
    elif text == ";":
      pending.setLen(0)
    elif text == "typedef" and paren == 0:
      noteCharTypedef(charTd, ptrTd, tokens, i, brace)
    elif tokens[i].kind == tkIdent and not isKeyword(text):
      if mutableCharObject(tokens, i, charTd, ptrTd, brace):
        let inside = interiors.len > 0 and brace >= interiors[^1]
        if not inside:
          let nxt = if i + 1 < tokens.len: tokens[i + 1].text else: ""
          if paren > 0 and nxt in [",", ")"]:
            if groupParens(tokens, i) == paren:
              live[text] = brace
            else:
              pending.add(text)
          elif paren == 0:
            live[text] = brace
      if paren == 0 and i + 1 < tokens.len and tokens[i + 1].text == "=" and
          assignEq(tokens, i + 1) == i + 1:
        let before = prevSig(tokens, i - 1)
        let thru = before >= 0 and tokens[before].text in ["*", ".", ">"]
        if not thru:
          if i + 3 < tokens.len and tokens[i + 2].kind == tkIdent and
              not isKeyword(tokens[i + 2].text) and
              tokens[i + 3].text in [";", ","] and tokens[i + 2].text in held:
            let fn = held[tokens[i + 2].text].fn
            if text in live and text != tokens[i + 2].text:
              findings.add(path, tokens[i].line, "21.19",
                "pointer from '" & fn & "' is not const", true)
            held[text] = (fn: fn, depth: brace)
          elif text in held:
            held.del(text)
    inc i

proc paramArity(tokens: seq[Tok], openAt, closeAt: int): tuple[ok: bool, n: int, variadic: bool] =
  ## Empty () is unknown. (void) is zero. `...` is variadic and is not a parameter.
  result = (ok: false, n: 0, variadic: false)
  var segs = 0
  var dots = false
  var onlyVoid = false
  var depth = 0
  var segAny = false
  var segVoid = false
  var segOther = false
  proc closeSeg() =
    if not segAny:
      return
    inc segs
    if segVoid and not segOther and segs == 1:
      onlyVoid = true
    else:
      onlyVoid = false
    segAny = false
    segVoid = false
    segOther = false
  for k in openAt + 1 ..< closeAt:
    if tokens[k].kind == tkPp:
      continue
    let text = tokens[k].text
    if depth == 0 and text == ",":
      closeSeg()
      continue
    if depth == 0 and text == ".":
      dots = true
      continue
    segAny = true
    if text == "(" or text == "[":
      inc depth
      segOther = true
    elif (text == ")" or text == "]") and depth > 0:
      dec depth
    elif text == "void" and not segOther:
      segVoid = true
    else:
      segOther = true
  closeSeg()
  if segs == 0 and not dots:
    return
  if not dots and segs == 1 and onlyVoid:
    return (ok: true, n: 0, variadic: false)
  return (ok: true, n: segs, variadic: dots)

proc argCount(tokens: seq[Tok], openAt, closeAt: int): int =
  ## Zero when no significant token sits between the parentheses.
  var depth = 0
  var commas = 0
  var any = false
  for k in openAt + 1 ..< closeAt:
    if tokens[k].kind == tkPp:
      continue
    let text = tokens[k].text
    if depth == 0 and text == ",":
      inc commas
      continue
    if text == "(" or text == "[":
      inc depth
    elif (text == ")" or text == "]") and depth > 0:
      dec depth
    any = true
  if not any:
    return 0
  commas + 1

proc citeArity(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## CERT EXP37-C. A call whose argument count differs from the definition
  ## in this file. Types, a prototype, and another file stay not decided.
  var defs = initTable[string, tuple[n: int, variadic: bool]]()
  var i = 0
  while i + 1 < tokens.len:
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text) and tokens[i + 1].text == "(":
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close >= 0:
        let tail = declaratorTail(tokens, close)
        if tail == "{" or tail == "knr":
          let arity = paramArity(tokens, i + 1, close)
          if arity.ok:
            defs[tokens[i].text] = (n: arity.n, variadic: arity.variadic)
    inc i
  i = 0
  while i + 1 < tokens.len:
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text) and tokens[i + 1].text == "(":
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close >= 0 and tokens[i].text in defs:
        let tail = declaratorTail(tokens, close)
        let decl = tail == "{" or tail == "knr" or
            (tail in [";", ","] and hasSpecifier(tokens, i))
        var first = close
        var k = i + 2
        while k < close and tokens[k].kind == tkPp:
          inc k
        if k < close:
          first = k
        let typed = first < close and tokens[first].text in declSpecs
        if not decl and not typed:
          let known = defs[tokens[i].text]
          let args = argCount(tokens, i + 1, close)
          var bad = args != known.n
          if known.variadic:
            bad = args < known.n
          if bad:
            findings.add(path, tokens[i].line, "EXP37-C",
              "call to '" & tokens[i].text & "' has " & $args & " arguments", true)
    inc i

proc citeUsedReturn(findings: var seq[Finding], ignored: var seq[IgnoredCall],
                     path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 17.7. A call whose value is thrown away, when this file
  ## defines that function with a non-void return. A void function is quiet.
  ## An assignment, a return, and any other use are quiet. A cast to void
  ## still throws the value away. A discarded call of a name this file does
  ## not define is remembered for other files. A call through a pointer stays
  ## not decided. A typedef already declared in this file is not the function,
  ## so `HideTd (name);` and `HideTd (name(...)) {` are not a call of HideTd.
  var returns = initHashSet[string]()
  var voids = initHashSet[string]()
  var knownTd = initHashSet[string]()
  var ppTd: seq[PpNames] = @[]
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      let word = directiveWord(tokens[i].text)
      if word in ["if", "ifdef", "ifndef", "else", "elif", "elifdef", "elifndef", "endif"]:
        branchNames(ppTd, knownTd, word)
      inc i
      continue
    if tokens[i].text == "typedef":
      for tdAt in typedefDeclNames(tokens, i):
        knownTd.incl(tokens[tdAt].text)
    if i + 1 < tokens.len and tokens[i].kind == tkIdent and
        not isKeyword(tokens[i].text) and tokens[i].text notin knownTd and
        tokens[i + 1].text == "(":
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close >= 0:
        let tail = declaratorTail(tokens, close)
        if tail == "{" or tail == "knr":
          if returnsValue(tokens, i):
            returns.incl(tokens[i].text)
          else:
            voids.incl(tokens[i].text)
    inc i
  knownTd = initHashSet[string]()
  ppTd.setLen(0)
  i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      let word = directiveWord(tokens[i].text)
      if word in ["if", "ifdef", "ifndef", "else", "elif", "elifdef", "elifndef", "endif"]:
        branchNames(ppTd, knownTd, word)
      inc i
      continue
    if tokens[i].text == "typedef":
      for tdAt in typedefDeclNames(tokens, i):
        knownTd.incl(tokens[tdAt].text)
    if i + 1 < tokens.len and tokens[i].kind == tkIdent and
        not isKeyword(tokens[i].text) and tokens[i].text notin knownTd and
        tokens[i + 1].text == "(":
      let name = tokens[i].text
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close >= 0:
        let tail = declaratorTail(tokens, close)
        let prev = prevSig(tokens, i - 1)
        let typed = prev >= 0 and (tokens[prev].text in declSpecs or tokens[prev].text == "*" or
            tokens[prev].text in ["const", "volatile", "restrict"] or
            (tokens[prev].kind == tkIdent and not isKeyword(tokens[prev].text)))
        let decl = tail == "{" or tail == "knr" or (tail in [";", ","] and typed)
        if not decl and resultIgnored(tokens, i, i + 1):
          if name in returns and name notin voids:
            findings.add(path, tokens[i].line, "17.7",
              "return value of '" & name & "' is not used", true)
          elif name notin returns and name notin voids:
            ignored.add IgnoredCall(path: path, line: tokens[i].line, name: name)
    inc i

proc citeSelfAssign(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 2.2. A statement that stores a name into itself.
  ## `name = name + 1` is quiet. Any other dead store is not seen.
  var i = 0
  while i + 3 < tokens.len:
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text) and
        tokens[i + 1].text == "=" and assignEq(tokens, i + 1) == i + 1 and
        tokens[i + 2].kind == tkIdent and tokens[i + 2].text == tokens[i].text and
        tokens[i + 3].text in [";", ","]:
      let prev = prevSig(tokens, i - 1)
      if prev < 0 or tokens[prev].text notin [".", ">", "*", "[", "&"]:
        findings.add(path, tokens[i].line, "2.2",
          "assignment of '" & tokens[i].text & "' to itself", true)
    inc i

proc emptyArrayBound(tokens: seq[Tok], eqAt: int): bool =
  ## The declarator before `=` contains an empty `[]`.
  var k = eqAt - 1
  var paren = 0
  var bracket = 0
  while k >= 0:
    let text = tokens[k].text
    if text == ")" or text == "]":
      if text == ")": inc paren else: inc bracket
    elif text == "(" and paren > 0:
      dec paren
    elif text == "[" and bracket > 0:
      dec bracket
    elif paren == 0 and bracket == 0 and text in [";", "{", "}", ",", "="]:
      break
    dec k
  var lo = k + 1
  paren = 0
  bracket = 0
  while lo + 1 < eqAt:
    let text = tokens[lo].text
    if text == "(":
      inc paren
    elif text == ")" and paren > 0:
      dec paren
    elif text == "[":
      if paren == 0 and bracket == 0 and tokens[lo + 1].text == "]":
        return true
      inc bracket
    elif text == "]" and bracket > 0:
      dec bracket
    inc lo
  false

proc braceHasDesignator(tokens: seq[Tok], openAt: int): bool =
  let close = matchDelim(tokens, openAt, "{", "}")
  if close < 0:
    return false
  var j = openAt + 1
  while j < close:
    if tokens[j].text == ".":
      let name = j + 1
      if name + 1 < close and tokens[name].kind == tkIdent and tokens[name + 1].text == "=":
        return true
    elif tokens[j].text == "[":
      let endb = matchDelim(tokens, j, "[", "]")
      if endb > j and endb + 1 < close and tokens[endb + 1].text == "=":
        return true
    inc j
  false

proc matchBracketBack(tokens: seq[Tok], closeAt: int): int =
  var depth = 0
  for i in countdown(closeAt, 0):
    if tokens[i].text == "]":
      inc depth
    elif tokens[i].text == "[":
      dec depth
      if depth == 0:
        return i
  -1

proc declaratorBracket(tokens: seq[Tok], at: int): bool =
  ## A `[` in a declarator. `a[i]` and `f()[i]` are uses.
  let prev = prevSig(tokens, at - 1)
  if prev < 0:
    return false
  if tokens[prev].text == "]":
    let open = matchBracketBack(tokens, prev)
    return open >= 0 and declaratorBracket(tokens, open)
  if tokens[prev].kind == tkIdent and not isKeyword(tokens[prev].text):
    return hasSpecifier(tokens, prev) or specBefore(tokens, prev)
  if tokens[prev].text == ")":
    let open = matchParenBack(tokens, prev)
    if open < 0:
      return false
    return hasSpecifier(tokens, open) or specBefore(tokens, open)
  false

proc boundOf(tokens: seq[Tok], lo, hi: int, names: HashSet[string]): string =
  ## "star" is `[*]`. "vla" names an object. "near" names something else.
  ## "const" is a literal, an operator, or sizeof. "empty" is `[]`.
  var stars = 0
  var other = 0
  var objs = 0
  var unknowns = 0
  var i = lo
  while i < hi:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if tokens[i].kind == tkIdent and not isKeyword(text):
      if text in names:
        inc objs
      else:
        inc unknowns
    elif text == "*":
      inc stars
    elif text != "[" and text != "]":
      inc other
    inc i
  if objs > 0:
    return "vla"
  if unknowns > 0:
    return "near"
  if stars == 1 and other == 0:
    return "star"
  if stars == 0 and other == 0:
    return "empty"
  "const"

proc citeVla(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 18.8. A declarator bound that is `[*]` or that names an
  ## object in this file. A literal, `[]`, and sizeof stay quiet. A name this
  ## file does not declare stays not decided.
  var names = initHashSet[string]()
  for i, tok in tokens:
    if tok.kind == tkIdent and not isKeyword(tok.text) and
        (objectDecl(tokens, i) or laterDeclarator(tokens, i) or fileObject(tokens, i)):
      names.incl(tok.text)
  var i = 0
  while i < tokens.len:
    if tokens[i].text == "[" and declaratorBracket(tokens, i):
      let close = matchDelim(tokens, i, "[", "]")
      if close > i:
        let kind = boundOf(tokens, i + 1, close, names)
        if kind == "vla" or kind == "star":
          findings.add(path, tokens[i].line, "18.8", "variable length array", true)
        elif kind == "near":
          noteNear("18.8")
        i = close
    inc i

proc citeArrayBound(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 9.5. An array with an empty bound and a designated initializer.
  ## An explicit bound and a positional list are quiet.
  var i = 0
  while i + 1 < tokens.len:
    if tokens[i].text == "=" and assignEq(tokens, i) == i and
        initializerEquals(tokens, i) and tokens[i + 1].text == "{" and
        emptyArrayBound(tokens, i) and braceHasDesignator(tokens, i + 1):
      findings.add(path, tokens[i].line, "9.5",
        "array with a designator has no size", true)
      let close = matchDelim(tokens, i + 1, "{", "}")
      if close > i:
        i = close
    inc i

proc intZero(text: string): bool =
  ## An integer constant whose value is zero. A float is not one.
  if text.len == 0 or text[0] != '0':
    return false
  var i = 1
  if text.len > 1 and text[1] in {'x', 'X'}:
    i = 2
    var digits = 0
    while i < text.len and text[i] in {'0' .. '9', 'a' .. 'f', 'A' .. 'F'}:
      if text[i] != '0':
        return false
      inc digits
      inc i
    if digits == 0:
      return false
  else:
    while i < text.len and text[i] == '0':
      inc i
    if i < text.len and text[i] in {'1' .. '9', '.', 'e', 'E', 'p', 'P'}:
      return false
  while i < text.len and text[i] in {'u', 'U', 'l', 'L'}:
    inc i
  i == text.len

proc zeroAt(tokens: seq[Tok], i: int): bool =
  i >= 0 and i < tokens.len and tokens[i].kind == tkNum and intZero(tokens[i].text)

proc ptrTdVisible(td: seq[tuple[name: string, depth: int]], name: string, brace: int): bool =
  for i in countdown(td.len - 1, 0):
    if td[i].name == name and td[i].depth <= brace:
      return true
  false

proc noteNullTypedef(td, names: var seq[tuple[name: string, depth: int]],
                     tokens: seq[Tok], at, brace: int) =
  ## `typedef T *Name` and `typedef PtrName Alias`. Every typedef name at
  ## depth 0 is kept. A star inside parentheses, and a name before `(` or
  ## `[`, are not recorded.
  var depth = 0
  var stars = 0
  var basePtr = false
  var i = at + 1
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text in ["(", "[", "{"]:
      inc depth
    elif text in [")", "]", "}"] and depth > 0:
      dec depth
    elif depth == 0 and (text == ";" or text == "{"):
      break
    elif depth == 0 and text == ",":
      stars = 0
    elif depth == 0 and text == "*":
      inc stars
    elif depth == 0 and tokens[i].kind == tkIdent and not isKeyword(text):
      let nxt = sig(tokens, i + 1, tokens.len)
      let nxtText = if nxt < tokens.len: tokens[nxt].text else: ""
      if nxtText in [";", ",", ")"]:
        names.add((text, brace))
        if stars >= 1 or basePtr:
          td.add((text, brace))
      elif stars == 0 and not basePtr and ptrTdVisible(td, text, brace):
        basePtr = true
    inc i

proc sharedNullTypedef(tokens: seq[Tok], commaAt: int,
                        td: seq[tuple[name: string, depth: int]], brace: int): bool =
  ## The pointer typedef in the specifier before this comma.
  ## `Ptr a, b` shares Ptr. A typedef declaration stays quiet.
  var depth = 0
  var k = commaAt - 1
  var start = -1
  while k >= 0:
    if tokens[k].kind == tkPp:
      dec k
      continue
    let text = tokens[k].text
    if text in [")", "]", "}"]:
      inc depth
    elif text in ["(", "[", "{"] and depth > 0:
      dec depth
    elif depth == 0 and text in [";", "{", "}", "("]:
      start = k
      break
    dec k
  var stars = 0
  depth = 0
  var i = if start >= 0: start + 1 else: 0
  while i < commaAt:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text in ["(", "[", "{"]:
      inc depth
    elif text in [")", "]", "}"] and depth > 0:
      dec depth
    elif depth == 0:
      if text == "typedef":
        return false
      if text == "*":
        inc stars
      elif text == ",":
        stars = 0
      elif stars == 0 and tokens[i].kind == tkIdent and not isKeyword(text) and
          ptrTdVisible(td, text, brace):
        return true
    inc i
  false

proc declWordBeforeComma(tokens: seq[Tok], commaAt: int): bool =
  ## `int a, *b` and `const int a, *b`. The star belongs to this declarator.
  ## `struct Tag a, *b`, `union Tag a, *b`, and `enum Tag a, *b` are that
  ## pointer. A typedef declaration stays quiet.
  const typeWords = ["void", "char", "short", "int", "long", "float", "double",
                     "signed", "unsigned", "_Bool", "bool", "struct", "enum", "union"]
  var depth = 0
  var k = commaAt - 1
  var start = -1
  while k >= 0:
    if tokens[k].kind == tkPp:
      dec k
      continue
    let text = tokens[k].text
    if text in [")", "]", "}"]:
      inc depth
    elif text in ["(", "[", "{"] and depth > 0:
      dec depth
    elif depth == 0 and text in [";", "{", "}", "("]:
      start = k
      break
    dec k
  var stars = 0
  depth = 0
  var i = if start >= 0: start + 1 else: 0
  while i < commaAt:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text in ["(", "[", "{"]:
      inc depth
    elif text in [")", "]", "}"] and depth > 0:
      dec depth
    elif depth == 0:
      if text == "typedef":
        return false
      if text == "*":
        inc stars
      elif text == ",":
        stars = 0
      elif stars == 0 and text in ["const", "volatile", "restrict", "static",
          "extern", "auto", "register", "inline"]:
        discard
      elif stars == 0 and text in typeWords:
        return true
    inc i
  false

proc inTypedefDecl(tokens: seq[Tok], at: int): bool =
  ## True when `at` sits in a typedef declaration.
  var depth = 0
  var k = at
  while k >= 0:
    if tokens[k].kind == tkPp:
      dec k
      continue
    let text = tokens[k].text
    if text in [")", "]", "}"]:
      inc depth
    elif text in ["(", "[", "{"] and depth > 0:
      dec depth
    elif depth == 0 and text == "typedef":
      return true
    elif depth == 0 and text in [";", "{", "}", "("]:
      return false
    dec k
  false

proc hiddenPtrDecl(tokens: seq[Tok], nameAt: int,
                   td, names: seq[tuple[name: string, depth: int]], brace: int): bool =
  ## `PtrName name` when PtrName is a pointer typedef already written here.
  ## `PtrName a, b` shares that typedef. A star before the name is that
  ## pointer when the specifier is a typedef already written here,
  ## or a type keyword before the comma. A star on a parenthesized
  ## struct, union, or enum declarator is that pointer.
  ## Parentheses that wrap the name are the same declarator.
  ## A parenthesis that is not that wrap stays quiet.
  if nameAt + 1 < tokens.len and tokens[nameAt + 1].text == "(":
    return false
  var sawStar = false
  var k = nameAt - 1
  var depth = 0
  while k >= 0:
    if tokens[k].kind == tkPp:
      dec k
      continue
    let text = tokens[k].text
    if text in [")", "]", "}"]:
      inc depth
    elif text in ["(", "[", "{"] and depth > 0:
      dec depth
    elif depth == 0 and text == "(":
      if not wrapsDeclarator(tokens, k, nameAt):
        return false
    elif depth == 0 and text == "*":
      sawStar = true
    elif depth == 0 and text == ",":
      if inTypedefDecl(tokens, k):
        return false
      if sawStar:
        if sharedNullTypedef(tokens, k, names, brace):
          return true
        return declWordBeforeComma(tokens, k)
      return sharedNullTypedef(tokens, k, td, brace)
    elif depth == 0 and text in ["const", "volatile", "restrict"]:
      discard
    elif depth == 0 and tokens[k].kind == tkIdent and not isKeyword(text):
      let prev = prevSig(tokens, k - 1)
      if prev >= 0 and tokens[prev].text in ["struct", "union", "enum", "typedef"]:
        if sawStar and tokens[prev].text != "typedef" and not inTypedefDecl(tokens, k):
          return true
        return false
      if inTypedefDecl(tokens, k):
        return false
      if sawStar:
        return ptrTdVisible(names, text, brace)
      return ptrTdVisible(td, text, brace)
    elif depth == 0 and text in declWords:
      if sawStar and not inTypedefDecl(tokens, k):
        return true
      return false
    elif depth == 0:
      return false
    dec k
  false

proc groupParens(tokens: seq[Tok], nameAt: int): int =
  ## Grouping parentheses wrapped around this declarator name.
  var k = nameAt - 1
  while k >= 0:
    if tokens[k].kind == tkPp:
      dec k
      continue
    if tokens[k].text in ["*", "const", "volatile", "restrict"]:
      dec k
      continue
    if tokens[k].text == "(" and wrapsDeclarator(tokens, k, nameAt):
      inc result
      dec k
      continue
    break

proc afterGroup(tokens: seq[Tok], nameAt: int, decl: bool): int =
  ## The name, or the last `)` of a group wrapped around it.
  ## A `)` that closes a call stays on the name. A declaration still
  ## skips the parentheses around its own declarator.
  result = nameAt
  while true:
    let nxt = sig(tokens, result + 1, tokens.len)
    if nxt >= tokens.len or tokens[nxt].text != ")":
      break
    let openAt = parenOpen(tokens, nxt)
    if openAt < 0 or not wrapsDeclarator(tokens, openAt, nameAt):
      break
    if not decl:
      let before = prevSig(tokens, openAt - 1)
      if before >= 0:
        let btxt = tokens[before].text
        if btxt in ["sizeof", "_Alignof", "alignof", "alignas", "_Alignas"]:
          break
        if (tokens[before].kind == tkIdent and not isKeyword(btxt)) or
            btxt in [")", "]"]:
          break
    result = nxt

proc callParen(tokens: seq[Tok], openAt: int): bool =
  ## The `(` belongs to a call or to `sizeof`, not to a group around a name.
  let before = prevSig(tokens, openAt - 1)
  if before < 0:
    return false
  let btxt = tokens[before].text
  if btxt in ["sizeof", "_Alignof", "alignof", "alignas", "_Alignas"]:
    return true
  (tokens[before].kind == tkIdent and not isKeyword(btxt)) or btxt in [")", "]"]

proc beforeOperand(tokens: seq[Tok], nameAt: int): int =
  ## The token before this name. Parentheses wrapped around the name,
  ## and a star inside them, are skipped. A call is not that group.
  ## `0 == *name` stays on the star.
  result = prevSig(tokens, nameAt - 1)
  var k = result
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    k = prevSig(tokens, k - 1)
  if k >= 0 and tokens[k].text == "(" and wrapsDeclarator(tokens, k, nameAt) and
      not callParen(tokens, k):
    result = k
  while result >= 0 and tokens[result].text == "(" and
      wrapsDeclarator(tokens, result, nameAt) and not callParen(tokens, result):
    result = prevSig(tokens, result - 1)

proc zeroParens(tokens: seq[Tok], openAt: int): bool =
  ## Inside this `(...)` is only an integer zero and parentheses.
  let close = matchDelim(tokens, openAt, "(", ")")
  if close <= openAt:
    return false
  var k = openAt + 1
  while k < close and (tokens[k].kind == tkPp or tokens[k].text == "("):
    inc k
  if not zeroAt(tokens, k):
    return false
  inc k
  while k < close and (tokens[k].kind == tkPp or tokens[k].text == ")"):
    inc k
  k == close

proc parenOnlyZero(tokens: seq[Tok], openAt: int): bool =
  ## `(0)` and `((0))`. `(1)`, `(0 + 0)`, and a call stay quiet.
  if callParen(tokens, openAt):
    return false
  zeroParens(tokens, openAt)

proc nullZeroAt(tokens: seq[Tok], i: int): bool =
  ## A lone integer zero, or parentheses around one. NULL stays quiet.
  if zeroAt(tokens, i):
    return true
  if i < 0 or i >= tokens.len:
    return false
  if tokens[i].text == "(":
    return parenOnlyZero(tokens, i)
  if tokens[i].text != ")":
    return false
  let openAt = parenOpen(tokens, i)
  openAt >= 0 and matchDelim(tokens, openAt, "(", ")") == i and
    parenOnlyZero(tokens, openAt)

proc castHidesPtr(tokens: seq[Tok], openAt, closeAt: int,
                  td: seq[tuple[name: string, depth: int]], brace: int): bool =
  ## `(PtrName)0`, `(const PtrName)0`, and `((PtrName))0`.
  ## A star stays quiet. Parentheses around the name are that cast.
  var sawName = false
  var depth = 0
  var i = openAt + 1
  while i < closeAt:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text == "(":
      inc depth
    elif text == ")":
      if depth == 0:
        return false
      dec depth
    elif text in ["const", "volatile", "restrict"]:
      discard
    elif not sawName and tokens[i].kind == tkIdent and not isKeyword(text) and
        ptrTdVisible(td, text, brace):
      sawName = true
    else:
      return false
    inc i
  sawName and depth == 0

proc isPtrDecl(tokens: seq[Tok], nameAt: int): bool =
  ## A declarator with a `*` before the name. A typedef that hides the star
  ## is not this declarator. `*p` as a use has no type word, so it is not
  ## a declaration.
  if nameAt + 1 < tokens.len and tokens[nameAt + 1].text == "(":
    return false
  var k = nameAt - 1
  var paren = 0
  var stars = 0
  while k >= 0:
    let text = tokens[k].text
    if text == ")":
      inc paren
    elif text == "(" and paren > 0:
      dec paren
    elif paren == 0 and text == "*":
      inc stars
    elif paren == 0 and text == "(" and stars > 0:
      dec k
      continue
    elif paren == 0 and text in ["const", "volatile", "restrict"]:
      discard
    else:
      break
    dec k
  if stars == 0 or k < 0:
    return false
  let spec = tokens[k].text
  if spec in declWords or spec in ["struct", "union", "enum", "extern", "static",
      "typedef", "inline", "auto", "register"]:
    return true
  if tokens[k].kind == tkIdent and not isKeyword(spec):
    let prev = prevSig(tokens, k - 1)
    return prev >= 0 and tokens[prev].text in ["struct", "union", "enum"]
  false

proc opensCast(tokens: seq[Tok], openAt: int): bool =
  ## `(` of a cast. A declarator, a call, and `sizeof` stay outside.
  let prev = prevSig(tokens, openAt - 1)
  if prev < 0:
    return true
  let text = tokens[prev].text
  if text in ["sizeof", "_Alignof", "alignof", "alignas", "_Alignas",
      "if", "while", "for", "switch", "do"]:
    return false
  if text in declSpecs:
    return false
  if text in [")", "]"]:
    return false
  if tokens[prev].kind == tkIdent and not isKeyword(text):
    return false
  text in ["=", ",", ";", "{", "}", "(", "return", "!", "~", "?", ":",
    "+", "-", "*", "/", "%", "&", "|", "^", "<", ">"]

proc functionPointerType(tokens: seq[Tok], openAt, closeAt: int): bool =
  ## `(void (*)(void))` between the cast parentheses.
  var i = openAt + 1
  while i < closeAt:
    if tokens[i].text == "(":
      var k = i + 1
      while k < closeAt and tokens[k].text in ["const", "volatile", "restrict"]:
        inc k
      if k < closeAt and tokens[k].text == "*":
        let starClose = matchDelim(tokens, i, "(", ")")
        if starClose > i and starClose + 1 < closeAt and tokens[starClose + 1].text == "(":
          return true
    inc i
  false

proc starBefore(tokens: seq[Tok], nameAt: int): bool =
  var k = nameAt - 1
  while k >= 0 and tokens[k].text in ["const", "volatile", "restrict"]:
    dec k
  k >= 0 and tokens[k].text == "*"

proc voidPointerName(tokens: seq[Tok], nameAt: int): bool =
  ## `void *name`. `void **name` is a pointer to a pointer.
  var k = nameAt - 1
  var stars = 0
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    if tokens[k].text == "*":
      inc stars
    dec k
  stars == 1 and k >= 0 and tokens[k].text == "void"

proc citePtrInt(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 11.4. A cast between a pointer to an object and an integer.
  ## A null pointer constant, a pointer to void, a typedef, a call, a member,
  ## and a function pointer stay quiet.
  const intWords = ["char", "short", "int", "long", "signed", "unsigned",
                    "_Bool", "bool", "size_t"]
  var ptrs = initHashSet[string]()
  var ints = initHashSet[string]()
  var fns = initHashSet[string]()
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text):
      let name = tokens[i].text
      if i + 1 < tokens.len and tokens[i + 1].text == "(":
        let close = matchDelim(tokens, i + 1, "(", ")")
        if close >= 0:
          let tail = declaratorTail(tokens, close)
          if tail == "{" or tail == "knr" or (tail in [";", ","] and hasSpecifier(tokens, i)):
            fns.incl(name)
      elif (objectDecl(tokens, i) or laterDeclarator(tokens, i) or fileObject(tokens, i)) and
          not (i + 1 < tokens.len and tokens[i + 1].text == "("):
        if starBefore(tokens, i) and not voidPointerName(tokens, i):
          ptrs.incl(name)
        else:
          var k = i - 1
          var depth = 0
          var kind = ""
          while k >= 0 and kind.len == 0:
            let text = tokens[k].text
            if text == ")" or text == "]":
              inc depth
            elif text == "(" or text == "[":
              if depth == 0:
                break
              dec depth
            elif depth == 0 and text in [";", "{", "}"]:
              break
            elif depth == 0 and text in intWords:
              kind = "int"
            elif depth == 0 and text in ["float", "double", "void", "struct", "union", "enum"]:
              kind = "other"
            elif depth == 0 and tokens[k].kind == tkIdent and not isKeyword(text):
              kind = "other"
            dec k
          if kind == "int":
            ints.incl(name)
    inc i
  i = 0
  while i < tokens.len:
    if tokens[i].text == "(" and opensCast(tokens, i):
      let close = matchDelim(tokens, i, "(", ")")
      if close > i:
        var stars = 0
        var intT = false
        var voidT = false
        var objT = false
        var skip = false
        var k = i + 1
        while k < close and not skip:
          let text = tokens[k].text
          if text == "*":
            inc stars
          elif text in ["const", "volatile", "restrict"] or tokens[k].kind == tkPp:
            discard
          elif text == "void":
            voidT = true
          elif text in intWords:
            intT = true
          elif text in ["struct", "union", "enum"]:
            objT = true
          elif text in ["float", "double"]:
            objT = true
          else:
            skip = true
          inc k
        let toPtr = not skip and stars > 0 and not voidT and (intT or objT)
        let toInt = not skip and stars == 0 and intT and not voidT and not objT
        if (toPtr or toInt) and close + 1 < tokens.len:
          let op = close + 1
          let opText = tokens[op].text
          var hit = false
          if opText == "&" and not (op + 1 < tokens.len and tokens[op + 1].text == "&"):
            let named = op + 1 < tokens.len and tokens[op + 1].kind == tkIdent and
                tokens[op + 1].text in fns
            hit = toInt and not named
          elif tokens[op].kind == tkNum and not intZero(opText):
            hit = toPtr
          elif tokens[op].kind == tkIdent and not isKeyword(opText):
            let nxt = sig(tokens, op + 1, tokens.len)
            var member = false
            if nxt < tokens.len and tokens[nxt].text in [".", "[", "("]:
              member = true
            elif nxt + 1 < tokens.len and tokens[nxt].text == "-" and tokens[nxt + 1].text == ">":
              member = true
            if not member and toInt and opText in ptrs and opText notin ints:
              hit = true
            elif not member and toPtr and opText in ints and opText notin ptrs:
              hit = true
          if hit:
            findings.add(path, tokens[i].line, "11.4",
              "cast between a pointer and an integer", false)
            findings.add(path, tokens[i].line, "INT36-C",
              "pointer converted to or from an integer", true)
    inc i

proc operandMember(tokens: seq[Tok], op: int): bool =
  let nxt = sig(tokens, op + 1, tokens.len)
  if nxt >= tokens.len:
    return false
  if tokens[nxt].text in [".", "[", "("]:
    return true
  nxt + 1 < tokens.len and tokens[nxt].text == "-" and tokens[nxt + 1].text == ">"

proc citeVoidArith(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 11.6. A cast between pointer to void and an arithmetic type.
  ## A null pointer constant, a typedef, a call, and a member stay quiet.
  ## A name declared as both `void *` and another pointer stays quiet.
  const arithWords = ["char", "short", "int", "long", "signed", "unsigned",
                      "_Bool", "bool", "size_t", "float", "double"]
  var voids = initHashSet[string]()
  var notVoid = initHashSet[string]()
  var arith = initHashSet[string]()
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text) and
        (objectDecl(tokens, i) or laterDeclarator(tokens, i) or fileObject(tokens, i)) and
        not (i + 1 < tokens.len and tokens[i + 1].text == "("):
      let name = tokens[i].text
      if voidPointerName(tokens, i):
        voids.incl(name)
      elif starBefore(tokens, i):
        notVoid.incl(name)
      else:
        var k = i - 1
        var depth = 0
        var kind = ""
        while k >= 0 and kind.len == 0:
          let text = tokens[k].text
          if text == ")" or text == "]":
            inc depth
          elif text == "(" or text == "[":
            if depth == 0:
              break
            dec depth
          elif depth == 0 and text in [";", "{", "}"]:
            break
          elif depth == 0 and text in arithWords:
            kind = "arith"
          elif depth == 0 and (text in ["struct", "union", "enum", "void"] or
              (tokens[k].kind == tkIdent and not isKeyword(text))):
            kind = "other"
          dec k
        if kind == "arith":
          arith.incl(name)
    inc i
  i = 0
  while i < tokens.len:
    if tokens[i].text == "(" and opensCast(tokens, i):
      let close = matchDelim(tokens, i, "(", ")")
      if close > i and close + 1 < tokens.len:
        var stars = 0
        var voidT = false
        var arithT = false
        var other = false
        var k = i + 1
        while k < close and not other:
          let text = tokens[k].text
          if text == "*":
            inc stars
          elif text in ["const", "volatile", "restrict"] or tokens[k].kind == tkPp:
            discard
          elif text == "void":
            voidT = true
          elif text in arithWords:
            arithT = true
          else:
            other = true
          inc k
        let toVoid = not other and voidT and not arithT and stars == 1
        let toArith = not other and arithT and not voidT and stars == 0
        let op = close + 1
        if not operandMember(tokens, op):
          let opText = tokens[op].text
          var hit = false
          if tokens[op].kind == tkNum and not intZero(opText):
            hit = toVoid
          elif tokens[op].kind == tkIdent and not isKeyword(opText):
            if toVoid and opText in arith and opText notin voids:
              hit = true
            elif toArith and opText in voids and opText notin arith and opText notin notVoid:
              hit = true
          if hit:
            findings.add(path, tokens[i].line, "11.6",
              "cast between void pointer and an arithmetic type", true)
    inc i

proc citeFromVoid(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 11.5. A cast from pointer to void to a pointer to an object.
  ## A typedef, a call, a member, and a name that is also another pointer stay quiet.
  var voids = initHashSet[string]()
  var notVoid = initHashSet[string]()
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text) and
        (objectDecl(tokens, i) or laterDeclarator(tokens, i) or fileObject(tokens, i)) and
        not (i + 1 < tokens.len and tokens[i + 1].text == "("):
      if voidPointerName(tokens, i):
        voids.incl(tokens[i].text)
      elif starBefore(tokens, i):
        notVoid.incl(tokens[i].text)
    inc i
  i = 0
  while i < tokens.len:
    if tokens[i].text == "(" and opensCast(tokens, i):
      let close = matchDelim(tokens, i, "(", ")")
      if close > i and close + 1 < tokens.len and not operandMember(tokens, close + 1):
        var stars = 0
        var objT = false
        var named = false
        var k = i + 1
        while k < close and not named:
          let text = tokens[k].text
          if text == "*":
            inc stars
          elif text in ["const", "volatile", "restrict", "void"] or tokens[k].kind == tkPp:
            discard
          elif text in ["struct", "union", "enum"]:
            objT = true
          elif tokens[k].kind == tkIdent and not isKeyword(text):
            let prev = prevSig(tokens, k - 1)
            if prev >= 0 and tokens[prev].text in ["struct", "union", "enum"]:
              discard
            else:
              named = true
          else:
            objT = true
          inc k
        let toObj = stars > 0 and objT and not named
        if toObj and tokens[close + 1].kind == tkIdent and
            not isKeyword(tokens[close + 1].text):
          let name = tokens[close + 1].text
          if name in voids and name notin notVoid:
            findings.add(path, tokens[i].line, "11.5",
              "cast from a void pointer to an object pointer", false)
    inc i

proc pointeeKey(tokens: seq[Tok], nameAt: int): string =
  ## Unqualified type in front of this pointer declarator. "" is a typedef.
  if not starBefore(tokens, nameAt):
    return ""
  var k = nameAt - 1
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    dec k
  var parts: seq[string] = @[]
  var depth = 0
  while k >= 0:
    let text = tokens[k].text
    if text == ")" or text == "]":
      inc depth
    elif text == "(" or text == "[":
      if depth == 0:
        break
      dec depth
    elif depth == 0 and text in [";", "{", "}", ","]:
      break
    elif depth == 0 and text in ["const", "volatile", "restrict", "static", "extern",
                                "register", "auto", "inline", "typedef"]:
      discard
    elif depth == 0 and text == "void":
      return "void"
    elif depth == 0 and (text in declWords or text in ["struct", "union", "enum",
        "signed", "unsigned", "float", "double"]):
      parts.add(text)
    elif depth == 0 and tokens[k].kind == tkIdent and not isKeyword(text):
      if k > 0 and tokens[k - 1].text in ["struct", "union", "enum"]:
        parts.add(text)
      else:
        return ""
    dec k
  var key = ""
  for n in countdown(parts.high, 0):
    if key.len > 0:
      key.add(' ')
    key.add(parts[n])
  key

proc castPointeeKey(tokens: seq[Tok], openAt, closeAt: int): string =
  var parts: seq[string] = @[]
  var stars = 0
  var k = openAt + 1
  while k < closeAt:
    let text = tokens[k].text
    if text == "*":
      inc stars
    elif text in ["const", "volatile", "restrict"] or tokens[k].kind == tkPp:
      discard
    elif text == "void" and stars == 0:
      return "void"
    elif text in ["struct", "union", "enum"] or text in declWords or
        text in ["signed", "unsigned", "float", "double"]:
      if stars == 0:
        parts.add(text)
    elif tokens[k].kind == tkIdent and not isKeyword(text):
      let prev = prevSig(tokens, k - 1)
      if prev >= 0 and tokens[prev].text in ["struct", "union", "enum"] and stars == 0:
        parts.add(text)
      else:
        return ""
    elif tokens[k].kind != tkPp:
      return ""
    inc k
  if stars == 0 or parts.len == 0:
    return ""
  var key = ""
  for part in parts:
    if key.len > 0:
      key.add(' ')
    key.add(part)
  key

proc citeObjPtr(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 11.3. A cast between pointers to different object types.
  ## Qualifiers are ignored. `void *`, a typedef, a call, and a member stay quiet.
  var kind = initTable[string, string]()
  var muddy = initHashSet[string]()
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text) and
        starBefore(tokens, i) and
        not (i + 1 < tokens.len and tokens[i + 1].text == "("):
      let key = pointeeKey(tokens, i)
      if key.len > 0 and key != "void":
        let name = tokens[i].text
        if name in kind and kind[name] != key:
          muddy.incl(name)
        else:
          kind[name] = key
    inc i
  i = 0
  while i < tokens.len:
    if tokens[i].text == "(" and opensCast(tokens, i):
      let close = matchDelim(tokens, i, "(", ")")
      if close > i and close + 1 < tokens.len and not operandMember(tokens, close + 1):
        let dest = castPointeeKey(tokens, i, close)
        if dest.len > 0 and dest != "void" and tokens[close + 1].kind == tkIdent and
            not isKeyword(tokens[close + 1].text):
          let name = tokens[close + 1].text
          if name in kind and name notin muddy and kind[name] != dest:
            findings.add(path, tokens[i].line, "11.3",
              "cast between pointers to different objects", true)
    inc i

proc floatNum(text: string): bool =
  ## A floating literal. A hex integer is not one.
  if text.len > 1 and text[0] == '0' and text[1] in {'x', 'X'}:
    return '.' in text
  for c in text:
    if c in {'.', 'e', 'E', 'f', 'F'}:
      return true
  false

proc citeFloatPtr(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 11.7. A cast between a pointer to an object and float or
  ## double. A pointer to void, an integer, a typedef, a call, and a member
  ## stay quiet.
  var ptrs = initTable[string, string]()
  var muddy = initHashSet[string]()
  var floats = initHashSet[string]()
  var fns = initHashSet[string]()
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text):
      let name = tokens[i].text
      if i + 1 < tokens.len and tokens[i + 1].text == "(":
        let close = matchDelim(tokens, i + 1, "(", ")")
        if close >= 0:
          let tail = declaratorTail(tokens, close)
          if tail == "{" or tail == "knr" or (tail in [";", ","] and hasSpecifier(tokens, i)):
            fns.incl(name)
      elif starBefore(tokens, i):
        let key = pointeeKey(tokens, i)
        if key.len > 0 and key != "void":
          if name in ptrs and ptrs[name] != key:
            muddy.incl(name)
          else:
            ptrs[name] = key
      elif objectDecl(tokens, i) or laterDeclarator(tokens, i) or fileObject(tokens, i):
        var k = i - 1
        var depth = 0
        var saw = false
        var other = false
        while k >= 0 and not other:
          let text = tokens[k].text
          if text == ")" or text == "]":
            inc depth
          elif text == "(" or text == "[":
            if depth == 0:
              break
            dec depth
          elif depth == 0 and text in [";", "{", "}", ","]:
            break
          elif depth == 0 and text in ["float", "double"]:
            saw = true
          elif depth == 0 and text in ["const", "volatile", "restrict", "static", "extern",
                                      "register", "auto", "inline"]:
            discard
          elif depth == 0 and tokens[k].kind != tkPp:
            other = true
          dec k
        if saw and not other:
          floats.incl(name)
    inc i
  i = 0
  while i < tokens.len:
    if tokens[i].text == "(" and opensCast(tokens, i):
      let close = matchDelim(tokens, i, "(", ")")
      if close > i and close + 1 < tokens.len and not operandMember(tokens, close + 1):
        var stars = 0
        var flt = false
        var bad = false
        var k = i + 1
        while k < close and not bad:
          let text = tokens[k].text
          if text == "*":
            inc stars
          elif text in ["float", "double"]:
            flt = true
          elif text in ["const", "volatile", "restrict"] or tokens[k].kind == tkPp:
            discard
          else:
            bad = true
          inc k
        let toFloat = not bad and flt and stars == 0
        let dest = castPointeeKey(tokens, i, close)
        let toPtr = dest.len > 0 and dest != "void"
        let op = close + 1
        let opText = tokens[op].text
        var hit = false
        if opText == "&" and not (op + 1 < tokens.len and tokens[op + 1].text == "&"):
          let named = op + 1 < tokens.len and tokens[op + 1].kind == tkIdent and
              tokens[op + 1].text in fns
          hit = toFloat and not named
        elif tokens[op].kind == tkNum and floatNum(opText):
          hit = toPtr
        elif tokens[op].kind == tkIdent and not isKeyword(opText):
          if toFloat and opText in ptrs and opText notin muddy:
            hit = true
          elif toPtr and opText in floats:
            hit = true
        if hit:
          findings.add(path, tokens[i].line, "11.7",
            "cast between a pointer and a floating type", true)
    inc i

proc bracketOpen(tokens: seq[Tok], closeAt: int): int =
  result = -1
  var depth = 0
  for i in countdown(closeAt, 0):
    if tokens[i].text == "]":
      inc depth
    elif tokens[i].text == "[":
      dec depth
      if depth == 0:
        return i

proc memberBase(tokens: seq[Tok], nameAt: int): int =
  ## The object in `obj.member`, `obj.mid.member`, `base->member`, or
  ## `base[i].member`. A third member stays unseen. More than five
  ## subscripts stay unseen. -1 when `nameAt` is already the object.
  result = -1
  var at = nameAt
  var hops = 0
  while hops < 2:
    var base = -1
    if at >= 2 and tokens[at - 1].text == ".":
      base = at - 2
    elif at >= 3 and tokens[at - 1].text == ">" and tokens[at - 2].text == "-":
      base = at - 3
    else:
      break
    if base >= 0 and tokens[base].text == "]":
      var groups = 0
      while groups < 5 and base >= 0 and tokens[base].text == "]":
        let openB = bracketOpen(tokens, base)
        if openB <= 0:
          return
        base = openB - 1
        inc groups
      if base >= 0 and tokens[base].text == "]":
        return
    if base >= 0 and tokens[base].kind == tkIdent and not isKeyword(tokens[base].text):
      result = base
      at = base
      inc hops
    else:
      break

proc unaryAddress(tokens: seq[Tok], nameAt: int): bool =
  ## `&name` where the `&` is unary. `m & name` is bitwise and stays quiet.
  ## A single `+` or `-` before that `&` is unary too: `1 + &obj.member`.
  ## `++` and `--` glued to `&` stay quiet. Those tokens are also `a++ & name`.
  result = false
  if nameAt <= 0 or tokens[nameAt - 1].text != "&":
    return
  var amps = 0
  var k = nameAt - 1
  while k >= 0 and tokens[k].text == "&":
    inc amps
    dec k
  if amps mod 2 == 0:
    return
  if k < 0:
    return true
  let text = tokens[k].text
  if text == "+" or text == "-":
    if k > 0 and tokens[k - 1].text == text:
      return false
    return true
  result = text in ["=", ",", ";", "{", "}", "(", "?", ":"] or text == "return"

proc addressBody(tokens: seq[Tok], openAt, closeAt: int): bool =
  ## Inside `&(...)`: a name, up to five subscripts, and one member.
  ## Up to five subscripts may follow that member. One further member
  ## is the same address. A third member stays quiet. A sixth subscript
  ## stays quiet. A call stays quiet.
  result = false
  var lo = openAt + 1
  var hi = closeAt
  while lo < hi and tokens[lo].text == "(":
    let c = matchDelim(tokens, lo, "(", ")")
    if c < 0 or c != hi - 1:
      return
    hi = c
    inc lo
  if lo >= hi or tokens[lo].kind != tkIdent or isKeyword(tokens[lo].text):
    return
  inc lo
  var groups = 0
  while groups < 5 and lo < hi and tokens[lo].text == "[":
    let c = matchDelim(tokens, lo, "[", "]")
    if c < 0 or c >= hi:
      return
    lo = c + 1
    inc groups
  if lo < hi and tokens[lo].text == "]":
    return
  if lo < hi and tokens[lo].text == ".":
    inc lo
  elif lo + 1 < hi and tokens[lo].text == "-" and tokens[lo + 1].text == ">":
    lo = lo + 2
  elif lo == hi:
    return true
  else:
    return
  if lo >= hi or tokens[lo].kind != tkIdent or isKeyword(tokens[lo].text):
    return
  inc lo
  var after = 0
  while after < 5 and lo < hi and tokens[lo].text == "[":
    let c = matchDelim(tokens, lo, "[", "]")
    if c < 0 or c >= hi:
      return
    lo = c + 1
    inc after
  if lo < hi and tokens[lo].text == "[":
    return
  if lo < hi and tokens[lo].text == ".":
    inc lo
  elif lo + 1 < hi and tokens[lo].text == "-" and tokens[lo + 1].text == ">":
    lo = lo + 2
  else:
    return lo == hi
  if lo >= hi or tokens[lo].kind != tkIdent or isKeyword(tokens[lo].text):
    return
  inc lo
  var more = 0
  while more < 5 and lo < hi and tokens[lo].text == "[":
    let c = matchDelim(tokens, lo, "[", "]")
    if c < 0 or c >= hi:
      return
    lo = c + 1
    inc more
  if lo < hi and tokens[lo].text == "[":
    return
  result = lo == hi

proc matchingOpen(tokens: seq[Tok], closeAt: int): int

proc parenAddress(tokens: seq[Tok], at: int): bool =
  ## `&(name)` or `&(obj.member)` when `at` is the closing `)`.
  ## `m & (name)` is bitwise and stays quiet. A single `+` or `-`
  ## before that `&` is unary too. `++` and `--` glued to `&` stay quiet.
  result = false
  if at < 0 or at >= tokens.len or tokens[at].text != ")":
    return
  let openAt = matchingOpen(tokens, at)
  if openAt <= 0 or tokens[openAt - 1].text != "&":
    return
  var amps = 0
  var k = openAt - 1
  while k >= 0 and tokens[k].text == "&":
    inc amps
    dec k
  if amps mod 2 == 0:
    return
  if k >= 0:
    let text = tokens[k].text
    if text == "+" or text == "-":
      if k > 0 and tokens[k - 1].text == text:
        return false
    elif text notin ["=", ",", ";", "{", "}", "(", "?", ":"] and text != "return":
      return
  result = addressBody(tokens, openAt, at)

proc addressHead(tokens: seq[Tok], at: int): bool =
  ## The right operand starts with a unary `&` and a name, or `&(...)`.
  ## `&&` is not an address. `&name(` is a call. A member or a subscript
  ## after the name is still that address.
  result = false
  if at < 0 or at >= tokens.len or tokens[at].text != "&":
    return
  var k = at
  var amps = 0
  while k < tokens.len and tokens[k].text == "&":
    inc amps
    inc k
  if amps mod 2 == 0 or k >= tokens.len:
    return
  if tokens[k].text == "(":
    let close = matchDelim(tokens, k, "(", ")")
    if close < 0:
      return
    return addressBody(tokens, k, close)
  if tokens[k].kind != tkIdent or isKeyword(tokens[k].text):
    return
  if k + 1 < tokens.len and tokens[k + 1].text == "(":
    return
  result = true

proc oddAmpersand(tokens: seq[Tok], nameAt: int): bool =
  ## `&name` is an address. `&&name` is logical and.
  if nameAt <= 0 or tokens[nameAt - 1].text != "&":
    return false
  var amps = 0
  var k = nameAt - 1
  while k >= 0 and tokens[k].text == "&":
    inc amps
    dec k
  amps mod 2 == 1

proc matchingOpen(tokens: seq[Tok], closeAt: int): int =
  result = -1
  var depth = 0
  var k = closeAt
  while k >= 0:
    if tokens[k].text == ")":
      inc depth
    elif tokens[k].text == "(":
      dec depth
      if depth == 0:
        return k
    dec k

proc nameInParens(tokens: seq[Tok], openAt, closeAt: int): int =
  ## One identifier between the parentheses, with extra parentheses allowed.
  result = -1
  var lo = openAt + 1
  var hi = closeAt
  while lo < hi and tokens[lo].text == "(":
    let c = matchDelim(tokens, lo, "(", ")")
    if c < 0 or c != hi - 1:
      return
    hi = c
    inc lo
  if lo < hi and tokens[lo].text == "&" and
      not (lo + 1 < hi and tokens[lo + 1].text == "&"):
    inc lo
    while lo < hi and tokens[lo].text == "(":
      let c = matchDelim(tokens, lo, "(", ")")
      if c < 0 or c != hi - 1:
        return
      hi = c
      inc lo
  if lo < hi and tokens[lo].kind == tkIdent and not isKeyword(tokens[lo].text) and
      lo + 1 == hi:
    result = lo

proc groupedAddress(tokens: seq[Tok], at: int): bool =
  ## `(&(name))` or `(&(obj.member))` when `at` is `(` or `)`.
  ## `(&&name)` and `(m & (name))` stay quiet.
  result = false
  if at < 0 or at >= tokens.len:
    return
  var openAt = -1
  var closeAt = -1
  if tokens[at].text == ")":
    openAt = matchingOpen(tokens, at)
    closeAt = at
  elif tokens[at].text == "(":
    closeAt = matchDelim(tokens, at, "(", ")")
    openAt = at
  if openAt < 0 or closeAt <= openAt + 1:
    return
  while closeAt > openAt + 1 and tokens[closeAt - 1].text == ")":
    let wrapped = matchingOpen(tokens, closeAt - 1)
    if wrapped != openAt + 1:
      break
    closeAt = closeAt - 1
    openAt = wrapped
  return addressHead(tokens, openAt + 1)

proc literalInParens(tokens: seq[Tok], openAt, closeAt: int): bool =
  ## One numeric literal between the parentheses, with extra parentheses allowed.
  ## A character constant stays quiet.
  var lo = openAt + 1
  var hi = closeAt
  while lo < hi and tokens[lo].text == "(":
    let c = matchDelim(tokens, lo, "(", ")")
    if c < 0 or c != hi - 1:
      return false
    hi = c
    inc lo
  lo < hi and tokens[lo].kind == tkNum and lo + 1 == hi

proc trailingSubscripts(tokens: seq[Tok], nameAt: int): int

proc memberAfter(tokens: seq[Tok], nameAt: int): int =
  ## The member in `name.member`, `name->member`, `name[i].member`, or
  ## `name[i]->member`. A subscript after the member stays with the caller.
  ## -1 when `name` is the operand.
  result = -1
  if nameAt < 0 or nameAt + 1 >= tokens.len:
    return
  var k = nameAt + 1
  if tokens[k].text == "[":
    let close = trailingSubscripts(tokens, nameAt)
    if close < 0:
      return
    k = close + 1
  if k < tokens.len and tokens[k].text == ".":
    inc k
  elif k + 1 < tokens.len and tokens[k].text == "-" and tokens[k + 1].text == ">":
    k = k + 2
  else:
    return
  if k < tokens.len and tokens[k].kind == tkIdent and not isKeyword(tokens[k].text):
    result = k

proc operandName(tokens: seq[Tok], at: int): int =
  ## The name at `at`, or the one name inside parentheses there. A star
  ## before that name or those parentheses is a dereference.
  result = -1
  if at < 0 or at >= tokens.len:
    return
  if tokens[at].kind == tkIdent and not isKeyword(tokens[at].text):
    if at > 0 and tokens[at - 1].text == "*":
      return
    return at
  var openAt = -1
  var closeAt = -1
  if tokens[at].text == ")":
    openAt = matchingOpen(tokens, at)
    closeAt = at
  elif tokens[at].text == "(":
    closeAt = matchDelim(tokens, at, "(", ")")
    openAt = at
  if openAt < 0 or closeAt < 0:
    return
  if openAt > 0 and tokens[openAt - 1].text == "*":
    return
  if openAt > 0 and tokens[openAt - 1].kind == tkIdent and
      (not isKeyword(tokens[openAt - 1].text) or tokens[openAt - 1].text == "sizeof"):
    return
  result = nameInParens(tokens, openAt, closeAt)

proc subscriptAddress(tokens: seq[Tok], closeAt: int): bool =
  ## `&name[i]` or `&obj.member[i]`, up to five subscripts. The operand
  ## ends at `]`. `m & name[i]` stays quiet. A sixth subscript stays quiet.
  result = false
  if closeAt < 0 or closeAt >= tokens.len or tokens[closeAt].text != "]":
    return
  var at = closeAt
  var groups = 0
  while groups < 5 and at >= 0 and tokens[at].text == "]":
    let openB = bracketOpen(tokens, at)
    if openB <= 0:
      return
    at = openB - 1
    inc groups
  if at < 0 or tokens[at].text == "]":
    return
  if tokens[at].kind != tkIdent or isKeyword(tokens[at].text):
    return
  if unaryAddress(tokens, at):
    return true
  let base = memberBase(tokens, at)
  result = base >= 0 and unaryAddress(tokens, base)

proc operandAddress(tokens: seq[Tok], at: int): bool =
  ## A unary address used as this operand. `m & name` stays quiet.
  result = false
  if at < 0 or at >= tokens.len:
    return
  if tokens[at].text == "]":
    return subscriptAddress(tokens, at)
  if tokens[at].text == "&":
    return addressHead(tokens, at)
  if tokens[at].text in ["(", ")"]:
    if groupedAddress(tokens, at):
      return true
    if tokens[at].text == ")":
      return parenAddress(tokens, at)
    return
  let ix = operandName(tokens, at)
  if ix < 0:
    return
  let base = memberBase(tokens, ix)
  result = base >= 0 and unaryAddress(tokens, base)

proc groupAddress(tokens: seq[Tok], at: int): bool =
  ## `&(name)`. One `&` immediately before the parentheses. `&&` is not it.
  ## `m & (name)` stays quiet. A single `+` or `-` before that `&` is unary.
  ## `++` and `--` glued to `&` stay quiet.
  result = false
  if at < 0 or at >= tokens.len:
    return
  var openAt = at
  if tokens[at].text == ")":
    openAt = matchingOpen(tokens, at)
  elif tokens[at].text != "(":
    return
  if openAt < 0 or not oddAmpersand(tokens, openAt):
    return
  var k = openAt - 1
  while k >= 0 and tokens[k].text == "&":
    dec k
  if k < 0:
    return true
  let text = tokens[k].text
  if text == "+" or text == "-":
    if k > 0 and tokens[k - 1].text == text:
      return false
    return true
  result = text in ["=", ",", ";", "{", "}", "(", "?", ":"] or text == "return"

proc pointerLevels(tokens: seq[Tok], nameAt: int): int =
  ## Stars in `int **name` or `struct tag **name`. An array declarator is
  ## not this count. -1 when this occurrence is not that declarator.
  result = -1
  if nameAt < 0 or nameAt >= tokens.len:
    return
  if nameAt + 1 < tokens.len and tokens[nameAt + 1].text in ["(", "["]:
    return
  var k = nameAt - 1
  var stars = 0
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    if tokens[k].text == "*":
      inc stars
    dec k
  if stars == 0 or k < 0:
    return
  const levelWords = ["void", "char", "short", "int", "long", "float", "double",
                      "signed", "unsigned", "_Bool", "bool", "size_t", "FILE"]
  if tokens[k].text in levelWords:
    return stars
  if tokens[k].kind == tkIdent and not isKeyword(tokens[k].text) and
      k > 0 and tokens[k - 1].text in ["struct", "union", "enum"]:
    return stars

proc arrayElemLevels(tokens: seq[Tok], nameAt: int): int =
  ## Stars in `int *name[4]`, an array of pointers. `int (*name)[4]` is not
  ## this declarator. -1 when this occurrence is not an array of pointers.
  result = -1
  if nameAt < 0 or nameAt >= tokens.len:
    return
  if nameAt + 1 >= tokens.len or tokens[nameAt + 1].text != "[":
    return
  var k = nameAt - 1
  var stars = 0
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    if tokens[k].text == "*":
      inc stars
    dec k
  if stars == 0 or k < 0:
    return
  const levelWords = ["void", "char", "short", "int", "long", "float", "double",
                      "signed", "unsigned", "_Bool", "bool", "size_t", "FILE"]
  if tokens[k].text in levelWords:
    return stars
  if tokens[k].kind == tkIdent and not isKeyword(tokens[k].text) and
      k > 0 and tokens[k - 1].text in ["struct", "union", "enum"]:
    return stars

proc boundRun(tokens: seq[Tok], bracketAt: int): int =
  ## How many `[` bounds follow, starting at this `[`.
  result = 0
  var j = bracketAt
  while j < tokens.len and tokens[j].text == "[":
    let close = matchDelim(tokens, j, "[", "]")
    if close < 0:
      return 0
    inc result
    j = close + 1

proc pointerToArray(tokens: seq[Tok], nameAt: int): int =
  ## Bounds in `int (*name)[4]` or `int (*name)[3][4]`. 0 otherwise.
  result = 0
  if nameAt + 1 >= tokens.len or tokens[nameAt + 1].text != ")":
    return
  var k = nameAt - 1
  var stars = 0
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    if tokens[k].text == "*":
      inc stars
    dec k
  if stars == 0 or k < 0 or tokens[k].text != "(":
    return
  if nameAt + 2 >= tokens.len or tokens[nameAt + 2].text != "[":
    return
  dec k
  while k >= 0 and tokens[k].text in ["const", "volatile", "restrict"]:
    dec k
  if k < 0:
    return
  const levelWords = ["void", "char", "short", "int", "long", "float", "double",
                      "signed", "unsigned", "_Bool", "bool", "size_t", "FILE"]
  let typed = tokens[k].text in levelWords or
      (tokens[k].kind == tkIdent and not isKeyword(tokens[k].text) and
      k > 0 and tokens[k - 1].text in ["struct", "union", "enum"])
  if typed:
    return boundRun(tokens, nameAt + 2)

proc arrayOfArrays(tokens: seq[Tok], nameAt: int): int =
  ## Rank of `int name[2][4]` or `int name[2][3][4]`. 0 when it is not two
  ## or more bounds, or a star sits before the name.
  result = 0
  if nameAt < 0 or nameAt + 1 >= tokens.len or tokens[nameAt + 1].text != "[":
    return
  var k = nameAt - 1
  while k >= 0 and tokens[k].text in ["const", "volatile", "restrict"]:
    dec k
  if k < 0 or tokens[k].text == "*":
    return
  const levelWords = ["void", "char", "short", "int", "long", "float", "double",
                      "signed", "unsigned", "_Bool", "bool", "size_t", "FILE"]
  let typed = tokens[k].text in levelWords or
      (tokens[k].kind == tkIdent and not isKeyword(tokens[k].text) and
      k > 0 and tokens[k - 1].text in ["struct", "union", "enum"])
  if not typed:
    return
  let rank = boundRun(tokens, nameAt + 1)
  if rank >= 2:
    return rank

proc operandBoundary(tokens: seq[Tok], at: int): bool =
  ## The operand starts at this token. A wrapping `!` or a product does not.
  if at < 0:
    return true
  let text = tokens[at].text
  text in ["=", ",", ";", "{", "}", "(", "?", ":"] or text == "return"

proc binaryAdd(tokens: seq[Tok], at: int): bool =
  ## A binary `+` or `-` before a later operand. `++`, `--`, `->`, `+=`,
  ## and `-=` are not this operator.
  result = false
  if at < 0 or at >= tokens.len:
    return
  let text = tokens[at].text
  if text notin ["+", "-"]:
    return
  if at + 1 < tokens.len and tokens[at + 1].text in ["+", "-", ">", "="]:
    return
  if at > 0 and tokens[at - 1].text in ["+", "-"]:
    return
  result = true

proc starRunBefore(tokens: seq[Tok], nameAt: int): int =
  ## Unary `*` immediately before the name. `n * name` is a product, so zero.
  result = 0
  var k = nameAt - 1
  while k >= 0 and tokens[k].text == "*":
    inc result
    dec k
  if result == 0 or k < 0:
    return
  let text = tokens[k].text
  if tokens[k].kind == tkNum or text in [")", "]"] or text == "sizeof" or
      (tokens[k].kind == tkIdent and not isKeyword(text)):
    result = 0

proc matchingBracket(tokens: seq[Tok], closeAt: int): int =
  result = -1
  var depth = 0
  var k = closeAt
  while k >= 0:
    if tokens[k].text == "]":
      inc depth
    elif tokens[k].text == "[":
      dec depth
      if depth == 0:
        return k
    dec k

proc starGroup(tokens: seq[Tok], openAt, closeAt: int): tuple[nameAt: int, stars: int] =
  ## The name and star count in `(*name)`, `(*(name))`, `*((name))`,
  ## or `((*name))`. A qualifier between the star and the name is not
  ## this group. The pointer level is not checked here.
  result = (nameAt: -1, stars: 0)
  if openAt < 0 or closeAt <= openAt:
    return
  var open = openAt
  var close = closeAt
  while close > open + 1 and tokens[open + 1].text == "(" and tokens[close - 1].text == ")":
    let inner = matchDelim(tokens, open + 1, "(", ")")
    if inner != close - 1:
      break
    open = open + 1
    close = inner
  if open + 1 >= close or tokens[open + 1].text != "*":
    return
  var j = open + 1
  var stars = 0
  while j < close and tokens[j].text == "*":
    inc stars
    inc j
  if stars == 0 or j >= close:
    return
  var found = -1
  if tokens[j].kind == tkIdent and not isKeyword(tokens[j].text) and j + 1 == close:
    found = j
  elif tokens[j].text == "(":
    let innerClose = matchDelim(tokens, j, "(", ")")
    if innerClose >= 0 and innerClose + 1 == close:
      found = nameInParens(tokens, j, innerClose)
  if found < 0:
    return
  result = (nameAt: found, stars: stars)

proc subscriptPointer(tokens: seq[Tok], closeAt, opAt: int, level: Table[string, int],
                      muddy: HashSet[string], arrayLevel: Table[string, int],
                      arrayMuddy, ptrArrayMuddy, array2Muddy: HashSet[string],
                      ptrArray, array2: Table[string, int]): int =
  ## The name when `closeAt` is the `]` of one to five subscripts that
  ## still leave a pointer. The index may be more than one token.
  ## A sixth subscript is not walked.
  result = -1
  if closeAt < 0 or closeAt >= tokens.len or tokens[closeAt].text != "]":
    return
  var at = closeAt
  var groups = 0
  var nameAt = -1
  while groups < 5 and at >= 0 and tokens[at].text == "]":
    let openB = matchingBracket(tokens, at)
    if openB < 0 or at <= openB + 1:
      break
    if openB == 0:
      break
    let prev = openB - 1
    inc groups
    if tokens[prev].kind == tkIdent and not isKeyword(tokens[prev].text):
      var stars = 0
      var s = prev - 1
      while s >= 0 and tokens[s].text == "*":
        inc stars
        dec s
      if stars > 0:
        if s >= 0:
          let text = tokens[s].text
          if tokens[s].kind == tkNum or text in [")", "]"] or text == "sizeof" or
              (tokens[s].kind == tkIdent and not isKeyword(text)):
            return
        if not (operandBoundary(tokens, s) or
            (binaryAdd(tokens, s) and tokens[s].text == "+") or s == opAt or
            (s > 0 and tokens[s].text == "=" and s - 1 == opAt)):
          return
        let starred = tokens[prev].text
        if starred in level and starred notin muddy and level[starred] > stars + groups:
          return prev
        return
      let throughMember = tokens[prev - 1].text == "." or
          (prev > 1 and tokens[prev - 1].text == ">" and tokens[prev - 2].text == "-")
      if not throughMember and not operandBoundary(tokens, prev - 1) and
          not (binaryAdd(tokens, prev - 1) and tokens[prev - 1].text == "+") and
          prev - 1 != opAt and
          not (prev > 1 and tokens[prev - 1].text == "=" and prev - 2 == opAt):
        return
      nameAt = prev
      break
    if tokens[prev].text == ")":
      let openP = matchingOpen(tokens, prev)
      if openP < 0:
        return
      var outside = 0
      var s = openP - 1
      while s >= 0 and tokens[s].text == "*":
        inc outside
        dec s
      if outside > 0:
        if s >= 0:
          let text = tokens[s].text
          if tokens[s].kind == tkNum or text in [")", "]"] or text == "sizeof" or
              (tokens[s].kind == tkIdent and not isKeyword(text)):
            return
        if not (operandBoundary(tokens, s) or
            (binaryAdd(tokens, s) and tokens[s].text == "+") or s == opAt or
            (s > 0 and tokens[s].text == "=" and s - 1 == opAt)):
          return
        let peeled = nameInParens(tokens, openP, prev)
        if peeled >= 0:
          let peeledName = tokens[peeled].text
          if peeledName in level and peeledName notin muddy and
              level[peeledName] > outside + groups:
            return peeled
          return
        let inside = starGroup(tokens, openP, prev)
        if inside.nameAt < 0:
          return
        let insideName = tokens[inside.nameAt].text
        if insideName in level and insideName notin muddy and
            level[insideName] > outside + inside.stars + groups:
          return inside.nameAt
        return
      if not (operandBoundary(tokens, openP - 1) or
          (binaryAdd(tokens, openP - 1) and tokens[openP - 1].text == "+") or
          openP - 1 == opAt or
          (openP > 1 and tokens[openP - 1].text == "=" and openP - 2 == opAt)):
        return
      let inner = nameInParens(tokens, openP, prev)
      if inner >= 0 and not (inner > 0 and tokens[inner - 1].text == "*"):
        nameAt = inner
        break
      let grouped = starGroup(tokens, openP, prev)
      if grouped.nameAt < 0:
        return
      let starred = tokens[grouped.nameAt].text
      if starred in level and starred notin muddy and
          level[starred] > grouped.stars + groups:
        return grouped.nameAt
      return
    if tokens[prev].text != "]":
      return
    at = prev
  if nameAt < 0:
    return
  let name = tokens[nameAt].text
  if groups == 1 and name in level and name notin muddy and level[name] >= 2:
    return nameAt
  if groups == 1 and name in arrayLevel and name notin arrayMuddy and arrayLevel[name] >= 1:
    return nameAt
  if groups >= 1 and name in ptrArray and name notin ptrArrayMuddy and
      groups <= ptrArray[name]:
    return nameAt
  if groups >= 1 and name in array2 and name notin array2Muddy and
      groups < array2[name]:
    return nameAt
  if groups == 2 and name in level and name notin muddy and level[name] >= 3:
    return nameAt

proc starInside(tokens: seq[Tok], openAt, closeAt: int, level: Table[string, int],
                 muddy: HashSet[string]): int =
  ## The name in `(*name)`, `(*(name))`, `*((name))`, or `((*name))`
  ## when the star still leaves a pointer. A qualifier, a subscript,
  ## and a second star that uses the last level are not this name.
  result = -1
  let grouped = starGroup(tokens, openAt, closeAt)
  if grouped.nameAt < 0:
    return
  let name = tokens[grouped.nameAt].text
  if name in level and name notin muddy and level[name] > grouped.stars:
    return grouped.nameAt

proc peeledPointer(tokens: seq[Tok], at, opAt: int, level: Table[string, int],
                   muddy: HashSet[string], arrayLevel: Table[string, int],
                   arrayMuddy, ptrArrayMuddy, array2Muddy: HashSet[string],
                   ptrArray, array2: Table[string, int]): int =
  ## The name when `at` is still a pointer: one simple subscript of a
  ## pointer to a pointer, or a unary `*` run that leaves a level.
  ## `*(name)` and `*((name))` are that run. A star inside the
  ## parentheses is that run when a level remains. One subscript after
  ## that group is the same cite when a level remains.
  result = -1
  if at < 0 or at >= tokens.len or at == opAt:
    return
  if tokens[at].text == ")":
    if at + 1 != opAt:
      return
    let openAt = matchingOpen(tokens, at)
    if openAt < 0:
      return
    let nameAt = nameInParens(tokens, openAt, at)
    var stars = 0
    var k = openAt - 1
    while k >= 0 and tokens[k].text == "*":
      inc stars
      dec k
    if stars == 0:
      if not operandBoundary(tokens, openAt - 1):
        return
      var closeAt = at
      var innerOpen = openAt
      while closeAt > innerOpen + 1 and tokens[closeAt - 1].text == ")":
        let wrapped = matchingOpen(tokens, closeAt - 1)
        if wrapped != innerOpen + 1:
          break
        closeAt = closeAt - 1
        innerOpen = wrapped
      if closeAt > 0 and tokens[closeAt - 1].text == "]":
        let inner = subscriptPointer(tokens, closeAt - 1, opAt, level, muddy, arrayLevel,
            arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2)
        if inner > innerOpen:
          return inner
      return starInside(tokens, openAt, at, level, muddy)
    if nameAt < 0:
      return
    if k >= 0:
      let text = tokens[k].text
      if tokens[k].kind == tkNum or text in [")", "]"] or text == "sizeof" or
          (tokens[k].kind == tkIdent and not isKeyword(text)):
        return
    if not operandBoundary(tokens, k):
      return
    let name = tokens[nameAt].text
    if name in level and name notin muddy and level[name] > stars:
      return nameAt
    return
  if tokens[at].text == "]":
    if at + 1 != opAt:
      return
    return subscriptPointer(tokens, at, opAt, level, muddy, arrayLevel, arrayMuddy,
        ptrArrayMuddy, array2Muddy, ptrArray, array2)
  if tokens[at].text == "(":
    let closeAt = matchDelim(tokens, at, "(", ")")
    if closeAt < 0:
      return
    let beforeParen = at - 1
    if beforeParen != opAt and not (beforeParen > 0 and tokens[beforeParen].text == "=" and
        beforeParen - 1 == opAt):
      return
    var scan = closeAt + 1
    var groups = 0
    while groups < 5 and scan < tokens.len and tokens[scan].text == "[":
      let closeB = matchDelim(tokens, scan, "[", "]")
      if closeB < 0 or closeB <= scan + 1:
        return
      inc groups
      scan = closeB + 1
    if groups == 5 and scan < tokens.len and tokens[scan].text == "[":
      return
    if scan < tokens.len and tokens[scan].text in ["(", "."]:
      return
    if scan + 1 < tokens.len and tokens[scan].text == "-" and tokens[scan + 1].text == ">":
      return
    if groups == 0:
      var innerClose = closeAt
      var innerOpen = at
      while innerClose > innerOpen + 1 and tokens[innerClose - 1].text == ")":
        let wrapped = matchingOpen(tokens, innerClose - 1)
        if wrapped != innerOpen + 1:
          break
        innerClose = innerClose - 1
        innerOpen = wrapped
      if innerClose > innerOpen and tokens[innerClose - 1].text == "]":
        let inner = subscriptPointer(tokens, innerClose - 1, opAt, level, muddy, arrayLevel,
            arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2)
        if inner > innerOpen:
          return inner
      return starInside(tokens, at, closeAt, level, muddy)
    let grouped = starGroup(tokens, at, closeAt)
    if grouped.nameAt < 0:
      return
    let groupedName = tokens[grouped.nameAt].text
    if groupedName in level and groupedName notin muddy and
        level[groupedName] > grouped.stars + groups:
      return grouped.nameAt
    return
  var nameAt = at
  if tokens[at].text == "*":
    var k = at
    var starCount = 0
    while k < tokens.len and tokens[k].text == "*":
      inc starCount
      inc k
    if k < tokens.len and tokens[k].text == "(":
      let closeAt = matchDelim(tokens, k, "(", ")")
      if closeAt < 0:
        return
      var scan = closeAt + 1
      var sub = 0
      while sub < 5 and scan < tokens.len and tokens[scan].text == "[":
        let closeB = matchDelim(tokens, scan, "[", "]")
        if closeB < 0 or closeB <= scan + 1:
          return
        inc sub
        scan = closeB + 1
      if sub == 5 and scan < tokens.len and tokens[scan].text == "[":
        return
      if scan < tokens.len and tokens[scan].text in ["(", "."]:
        return
      if scan + 1 < tokens.len and tokens[scan].text == "-" and tokens[scan + 1].text == ">":
        return
      let grouped = nameInParens(tokens, k, closeAt)
      if grouped < 0:
        let inside = starGroup(tokens, k, closeAt)
        if inside.nameAt < 0:
          return
        let beforeIn = at - 1
        if beforeIn != opAt and not (beforeIn > 0 and tokens[beforeIn].text == "=" and
            beforeIn - 1 == opAt):
          return
        let insideName = tokens[inside.nameAt].text
        if insideName in level and insideName notin muddy and
            level[insideName] > starCount + inside.stars + sub:
          return inside.nameAt
        return
      let beforeGroup = at - 1
      if beforeGroup != opAt and not (beforeGroup > 0 and tokens[beforeGroup].text == "=" and
          beforeGroup - 1 == opAt):
        return
      let groupedName = tokens[grouped].text
      if groupedName in level and groupedName notin muddy and
          level[groupedName] > starCount + sub:
        return grouped
      return
    if k >= tokens.len or tokens[k].kind != tkIdent or isKeyword(tokens[k].text):
      return
    var scan = k + 1
    var sub = 0
    while sub < 5 and scan < tokens.len and tokens[scan].text == "[":
      let closeB = matchDelim(tokens, scan, "[", "]")
      if closeB < 0 or closeB <= scan + 1:
        return
      inc sub
      scan = closeB + 1
    if sub == 5 and scan < tokens.len and tokens[scan].text == "[":
      return
    if scan < tokens.len and tokens[scan].text in ["*", "/", "%", "(", "."]:
      return
    if scan + 1 < tokens.len and tokens[scan].text == "-" and tokens[scan + 1].text == ">":
      return
    let before = at - 1
    if before != opAt and not (before > 0 and tokens[before].text == "=" and before - 1 == opAt):
      return
    if sub > 0:
      let bare = tokens[k].text
      if bare in level and bare notin muddy and level[bare] > starCount + sub:
        return k
      return
    nameAt = k
  elif tokens[at].kind != tkIdent or isKeyword(tokens[at].text) or at + 1 != opAt:
    return
  let stars = starRunBefore(tokens, nameAt)
  if stars == 0:
    return
  if tokens[at].kind == tkIdent and not operandBoundary(tokens, nameAt - stars - 1):
    return
  let name = tokens[nameAt].text
  if name in level and name notin muddy and level[name] > stars:
    return nameAt

proc trailingSubscripts(tokens: seq[Tok], nameAt: int): int =
  ## The last `]` of a subscript run that begins at the next token.
  ## The index may be more than one token. -1 when that run is absent,
  ## or when a sixth `[` follows.
  result = -1
  var j = nameAt + 1
  var groups = 0
  while groups < 5 and j < tokens.len and tokens[j].text == "[":
    let close = matchDelim(tokens, j, "[", "]")
    if close < 0 or close <= j + 1:
      return -1
    result = close
    inc groups
    j = close + 1
  if groups == 0 or (groups == 5 and j < tokens.len and tokens[j].text == "["):
    return -1

proc parenPointer(tokens: seq[Tok], at, opAt: int, ptrs, notPtr: HashSet[string],
    level: Table[string, int], levelMuddy: HashSet[string],
    arrayLevel: Table[string, int],
    arrayMuddy, ptrArrayMuddy, array2Muddy: HashSet[string],
    ptrArray, array2: Table[string, int]): bool

proc castToPointer(tokens: seq[Tok], at: int): bool

proc castGroup(tokens: seq[Tok], openAt: int): bool

proc operandYieldsPtr(tokens: seq[Tok], endAt, opAt: int,
    ptrs, notPtr: HashSet[string],
    level: Table[string, int], levelMuddy: HashSet[string],
    arrayLevel: Table[string, int],
    arrayMuddy, ptrArrayMuddy, array2Muddy: HashSet[string],
    ptrArray, array2: Table[string, int]): bool =
  ## The operand ending at `endAt` has pointer type. A unary `*` is peeled.
  ## A cast to an object pointer is a pointer. `(int)name` is not.
  ## `int - ptr` is not a pointer result; that case is decided by the caller.
  result = false
  if endAt < 0 or endAt >= tokens.len:
    return
  if tokens[endAt].text == ")":
    if parenPointer(tokens, endAt, opAt, ptrs, notPtr, level, levelMuddy,
        arrayLevel, arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2):
      return true
    if castToPointer(tokens, endAt):
      return true
    return peeledPointer(tokens, endAt, opAt, level, levelMuddy, arrayLevel, arrayMuddy,
        ptrArrayMuddy, array2Muddy, ptrArray, array2) >= 0
  if tokens[endAt].text == "(" and castGroup(tokens, endAt):
    return true
  if tokens[endAt].text == "]":
    if subscriptPointer(tokens, endAt, opAt, level, levelMuddy, arrayLevel,
        arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2) >= 0:
      return true
    return subscriptAddress(tokens, endAt)
  let ix = operandName(tokens, endAt)
  if ix >= 0:
    let mem = memberAfter(tokens, ix)
    if mem >= 0:
      if mem + 1 < tokens.len and tokens[mem + 1].text == "[":
        let close = trailingSubscripts(tokens, mem)
        let tail = close + 1
        let member = close >= 0 and tail + 1 < tokens.len and
            tokens[tail].text == "-" and tokens[tail + 1].text == ">"
        if close >= 0 and not member and
            (tail >= tokens.len or tokens[tail].text notin [".", "("]):
          return subscriptPointer(tokens, close, opAt, level, levelMuddy, arrayLevel,
              arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2) >= 0
        return
      return tokens[mem].text in ptrs and tokens[mem].text notin notPtr and
          (mem + 1 >= tokens.len or tokens[mem + 1].text notin ["(", "."])
  if ix >= 0 and ix + 1 < tokens.len and tokens[ix + 1].text == "[":
    let close = trailingSubscripts(tokens, ix)
    let tail = close + 1
    let member = close >= 0 and tail + 1 < tokens.len and
        tokens[tail].text == "-" and tokens[tail + 1].text == ">"
    if close >= 0 and not member and
        (tail >= tokens.len or tokens[tail].text notin [".", "("]):
      return subscriptPointer(tokens, close, opAt, level, levelMuddy, arrayLevel,
          arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2) >= 0
    return
  if ix >= 0 and tokens[ix].text in ptrs and tokens[ix].text notin notPtr and
      (ix + 1 >= tokens.len or tokens[ix + 1].text notin ["(", "."]):
    return true
  if ix >= 0 and (oddAmpersand(tokens, ix) or groupAddress(tokens, endAt)):
    return true
  if ix >= 0:
    let base = memberBase(tokens, ix)
    if base >= 0 and unaryAddress(tokens, base):
      return true
  if peeledPointer(tokens, endAt, opAt, level, levelMuddy, arrayLevel, arrayMuddy,
      ptrArrayMuddy, array2Muddy, ptrArray, array2) >= 0:
    return true
  return castToPointer(tokens, endAt)

proc knownNonPtr(tokens: seq[Tok], endAt: int, ptrs, notPtr: HashSet[string]): bool =
  ## A literal, or a name this file declares and that is not a pointer.
  result = false
  if endAt < 0 or endAt >= tokens.len:
    return
  if tokens[endAt].kind == tkNum:
    return true
  let ix = operandName(tokens, endAt)
  return ix >= 0 and tokens[ix].text notin ptrs and tokens[ix].text in notPtr

proc prevAddPointer(tokens: seq[Tok], opAt: int, ptrs, notPtr: HashSet[string],
    level: Table[string, int], levelMuddy: HashSet[string],
    arrayLevel: Table[string, int],
    arrayMuddy, ptrArrayMuddy, array2Muddy: HashSet[string],
    ptrArray, array2: Table[string, int], hops: int = 0): bool =
  ## The operator at `opAt` has a pointer on its left from an earlier
  ## `+` or `-`. Three earlier operators count, and one more before that.
  ## `p + 1 + 1 + 1 + 1 + 1` does. The last operator of
  ## `p + 1 + 1 + 1 + 1 + 1 + 1` does not. `1 - p` does not. `ip - iq - 1`
  ## through `ip - iq - 1 - 1 - 1 - 1` do not: a name that is
  ## the right operand of an earlier `+` or `-` is not the left operand.
  result = false
  let mid = opAt - 1
  if mid <= 0:
    return
  let midText = tokens[mid].text
  let midOk = tokens[mid].kind == tkNum or midText == "]" or
      (tokens[mid].kind == tkIdent and not isKeyword(midText))
  if not midOk:
    return
  let prev = mid - 1
  if prev <= 0 or tokens[prev].text notin ["+", "-"]:
    return
  if tokens[prev + 1].text in ["+", "-", ">", "="]:
    return
  let src = prev - 1
  let srcChained = src > 0 and tokens[src - 1].text in ["+", "-"] and
      not (tokens[src].text in ["+", "-", ">", "="]) and
      not (src > 1 and tokens[src - 2].text in ["+", "-"])
  let srcPtr = not srcChained and operandYieldsPtr(tokens, src, prev, ptrs, notPtr,
      level, levelMuddy, arrayLevel, arrayMuddy, ptrArrayMuddy, array2Muddy,
      ptrArray, array2)
  let midNon = knownNonPtr(tokens, mid, ptrs, notPtr)
  var here = false
  if tokens[prev].text == "-":
    here = srcPtr and midNon
  else:
    let midPtr = operandYieldsPtr(tokens, mid, prev, ptrs, notPtr, level, levelMuddy,
        arrayLevel, arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2)
    let srcNon = knownNonPtr(tokens, src, ptrs, notPtr)
    here = (srcPtr and midNon) or (midPtr and srcNon)
  if here:
    return true
  if hops >= 3 or not midNon:
    return
  return prevAddPointer(tokens, prev, ptrs, notPtr, level, levelMuddy, arrayLevel,
      arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2, hops + 1)

proc groupedPointer(tokens: seq[Tok], openAt: int, ptrs, notPtr: HashSet[string],
    level: Table[string, int], levelMuddy: HashSet[string],
    arrayLevel: Table[string, int],
    arrayMuddy, ptrArrayMuddy, array2Muddy: HashSet[string],
    ptrArray, array2: Table[string, int]): bool =
  ## `(name)`, `((name))`, `(name[index])`, or `(&name.member)` yields a
  ## pointer. A `*` or
  ## `)` before the `(`, or a `(` that does not wrap the whole inside,
  ## stays quiet. That keeps `*(p)`, `(int)(p)`, and `((int)p)` quiet.
  result = false
  if openAt < 0 or openAt >= tokens.len or tokens[openAt].text != "(":
    return
  if openAt > 0 and tokens[openAt - 1].text in ["*", ")"]:
    return
  var closeAt = matchDelim(tokens, openAt, "(", ")")
  var open = openAt
  if closeAt < 0 or closeAt <= open + 1:
    return
  while closeAt > open + 1 and tokens[closeAt - 1].text == ")":
    let wrapped = matchingOpen(tokens, closeAt - 1)
    if wrapped != open + 1:
      break
    closeAt = closeAt - 1
    open = wrapped
  if addressHead(tokens, open + 1):
    return true
  var k = open + 1
  while k < closeAt:
    if tokens[k].text == "(":
      return
    inc k
  return operandYieldsPtr(tokens, closeAt - 1, open, ptrs, notPtr, level, levelMuddy,
      arrayLevel, arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2)

proc parenPointer(tokens: seq[Tok], at, opAt: int, ptrs, notPtr: HashSet[string],
    level: Table[string, int], levelMuddy: HashSet[string],
    arrayLevel: Table[string, int],
    arrayMuddy, ptrArrayMuddy, array2Muddy: HashSet[string],
    ptrArray, array2: Table[string, int]): bool =
  ## `(p + 1)` or `(1 + p)` as a whole operand. Extra wrapping parentheses
  ## are the same. Four earlier `+` or `-` operators count. Five inside
  ## the parentheses count when the earlier result is still a pointer.
  ## A sixth does not. `1 - p` is not a pointer result. `->` is not an
  ## operator, so `(box->mp) + 1` is the member. `(box->n) + 1` stays quiet.
  ## `(box->mp + 1) + 1` cites the inner addition and the outer sum.
  ## A subscript on
  ## either side counts while a level remains. A call and sizeof are not.
  result = false
  if at < 0 or at >= tokens.len:
    return
  var openAt = -1
  var closeAt = -1
  if tokens[at].text == ")":
    openAt = matchingOpen(tokens, at)
    closeAt = at
  elif tokens[at].text == "(":
    closeAt = matchDelim(tokens, at, "(", ")")
    openAt = at
  let beforeOp = openAt > 0 and (openAt - 1 == opAt or
      (tokens[openAt - 1].text == "=" and openAt - 2 == opAt))
  if openAt < 0 or closeAt < 0 or
      not (beforeOp or operandBoundary(tokens, openAt - 1)):
    return
  while closeAt > openAt + 1 and tokens[closeAt - 1].text == ")":
    let wrapped = matchingOpen(tokens, closeAt - 1)
    if wrapped != openAt + 1:
      break
    closeAt = closeAt - 1
    openAt = wrapped
  var count = 0
  var lastOp = -1
  var depth = 0
  var j = openAt + 1
  while j < closeAt:
    let text = tokens[j].text
    if text == "(" or text == "[":
      inc depth
    elif text == ")" or text == "]":
      if depth == 0:
        return
      dec depth
    elif depth == 0 and text in ["+", "-"]:
      if j + 1 < closeAt and tokens[j + 1].text in ["+", "-", ">", "="]:
        if text == "-" and tokens[j + 1].text == ">":
          j = j + 2
          continue
        return
      inc count
      if count > 5:
        return
      lastOp = j
    inc j
  if count == 0:
    if groupedPointer(tokens, openAt, ptrs, notPtr, level, levelMuddy, arrayLevel,
        arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2):
      return true
    return castGroup(tokens, openAt)
  if lastOp < 0:
    return
  proc sideYield(endAt: int): bool =
    operandYieldsPtr(tokens, endAt, lastOp, ptrs, notPtr, level, levelMuddy,
        arrayLevel, arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2)
  let leftEnd = lastOp - 1
  let rightEnd = closeAt - 1
  let leftNon = knownNonPtr(tokens, leftEnd, ptrs, notPtr)
  let rightNon = knownNonPtr(tokens, rightEnd, ptrs, notPtr)
  let lastYield = if tokens[lastOp].text == "-": sideYield(leftEnd) and rightNon
      else: (sideYield(leftEnd) and rightNon) or (sideYield(rightEnd) and leftNon)
  let rightPtr = tokens[lastOp].text == "+" and (
      operandYieldsPtr(tokens, lastOp + 1, lastOp, ptrs, notPtr, level, levelMuddy,
          arrayLevel, arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2) or
      (knownNonPtr(tokens, lastOp - 1, ptrs, notPtr) and
          groupedPointer(tokens, lastOp + 1, ptrs, notPtr, level, levelMuddy,
              arrayLevel, arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2)))
  if count >= 3 and count <= 5:
    if prevAddPointer(tokens, lastOp, ptrs, notPtr, level, levelMuddy, arrayLevel,
        arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2):
      return true
    if lastYield:
      return true
    return knownNonPtr(tokens, lastOp - 1, ptrs, notPtr) and rightPtr
  if count == 2:
    if prevAddPointer(tokens, lastOp, ptrs, notPtr, level, levelMuddy, arrayLevel,
        arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2):
      return true
    if lastYield:
      return true
    return rightPtr
  if operandYieldsPtr(tokens, lastOp - 1, lastOp, ptrs, notPtr, level, levelMuddy,
      arrayLevel, arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2):
    return true
  if lastYield:
    return true
  return rightPtr

proc pointerToArrayCast(tokens: seq[Tok], openAt, closeAt: int): bool =
  ## `(int (*)[4])`, `(int (* const)[4])`, `(int (*)[4 + 1])`, or `(int (*)[])`
  ## inside the cast parentheses. A function pointer stays quiet.
  const castWords = [
    "void", "char", "short", "int", "long", "float", "double", "signed",
    "unsigned", "struct", "enum", "union", "const", "volatile", "_Bool",
    "bool", "restrict",
  ]
  result = false
  if functionPointerType(tokens, openAt, closeAt):
    return
  var i = openAt + 1
  while i < closeAt:
    if tokens[i].text == "(":
      var k = i + 1
      while k < closeAt and tokens[k].text in ["const", "volatile", "restrict"]:
        inc k
      var stars = 0
      while k < closeAt and tokens[k].text in ["*", "const", "volatile", "restrict"]:
        if tokens[k].text == "*":
          inc stars
        inc k
      if stars == 0 or k >= closeAt or tokens[k].text != ")":
        return
      var j = k + 1
      var bounds = 0
      while j < closeAt and tokens[j].text == "[":
        let br = matchDelim(tokens, j, "[", "]")
        if br < 0 or br >= closeAt:
          return
        j = br + 1
        inc bounds
      if bounds == 0 or j != closeAt:
        return
      var p = openAt + 1
      if p >= i:
        return
      while p < i:
        let text = tokens[p].text
        if text in castWords:
          discard
        elif tokens[p].kind == tkIdent and not isKeyword(text) and
            tokens[p - 1].text in ["struct", "union", "enum"]:
          discard
        else:
          return
        inc p
      return true
    inc i

proc pointerCastType(tokens: seq[Tok], openAt, closeAt: int): bool =
  ## `(int *)`, `(int * const)`, `(struct tag *)`, or `(int (*)[4])`.
  ## `(*p - '0')` is an expression. A typedef stays quiet.
  const castWords = [
    "void", "char", "short", "int", "long", "float", "double", "signed",
    "unsigned", "struct", "enum", "union", "const", "volatile", "_Bool",
    "bool", "restrict",
  ]
  result = false
  if closeAt <= openAt or functionPointerType(tokens, openAt, closeAt):
    return
  if pointerToArrayCast(tokens, openAt, closeAt):
    return true
  var saw = false
  var j = openAt + 1
  while j < closeAt:
    let text = tokens[j].text
    if text == "*":
      var n = j + 1
      while n < closeAt and tokens[n].text in ["const", "volatile", "restrict"]:
        inc n
      if n < closeAt and tokens[n].text notin ["*", ")"]:
        return
      saw = true
    elif text in castWords:
      discard
    elif tokens[j].kind == tkIdent and not isKeyword(text) and
        tokens[j - 1].text in ["struct", "union", "enum"]:
      discard
    else:
      return
    inc j
  result = saw

proc castGroup(tokens: seq[Tok], openAt: int): bool =
  ## `((int *)m)`, `((int *)1)`, or `((int *)(m))` as a whole operand.
  ## `((int)m)`, `((int)1)`, and `((*p))` stay quiet. A character constant stays quiet.
  result = false
  if openAt < 0 or openAt >= tokens.len or tokens[openAt].text != "(":
    return
  if openAt > 0 and tokens[openAt - 1].text in ["*", ")"]:
    return
  var closeAt = matchDelim(tokens, openAt, "(", ")")
  var open = openAt
  if closeAt < 0 or closeAt <= open + 1:
    return
  while closeAt > open + 1 and tokens[closeAt - 1].text == ")":
    let wrapped = matchingOpen(tokens, closeAt - 1)
    if wrapped != open + 1:
      break
    closeAt = closeAt - 1
    open = wrapped
  if open + 1 >= closeAt or tokens[open + 1].text != "(":
    return
  let castOpen = open + 1
  if not opensCast(tokens, castOpen):
    return
  let castClose = matchDelim(tokens, castOpen, "(", ")")
  if castClose < 0 or castClose >= closeAt or
      not pointerCastType(tokens, castOpen, castClose):
    return
  let rest = castClose + 1
  if rest >= closeAt:
    return
  if rest + 1 == closeAt and (tokens[rest].kind == tkNum or
      (tokens[rest].kind == tkIdent and not isKeyword(tokens[rest].text))):
    return true
  if tokens[rest].text == "(":
    let inner = matchDelim(tokens, rest, "(", ")")
    if inner == closeAt - 1 and (nameInParens(tokens, rest, inner) >= 0 or
        literalInParens(tokens, rest, inner)):
      return true

proc castToPointer(tokens: seq[Tok], at: int): bool =
  ## The operand touching `at` is a cast to an object pointer.
  ## `(int)name`, a function-pointer cast, and `(*p - '0')` stay quiet.
  result = false
  if at < 0 or at >= tokens.len:
    return
  if tokens[at].text == "(" and opensCast(tokens, at):
    let castClose = matchDelim(tokens, at, "(", ")")
    if castClose > at and pointerCastType(tokens, at, castClose):
      return true
    return
  var start = at
  if tokens[at].text == ")":
    let openAt = matchingOpen(tokens, at)
    if openAt < 0:
      return
    start = openAt
  elif tokens[at].kind != tkIdent and tokens[at].kind != tkNum:
    return
  if start <= 0 or tokens[start - 1].text != ")":
    return
  let castOpen = matchingOpen(tokens, start - 1)
  if castOpen < 0 or not opensCast(tokens, castOpen):
    return
  if pointerCastType(tokens, castOpen, start - 1):
    return true

proc citePtrArith(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 18.4. `+`, `-`, `+=`, or `-=` on a pointer. `++`, `--`,
  ## and `->` stay quiet. Two pointers subtracted stay quiet. A name declared
  ## as both a pointer and another object stays quiet. `&&` is not an address.
  ## An array declarator decays to a pointer. Parentheses around one name
  ## are that name. `&(name)`, `(&name)`, and `(&(name))` are addresses.
  ## One subscript of a
  ## pointer to a pointer, and a unary `*` that still leaves a pointer, are
  ## the same cite. One subscript of an array of pointers is that element.
  ## A unary `*` before parentheses around one name is that dereference,
  ## on either side of `+`. `1 + *(name)` and `1 + *((name))` are cited
  ## when a level remains. `1 + (*name)`, `1 + (*(name))`, `(*name) + 1`,
  ## and `(*name) + 1 + 1` are cited when a level remains. `(*deep)[0] + 1`
  ## and `1 + (*deep)[0]` are cited when a level remains. `(*citePp)[0] + 1`,
  ## `1 + (*citePp)[0]`, and a second subscript stay quiet. `1 + (*citeP)`
  ## and `1 + (**citePp)` stay quiet. A qualifier between the star and the
  ## name stays quiet. `*(deep)[0] + 1`, `1 + *(deep)[0]`, `*deep[0] + 1`,
  ## and `1 + *deep[0]` are cited when a level remains. `*(citePp)[0] + 1`,
  ## `*citePp[0] + 1`, a second subscript, and `n * (citePp)[0] + 1` stay quiet.
  ## `*(*deeper)[0] + 1` and `1 + *(*deeper)[0]` are cited when `deeper` is
  ## `int ****`. `*(*deep)[0] + 1` and `*(*citePp)[0] + 1` stay quiet.
  ## `1 + (citePp[0])`, `1 + ((citePp)[0])`, and `1 + ((*deep)[0])` are
  ## cited. `1 + (citeP[0])` and `1 + ((*citePp)[0])` stay quiet.
  ## `(*deep)[0] + 1 + 1`, `1 + (*deep)[0] + 1`, and `1 + citePp[0] + 1`
  ## cite both additions. `(*citePp)[0] + 1 + 1` and `1 + citeP[0] + 1`
  ## stay quiet. `citePp[0] += 1` and `citePp[0] - 1` are cited.
  ## `citePp[0] - 1 - 1` cites both subtractions. `1 - citePp[0] - 1`
  ## cites the first. `citeP[0] - 1` stays quiet.
  ## `p + 1 - 1`, `p - 1 + 1`, and `1 + p - 1` cite both operators.
  ## `1 - p + 1` cites the subtraction. `m + 1 - 1` stays quiet.
  ## `*deep[0] + 1 - 1` and `*(deep)[0] + 1 - 1` cite both operators.
  ## `1 - *deep[0] + 1` cites the subtraction. `*deep[0][0] + 1 - 1`
  ## and `*citePp[0] + 1 - 1` stay quiet.
  ## `*(*deeper)[0] + 1 - 1` cites both when `deeper` is `int ****`.
  ## `1 - *(*deeper)[0] + 1` cites the subtraction.
  ## `*(*deep)[0] + 1 - 1` stays quiet.
  ## `(*deep[0] + 1) - 1` cites the inner addition and the outer
  ## subtraction. `(1 - *deep[0]) + 1` cites the subtraction.
  ## `(*citePp[0] + 1) - 1` stays quiet.
  ## `(*deep[0] + 1 + 1) - 1` cites both inner additions and the outer
  ## subtraction. `(1 - *deep[0] + 1) - 1` cites the subtraction.
  ## `((*deep[0] + 1)) - 1` cites the inner addition and the outer
  ## subtraction. `(*citePp[0] + 1 + 1) - 1` stays quiet.
  ## `(1 + *deep[0] + 1) - 1` cites both inner operators and the outer
  ## subtraction. `(1 + *citePp[0] + 1) - 1` stays quiet.
  ## `(1 + 1 + *deep[0] + 1) - 1` cites the two pointer additions and
  ## the outer subtraction. `(1 + 1 + *citePp[0] + 1) - 1` stays quiet.
  ## `(1 + 1 + 1 + *deep[0] + 1) - 1` cites the same two additions and
  ## the outer subtraction. The earlier `1 + 1` stays quiet.
  ## `(1 + 1 + 1 + 1 + *deep[0] + 1) - 1` cites those two additions and
  ## the outer subtraction. A sixth `+` before the subscript cites the
  ## two pointer additions. That outer subtraction stays quiet.
  ## `(*deep[0] + 1 + 1 + 1 + 1 + 1) - 1` cites the five additions and
  ## the outer subtraction. `(*citePp[0] + 1 + 1 + 1 + 1 + 1) - 1`
  ## stays quiet. `(*deep[0] + 1 + 1 + 1 + 1 + 1 + 1) - 1` cites the
  ## first five additions. The sixth addition and the outer subtraction
  ## stay quiet. `*(deep)[0] += 1` and `*(*deeper)[0] += 1` are cited.
  ## `*(citePp)[0] += 1` stays quiet.
  ## `(*deep[0]) += 1` and `(*(*deeper)[0]) += 1` are cited.
  ## `(*citePp[0]) += 1` stays quiet.
  ## `((*deep[0])) += 1` is cited. `((*citePp[0])) += 1` stays quiet.
  ## `(*deep[0] + 1 - 1) + 1` cites both inner operators and the outer
  ## addition. `(1 - *deep[0] - 1) + 1` cites the subtraction.
  ## `(*citePp[0] + 1 - 1) + 1` stays quiet.
  ## `(*deep[0] + 1 - 1 + 1 - 1) + 1` cites the four inner operators
  ## and the outer addition. `(1 - *deep[0] + 1 - 1) + 1` cites the
  ## subtraction. `(*deep[0] + 1 - 1 + 1 - 1 + 1) - 1` cites the five
  ## inner operators and the outer subtraction. `(1 - *deep[0] + 1 - 1 + 1) - 1`
  ## cites the subtraction. `(*deep[0] + 1 - 1 + 1 - 1 + 1 - 1) + 1` cites
  ## the first five operators. The sixth operator and the outer addition
  ## stay quiet.
  ## Extra parentheses around one subscript are the same cite.
  ## `(p + 1)` and `(1 + p)` as a whole operand are the same cite.
  ## A subscript on either side of that one operator is the same cite.
  ## A subscript on the right of `+` or `-` is a pointer only while a
  ## level remains. `1 + citeP[0]` is the int and stays quiet.
  ## A chain of five `+` or `-` operators is the same cite. A sixth
  ## stays quiet. `(p + 1 + 1 + 1 + 1 + 1) + 1` cites the outer sum.
  ## `(p + 1 + 1 + 1 + 1 + 1 + 1) + 1` does not. `(1 + 1 + 1 + p) + 1`
  ## cites the inner addition and the outer sum. `(1 + (p)) + 1` does too.
  ## `(1 + 1 + 1 + 1 + 1 - p) + 1` cites the subtraction only.
  ## `*(p) + 1` stays quiet. `(int *)(m) + 1` is a pointer cast.
  ## `(int)(m) + 1` is not. `m * 10 + (*p - '0')` is not a cast.
  ## `(int *)m + 1 + 1` cites both additions. A cast is kept for the
  ## same five operators as a pointer name. The sixth stays quiet.
  ## `(int)m + 1 + 1` stays quiet. `(1 + (int *)m) + 1` cites both.
  ## `(int * const)m + 1`, `(int * volatile)m + 1`, and
  ## `(int * restrict)m + 1` are cited. `(int const)m + 1` is quiet.
  ## `((int *)m) + 1` and `((int *)(m)) + 1` are cited.
  ## `((int)m) + 1` and `((*p)) + 1` stay quiet.
  ## `(int *)1 + 1` and `((int *)1) + 1` are cited. `(int)1 + 1` is quiet.
  ## `(int (*)[4])m + 1` is cited. `(int (*)(void))m + 1` is quiet.
  ## One subscript of `int (*name)[N]` is the array, which decays to a pointer.
  ## One subscript of `int name[2][4]` is the same decay.
  ## A later subscript is the same cite while another bound remains.
  ## Two subscripts of `int (*name)[3][4]` and of `int name[2][3][4]` are cited.
  ## Three subscripts of `int (*name)[2][3][4]` and of `int name[2][3][4][5]`
  ## are cited. Four subscripts of `int (*name)[2][3][4][5]` and of
  ## `int name[2][3][4][5][6]` are cited. Five subscripts of
  ## `int (*name)[2][3][4][5][6]` and of `int name[2][3][4][5][6][7]`
  ## are cited. Six subscripts stay quiet.
  ## `box->mp + 1`, `obj.mp + 1`, `1 + box->mp`, and `1 + obj.mp` are cited
  ## when `mp` is `int *`. `box->n + 1` and `1 + box->n` stay quiet when `n`
  ## is `int`. `box->a[0] + 1` and `1 + box->a[0]` are cited when `a` is
  ## `int *a[4]`. `box->a[0][0] + 1` stays quiet. `box->pp[0] + 1` is cited
  ## when `pp` is `int **`. `box->pp[0][0] + 1` and `box->p[0] + 1` stay quiet.
  ## `1 + row[0].mp` and `row[0].mp + 1` are cited when `row` is an array of
  ## that struct. `1 + row[0].n` stays quiet when `n` is `int`. The same
  ## split holds for a pointer `rowp[0].mp`. A member declared in another
  ## file stays not decided.
  ## `1 + &name` is an address on the right of `+`. `1 + &obj.n + 1`
  ## and `1 + &box->n + 1` cite both. `1 + &obj.a[0]` is cited. `&&` is not
  ## an address. `1 - &name` is an address when the other operand is a
  ## known non-pointer. `&obj.n - 1` is the same. `m -= &obj.n`,
  ## `m -= &row[0].n`, `m -= &(name)`, `m -= (&name)`, and
  ## `m -= (&(name))` are the same compound assignment.
  ## `m -= &&name` and `m -= (name)` stay quiet.
  ## `1 - &name - 1`, `&name - 1 - 1`, and `1 - &(name) - 1` cite
  ## both operators. A third `- 1` on `1 - &(name)` stays quiet.
  ## `&obj.n - 1 - 1` cites both. `1 - &obj.n - 1`
  ## and `1 - &box->n - 1` cite both. `1 - &(obj.n) - 1` cites
  ## both. A third `- 1` stays quiet. `1 - &&name - 1` stays quiet.
  ## `(&name) - 1 - 1` and `(&obj.n) - 1 - 1` cite both.
  ## `&(name) - 1 - 1` and `&(obj.n) - 1 - 1` cite the first.
  ## `(name) - 1 - 1` stays quiet.
  ## `&name - 1 - 1 - 1 - 1 - 1` and `(&name) - 1 - 1 - 1 - 1 - 1`
  ## cite all five. A sixth `- 1` stays quiet, and so does the sixth
  ## after `(&obj.n)`. `&obj.n - 1 - 1 - 1 - 1 - 1` cites all five.
  ## `&(name) - 1 - 1 - 1 - 1 - 1` cites the first.
  ## `&&name - 1 - 1 - 1 - 1 - 1` stays quiet.
  ## `1 - &name - 1 - 1 - 1 - 1 - 1` cites all six. A seventh
  ## `- 1` stays quiet. `1 - &obj.n - 1 - 1 - 1 - 1 - 1` cites
  ## all six, and a seventh `- 1` stays quiet.
  ## `1 - &&name - 1 - 1 - 1 - 1 - 1` stays quiet.
  ## `1 - 1 - &name - 1 - 1 - 1 - 1 - 1` cites six. The leading
  ## `1 - 1` stays quiet. An eighth `- 1` stays quiet.
  ## `1 - 1 - &obj.n - 1 - 1 - 1 - 1 - 1` cites six. An eighth
  ## `- 1` stays quiet.
  ## `&name + 1 + 1`, `&name + 1 - 1`, `&name - 1 + 1`,
  ## `1 + &name + 1`, `1 + &name - 1`, and `(&name) + 1 + 1`
  ## cite both. `&obj.n + 1 + 1` cites both. `&(name) + 1 + 1`
  ## cites the first. `&&name + 1` stays quiet. `m + &name` is cited.
  ## `m += &name`, `m += &obj.n`, `m += &(name)`, `m += (&name)`,
  ## and `m += (&(name))` are the same compound addition.
  ## `m += &&name` and `m += (name)` stay quiet.
  ## `m += &name + 1`, `m += &name - 1`, `m += &obj.n + 1`,
  ## `m += &(name) + 1`, and `m += (&name) + 1` cite both.
  ## `m += 1 + &name` cites the addition. `m += &&name + 1`
  ## and `m += (name) + 1` stay quiet.
  ## `m -= &name + 1`, `m -= &name - 1`, `m -= &obj.n + 1`,
  ## `m -= &(name) + 1`, and `m -= (&name) + 1` cite both.
  ## `m -= 1 + &name` cites the addition. `m -= 1 - &name` cites the subtraction.
  ## `m -= &&name + 1` stays quiet.
  ## One operator inside parentheses uses the same yield.
  ## `(1 + &name) + 1` and `(&name + 1) + 1` cite both.
  ## `(1 + &obj.n) + 1` cites both. `(1 - &name) + 1` and
  ## `(1 - &obj.n) + 1` cite the inner operator.
  ## `(&obj.n + 1) + 1` cites both. `(name + 1) + 1`
  ## stays quiet. A member whose base has a unary `&` yields,
  ## including when a single `+` or `-` stands before that `&`.
  ## `name++ & obj.n + 1` cites the `+` before `&`. The later `+ 1`
  ## stays quiet. Those tokens are also `name + +&obj.n + 1`.
  ## `p - &name` stays quiet.
  ## `&obj.n + 1` and `&box->n + 1`
  ## are cited. `&row[0].n + 1` is cited. `m & obj.n + 1` and
  ## `&grid[0][0].n + 1` is cited. `grid[0][0].n + 1` stays quiet.
  ## `&name[0] + 1` and `&name[0] - 1` are cited. `&name[0] + 1 + 1`
  ## and `1 - &name[0] - 1` cite both. `name[0] + 1`, `&&name[0] + 1`,
  ## and `m & name[0] + 1` stay quiet. `&(name[0]) + 1` is cited.
  ## `1 - &(name[0]) - 1` cites both. `&&(name[0]) + 1`,
  ## `m & (name[0]) + 1`, and `m & (name) + 1` stay quiet.
  ## `1 + &(obj.n) + 1` and `1 + &(box->n) + 1` cite both.
  ## `&obj.buf[0] + 1` is cited when `buf` is `int buf[4]`.
  ## `&(obj.buf[0]) + 1` and `&(box->buf[0]) + 1` are cited.
  ## `1 - &(obj.buf[0]) - 1` and `1 + &(obj.buf[0]) + 1` cite both.
  ## Five subscripts after that member are cited. A sixth stays quiet.
  ## `obj.buf[0] + 1`, `box->buf[0] + 1`, `&&(obj.buf[0]) + 1`, and
  ## `m & (obj.buf[0]) + 1` stay quiet.
  ## `&obj.mid.n + 1` and `&box->mid.n + 1` are cited.
  ## `1 - &obj.mid.n - 1` cites both. `&(obj.mid.n) + 1` and
  ## `&(box->mid.n) + 1` are cited. `1 - &(obj.mid.n) - 1` cites both.
  ## A third member stays quiet. `obj.mid.n + 1`, `box->mid.n + 1`,
  ## `&&obj.mid.n + 1`, `m & obj.mid.n + 1`, and `m & (obj.mid.n) + 1`
  ## stay quiet. `&obj.arr[0].n + 1` and `&box->arr[0].n + 1` are
  ## cited when `arr` is an array of that struct. `&(obj.arr[0].n) + 1`
  ## is cited. `obj.arr[0].n + 1` and `m & obj.arr[0].n + 1` stay quiet.
  ## `&row[0] + 1` and
  ## `&grid[0][0] + 1` are cited. `row[0] + 1` and `grid[0][0] + 1`
  ## stay quiet.
  ## A typedef stays not decided.
  var ptrs = initHashSet[string]()
  var notPtr = initHashSet[string]()
  var kind = initTable[string, string]()
  var muddy = initHashSet[string]()
  var level = initTable[string, int]()
  var levelMuddy = initHashSet[string]()
  var arrayLevel = initTable[string, int]()
  var arrayMuddy = initHashSet[string]()
  var ptrArray = initTable[string, int]()
  var ptrArrayMuddy = initHashSet[string]()
  var array2 = initTable[string, int]()
  var array2Muddy = initHashSet[string]()
  var plainDecl = initHashSet[string]()
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text) and
        not (i + 1 < tokens.len and tokens[i + 1].text == "("):
      let name = tokens[i].text
      let nxt = sig(tokens, i + 1, tokens.len)
      let arrayDecl = nxt < tokens.len and tokens[nxt].text == "[" and
          (hasSpecifier(tokens, i) or specBefore(tokens, i))
      if starBefore(tokens, i) or arrayDecl:
        ptrs.incl(name)
        let key = pointeeKey(tokens, i)
        if key.len > 0:
          if name in kind and kind[name] != key:
            muddy.incl(name)
          else:
            kind[name] = key
      elif objectDecl(tokens, i) or laterDeclarator(tokens, i) or fileObject(tokens, i):
        notPtr.incl(name)
      let lv = pointerLevels(tokens, i)
      let declared = objectDecl(tokens, i) or laterDeclarator(tokens, i)
      let av = arrayElemLevels(tokens, i)
      let pa = pointerToArray(tokens, i)
      let aa = arrayOfArrays(tokens, i)
      if lv > 0:
        if name in plainDecl or name in arrayLevel or name in ptrArray or name in array2 or
            (name in level and level[name] != lv):
          levelMuddy.incl(name)
        elif name notin levelMuddy:
          level[name] = lv
        if name in arrayLevel:
          arrayMuddy.incl(name)
        if name in ptrArray:
          ptrArrayMuddy.incl(name)
        if name in array2:
          array2Muddy.incl(name)
      elif av > 0:
        if name in plainDecl or name in level or name in levelMuddy or name in ptrArray or
            name in array2 or (name in arrayLevel and arrayLevel[name] != av):
          arrayMuddy.incl(name)
        elif name notin arrayMuddy:
          arrayLevel[name] = av
        if name in ptrArray:
          ptrArrayMuddy.incl(name)
        if name in array2:
          array2Muddy.incl(name)
      elif pa > 0:
        if name in plainDecl or name in level or name in arrayLevel or name in array2 or
            name in levelMuddy or name in arrayMuddy or
            (name in ptrArray and ptrArray[name] != pa):
          ptrArrayMuddy.incl(name)
        elif name notin ptrArrayMuddy:
          ptrArray[name] = pa
        if name in array2:
          array2Muddy.incl(name)
      elif aa > 0:
        if name in plainDecl or name in level or name in arrayLevel or name in ptrArray or
            name in levelMuddy or name in arrayMuddy or name in ptrArrayMuddy or
            (name in array2 and array2[name] != aa):
          array2Muddy.incl(name)
        elif name notin array2Muddy:
          array2[name] = aa
      elif declared:
        plainDecl.incl(name)
        if name in level:
          levelMuddy.incl(name)
        if name in arrayLevel:
          arrayMuddy.incl(name)
        if name in ptrArray:
          ptrArrayMuddy.incl(name)
        if name in array2:
          array2Muddy.incl(name)
    inc i
  i = 0
  while i < tokens.len:
    let op = tokens[i].text
    if op in ["+", "-"] and i > 0 and i + 1 < tokens.len:
      let nxt = tokens[i + 1].text
      if not (op == "+" and nxt == "+") and not (op == "-" and nxt == "-") and
          not (op == "-" and nxt == ">"):
        let left = i - 1
        let right = if nxt == "=": i + 2 else: i + 1
        var li = operandName(tokens, left)
        var ri = operandName(tokens, right)
        if li >= 0:
          let mem = memberAfter(tokens, li)
          if mem >= 0:
            li = mem
        if ri >= 0:
          let mem = memberAfter(tokens, ri)
          if mem >= 0:
            ri = mem
        var lAt = li
        var rAt = ri
        var lptr = false
        var rptr = false
        var lParen = false
        var rParen = false
        var lChain = false
        var lCast = false
        var rCast = false
        if li >= 0:
          let chained = li > 0 and tokens[li - 1].text in ["+", "-"] and
              not (tokens[li].text in ["+", "-", ">", "="]) and
              not (li > 1 and tokens[li - 2].text in ["+", "-"])
          if castToPointer(tokens, left):
            lptr = true
            lCast = true
          elif not chained:
            lptr = (tokens[li].text in ptrs and tokens[li].text notin notPtr) or
                oddAmpersand(tokens, li) or groupAddress(tokens, left)
            if op == "+" and not lptr:
              let base = memberBase(tokens, li)
              if base >= 0 and unaryAddress(tokens, base):
                lptr = true
            if op == "+" and not lptr and tokens[left].text == ")":
              if groupedAddress(tokens, left):
                lptr = true
        else:
          lAt = peeledPointer(tokens, left, i, level, levelMuddy, arrayLevel, arrayMuddy,
              ptrArrayMuddy, array2Muddy, ptrArray, array2)
          lptr = lAt >= 0
          if not lptr:
            lParen = parenPointer(tokens, left, i, ptrs, notPtr, level, levelMuddy,
                arrayLevel, arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2)
          if not lptr and not lParen and castToPointer(tokens, left):
            lptr = true
            lCast = true
          if op == "+" and not lptr and not lParen and parenAddress(tokens, left):
            lptr = true
          if not lptr and not lParen and tokens[left].text == "]" and
              subscriptAddress(tokens, left):
            lptr = true
        if ri >= 0:
          if ri + 1 < tokens.len and tokens[ri + 1].text == "[":
            let close = trailingSubscripts(tokens, ri)
            let tail = close + 1
            let member = close >= 0 and tail + 1 < tokens.len and
                tokens[tail].text == "-" and tokens[tail + 1].text == ">"
            if close >= 0 and not member and
                (tail >= tokens.len or tokens[tail].text notin [".", "("]):
              rAt = subscriptPointer(tokens, close, i, level, levelMuddy, arrayLevel,
                  arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2)
              rptr = rAt >= 0
          else:
            if castToPointer(tokens, right):
              rptr = true
              rCast = true
            else:
              rptr = (tokens[ri].text in ptrs and tokens[ri].text notin notPtr) or
                  oddAmpersand(tokens, ri) or groupAddress(tokens, right)
          if op == "+" and not rptr and tokens[right].text == "(":
            if groupedAddress(tokens, right):
              rptr = true
        else:
          if op == "+" and addressHead(tokens, right):
            rptr = true
          else:
            rAt = peeledPointer(tokens, right, i, level, levelMuddy, arrayLevel, arrayMuddy,
                ptrArrayMuddy, array2Muddy, ptrArray, array2)
            rptr = rAt >= 0
          if not rptr:
            rParen = parenPointer(tokens, right, i, ptrs, notPtr, level, levelMuddy,
                arrayLevel, arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2)
          if not rptr and not rParen and castToPointer(tokens, right):
            rptr = true
            rCast = true
        if op == "-" and not rptr and knownNonPtr(tokens, left, ptrs, notPtr):
          if operandAddress(tokens, right):
            rptr = true
        if op == "-" and not lptr and not lParen and
            knownNonPtr(tokens, right, ptrs, notPtr):
          if operandAddress(tokens, left):
            lptr = true
        if not lptr and not rptr and not lParen and not rParen:
          lChain = prevAddPointer(tokens, i, ptrs, notPtr, level, levelMuddy,
              arrayLevel, arrayMuddy, ptrArrayMuddy, array2Muddy, ptrArray, array2)
        if op == "-" and nxt != "=" and not lCast and not rCast and lptr and rptr and
            lAt >= 0 and rAt >= 0:
          let ln = tokens[lAt].text
          let rn = tokens[rAt].text
          if ln in kind and rn in kind and ln notin muddy and rn notin muddy and
              ln notin notPtr and rn notin notPtr and
              kind[ln] != "void" and kind[rn] != "void" and kind[ln] != kind[rn]:
            findings.add(path, tokens[i].line, "18.2",
              "subtraction of pointers to different objects", true)
        elif lptr or rptr or lParen or rParen or lChain:
          findings.add(path, tokens[i].line, "18.4",
            "pointer arithmetic", false)
    inc i

proc citeFnCast(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 11.1. A cast to a function pointer, or a cast of a function
  ## this file names. A declaration and sizeof stay quiet.
  var fns = initHashSet[string]()
  var i = 0
  while i + 1 < tokens.len:
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text) and tokens[i + 1].text == "(":
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close >= 0:
        let tail = declaratorTail(tokens, close)
        if tail == "{" or tail == "knr" or (tail in [";", ","] and hasSpecifier(tokens, i)):
          fns.incl(tokens[i].text)
    inc i
  i = 0
  while i < tokens.len:
    if tokens[i].text == "(" and opensCast(tokens, i):
      let close = matchDelim(tokens, i, "(", ")")
      if close > i:
        let toFn = functionPointerType(tokens, i, close)
        var fromFn = false
        if not toFn and close + 1 < tokens.len and tokens[close + 1].kind == tkIdent and
            tokens[close + 1].text in fns and
            not (close + 2 < tokens.len and tokens[close + 2].text == "("):
          fromFn = true
        if toFn or fromFn:
          findings.add(path, tokens[i].line, "11.1",
            "cast to or from a function pointer", true)
    inc i

proc citeNullConst(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 11.9. Integer 0 used as a pointer. NULL and nullptr are quiet.
  ## A name declared with a pointer typedef written in this file is that
  ## pointer, including a typedef of that typedef. A cast to that typedef
  ## is that pointer. A later declarator in `Ptr a, b` is that pointer.
  ## A star written on the name is that pointer when the specifier is a
  ## typedef already written here. Parentheses around the name or the
  ## star are that declarator. A `)` that closes a call is not that
  ## group. A zero before those parentheses is that comparison.
  ## Parentheses around an integer zero are that zero.
  ## Parentheses around the typedef in a cast are that
  ## cast. `int *name`
  ## between `)` and `{` is
  ## that parameter, not a file-scope pointer.
  var brace = 0
  var paren = 0
  var knr = false
  var interiors: seq[int] = @[]
  var pending: seq[string] = @[]
  var live = initTable[string, int]()
  var ptrTypedefs: seq[tuple[name: string, depth: int]] = @[]
  var typedefNames: seq[tuple[name: string, depth: int]] = @[]
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text == "{":
      let record = opensRecord(tokens, i)
      inc brace
      if record:
        interiors.add(brace)
        pending.setLen(0)
      else:
        for name in pending:
          live[name] = brace
        pending.setLen(0)
        knr = false
    elif text == "}":
      if interiors.len > 0 and interiors[^1] == brace:
        interiors.setLen(interiors.len - 1)
      if brace > 0:
        dec brace
      var drop: seq[string] = @[]
      for name, depth in live:
        if depth > brace:
          drop.add(name)
      for name in drop:
        live.del(name)
      var keptTd: seq[tuple[name: string, depth: int]] = @[]
      for item in ptrTypedefs:
        if item.depth <= brace:
          keptTd.add(item)
      ptrTypedefs = keptTd
      var keptNames: seq[tuple[name: string, depth: int]] = @[]
      for item in typedefNames:
        if item.depth <= brace:
          keptNames.add(item)
      typedefNames = keptNames
    elif text == "typedef" and paren == 0:
      noteNullTypedef(ptrTypedefs, typedefNames, tokens, i, brace)
    elif text == "(":
      if opensCast(tokens, i):
        let close = matchDelim(tokens, i, "(", ")")
        if close > i:
          var sawStar = false
          var k = i + 1
          while k < close:
            if tokens[k].text == "*":
              sawStar = true
              break
            inc k
          if (sawStar or castHidesPtr(tokens, i, close, ptrTypedefs, brace)) and
              (nullZeroAt(tokens, close + 1) or
                (close + 1 < tokens.len and tokens[close + 1].text == "(" and
                  zeroParens(tokens, close + 1))):
            findings.add(path, tokens[i].line, "11.9",
              "integer zero used as a pointer", true)
      inc paren
    elif text == ")":
      if paren > 0:
        dec paren
    elif text == ";":
      if not (knr and brace == 0):
        pending.setLen(0)
    elif tokens[i].kind == tkIdent and not isKeyword(text):
      if brace == 0 and paren == 0 and i + 1 < tokens.len and tokens[i + 1].text == "(":
        let close = matchDelim(tokens, i + 1, "(", ")")
        if close >= 0 and declaratorTail(tokens, close) == "knr":
          knr = true
      let inside = interiors.len > 0 and brace >= interiors[^1]
      let decl = not inside and (isPtrDecl(tokens, i) or
        hiddenPtrDecl(tokens, i, ptrTypedefs, typedefNames, brace))
      if decl:
        let nxt = if i + 1 < tokens.len: tokens[i + 1].text else: ""
        let groups = groupParens(tokens, i)
        if knr and brace == 0 and paren == 0:
          pending.add(text)
        elif groups > 0 and paren == groups:
          live[text] = brace
        elif paren > 0 and nxt in ["=", ",", ")", ";"]:
          pending.add(text)
        elif paren == 0:
          live[text] = brace
      let prev = prevSig(tokens, i - 1)
      let back = beforeOperand(tokens, i)
      let thru = prev >= 0 and tokens[prev].text in ["*", ".", ">", "&", "["] and
        back == prev
      if (decl or (text in live and not thru)) and not inside:
        var hit = false
        let tail = afterGroup(tokens, i, decl)
        if tail + 2 < tokens.len and tokens[tail + 1].text == "=" and tokens[tail + 2].text == "=" and
            nullZeroAt(tokens, tail + 3):
          hit = true
        elif tail + 3 < tokens.len and tokens[tail + 1].text == "!" and tokens[tail + 2].text == "=" and
            nullZeroAt(tokens, tail + 3):
          hit = true
        elif tail + 1 < tokens.len and tokens[tail + 1].text == "=" and
            assignEq(tokens, tail + 1) == tail + 1 and nullZeroAt(tokens, tail + 2):
          hit = true
        elif back > 1 and tokens[back].text == "=" and tokens[back - 1].text == "=" and
            nullZeroAt(tokens, back - 2):
          hit = true
        elif back > 1 and tokens[back].text == "=" and tokens[back - 1].text == "!" and
            nullZeroAt(tokens, back - 2):
          hit = true
        if hit:
          findings.add(path, tokens[i].line, "11.9",
            "integer zero used as a pointer", true)
    inc i

proc strKind(name: string): int =
  ## 1 narrow, 2 wide, 0 some other name.
  if name in ["strlen", "strcpy", "strncpy", "strcat", "strncat", "strcmp",
      "strncmp", "strchr", "strrchr", "strstr", "strpbrk", "strtok", "strspn",
      "strcspn", "strdup", "strndup"]:
    return 1
  if name in ["wcslen", "wcscpy", "wcsncpy", "wcscat", "wcsncat", "wcscmp",
      "wcsncmp", "wcschr", "wcsrchr", "wcsstr", "wcspbrk", "wcstok", "wcsspn",
      "wcscspn"]:
    return 2
  0

proc argLiteralWide(tokens: seq[Tok], lo, hi: int): int =
  ## 1 wide, 0 narrow, -1 not a pure string literal.
  result = -1
  if not literalFormat(tokens, lo, hi):
    return
  result = 0
  var i = lo
  while i < hi:
    if tokens[i].kind == tkIdent and tokens[i].text in ["L", "u", "U", "u8"]:
      return 1
    inc i

proc literalChars(span: string): int =
  ## Decoded length of a string literal. The trailing NUL is not included.
  var i = 0
  while i < span.len:
    if span[i] == '\\' and i + 1 < span.len:
      inc result
      inc i
      if span[i] == 'x':
        inc i
        while i < span.len and span[i] in {'0' .. '9', 'a' .. 'f', 'A' .. 'F'}:
          inc i
      elif span[i] in {'0' .. '7'}:
        var n = 0
        while n < 3 and i < span.len and span[i] in {'0' .. '7'}:
          inc i
          inc n
      else:
        inc i
    else:
      inc result
      inc i

proc citeStrRoom(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## CERT STR31-C. A string literal copied into a `char` array whose bound
  ## is a smaller literal. A source that is not a literal is a near miss.
  var bound = initTable[string, int]()
  var i = 0
  while i < tokens.len:
    if tokens[i].text == "char" and i + 4 < tokens.len and tokens[i + 1].kind == tkIdent and
        tokens[i + 2].text == "[" and tokens[i + 3].kind == tkNum and tokens[i + 4].text == "]":
      var val = 0
      var ok = true
      for ch in tokens[i + 3].text:
        if ch notin {'0' .. '9'}:
          ok = false
          break
        val = val * 10 + (ord(ch) - ord('0'))
      if ok and val > 0:
        bound[tokens[i + 1].text] = val
    elif tokens[i].kind == tkIdent and tokens[i].text in ["strcpy", "strcat"] and
        i + 1 < tokens.len and tokens[i + 1].text == "(":
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close > i:
        var depth = 0
        var comma = -1
        var k = i + 2
        while k < close:
          if tokens[k].text == "(":
            inc depth
          elif tokens[k].text == ")" and depth > 0:
            dec depth
          elif depth == 0 and tokens[k].text == ",":
            comma = k
            break
          inc k
        if comma > i + 2 and tokens[i + 2].kind == tkIdent and tokens[i + 2].text in bound:
          var srcAt = comma + 1
          while srcAt < close and tokens[srcAt].text == "(":
            inc srcAt
          if srcAt < close and tokens[srcAt].kind == tkStr:
            let need = literalChars(tokens[srcAt].span) + 1
            if need > bound[tokens[i + 2].text]:
              findings.add(path, tokens[i].line, "STR31-C",
                "string literal does not fit in '" & tokens[i + 2].text & "'", true)
          else:
            noteNear("STR31-C")
        elif comma > 0:
          noteNear("STR31-C")
    inc i

proc citeStrWidth(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## CERT STR38-C. A string literal whose width does not match the function.
  ## A string that is not a literal is not seen.
  var i = 0
  while i + 1 < tokens.len:
    let kind = if tokens[i].kind == tkIdent: strKind(tokens[i].text) else: 0
    if kind != 0 and tokens[i + 1].text == "(":
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close > i:
        var depth = 0
        var argLo = i + 2
        var j = i + 2
        while j <= close:
          let atEnd = j == close
          let comma = not atEnd and depth == 0 and tokens[j].text == ","
          if atEnd or comma:
            let wide = argLiteralWide(tokens, argLo, j)
            if wide == 1 and kind == 1:
              findings.add(path, tokens[i].line, "STR38-C",
                "wide string passed to '" & tokens[i].text & "'", true)
            elif wide == 0 and kind == 2:
              findings.add(path, tokens[i].line, "STR38-C",
                "narrow string passed to '" & tokens[i].text & "'", true)
            if atEnd:
              break
            argLo = j + 1
          elif tokens[j].text == "(" or tokens[j].text == "[":
            inc depth
          elif (tokens[j].text == ")" or tokens[j].text == "]") and depth > 0:
            dec depth
          inc j
    inc i

proc objectDecl(tokens: seq[Tok], nameAt: int): bool =
  ## An object declarator. A function, a tag, and a use are quiet.
  if nameAt + 1 < tokens.len and tokens[nameAt + 1].text in ["(", "["]:
    return false
  var k = nameAt - 1
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    dec k
  if k < 0:
    return false
  let spec = tokens[k].text
  if spec in ["struct", "union", "enum"]:
    return false
  if spec in declWords or spec in ["extern", "static", "auto", "register", "inline"]:
    return true
  if tokens[k].kind != tkIdent or isKeyword(spec):
    return false
  let prev = prevSig(tokens, k - 1)
  prev >= 0 and tokens[prev].text in ["struct", "union", "enum", ";", "{", "}", ",", "("]

proc opensEnum(tokens: seq[Tok], braceAt: int): bool =
  var k = prevSig(tokens, braceAt - 1)
  if k < 0:
    return false
  if tokens[k].text == "enum":
    return true
  if tokens[k].kind == tkIdent and not isKeyword(tokens[k].text):
    k = prevSig(tokens, k - 1)
    return k >= 0 and tokens[k].text == "enum"
  false

proc matchParenBack(tokens: seq[Tok], closeAt: int): int =
  var depth = 0
  for i in countdown(closeAt, 0):
    if tokens[i].text == ")":
      inc depth
    elif tokens[i].text == "(":
      dec depth
      if depth == 0:
        return i
  -1

proc laterDeclarator(tokens: seq[Tok], nameAt: int): bool =
  ## The name in `int a, b`. A star before that name stays not decided.
  if nameAt + 1 < tokens.len and tokens[nameAt + 1].text in ["(", "["]:
    return false
  let prev = prevSig(tokens, nameAt - 1)
  if prev < 0 or tokens[prev].text != ",":
    return false
  var depth = 0
  var k = prev
  while k >= 0:
    let text = tokens[k].text
    if text == ")" or text == "]":
      inc depth
    elif text == "(" or text == "[":
      if depth == 0:
        return false
      dec depth
    elif depth == 0 and text in [";", "{", "}"]:
      return false
    elif depth == 0 and text in declSpecs:
      return true
    dec k
  false

proc typedParams(tokens: seq[Tok], openAt, closeAt: int): seq[tuple[name: string, line: int]] =
  ## Simple typed parameters. A nested declarator and a K&R name are skipped.
  ## `HideTd *(name)` is the nested name, not `HideTd`. `name(` keeps name.
  var depth = 0
  var idents: seq[tuple[name: string, line: int]] = @[]
  var typed = false
  for k in openAt + 1 ..< closeAt:
    if tokens[k].kind == tkPp:
      continue
    let text = tokens[k].text
    if text == "(" or text == "[":
      if depth == 0 and text == "(" and idents.len > 0 and tokens[k - 1].text != idents[^1].name:
        idents.setLen(0)
        typed = false
      inc depth
    elif text == ")" or text == "]":
      if depth > 0: dec depth
    elif depth == 0 and text == ",":
      if typed and idents.len > 0 and not isKeyword(idents[^1].name):
        result.add(idents[^1])
      idents.setLen(0)
      typed = false
    elif depth == 0 and tokens[k].kind == tkIdent:
      idents.add((text, tokens[k].line))
      if isKeyword(text) or idents.len > 1:
        typed = true
    elif depth == 0 and text == "*":
      typed = true
  if typed and idents.len > 0 and not isKeyword(idents[^1].name):
    result.add(idents[^1])

type HideFrame = object
  names: HashSet[string]
  params: HashSet[string]
  tags: HashSet[string]
  typedefs: HashSet[string]
  pp: seq[PpNames]
  tagPp: seq[PpNames]
  tdPp: seq[PpNames]
  until: int

proc parenDecl(tokens: seq[Tok], openAt: int): int =
  ## The name in `int (name)`, `int ((name))`, `int (*name)`, `int *(name)`,
  ## or `int (name)[N]`. A function declarator and a typedef name before the
  ## parentheses stay unseen.
  result = -1
  let grouped = parenObject(tokens, openAt)
  if grouped.nameAt < 0:
    return
  let close = matchDelim(tokens, openAt, "(", ")")
  if close < 0:
    return
  let nxt = sig(tokens, close + 1, tokens.len)
  if nxt < tokens.len and tokens[nxt].text == "(" and not grouped.star:
    return
  var k = openAt - 1
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    dec k
  if k < 0:
    return
  let spec = tokens[k].text
  if spec in ["struct", "union", "enum"]:
    return
  if spec in declWords or spec in ["extern", "static", "auto", "register", "inline"]:
    return grouped.nameAt

proc hidesOuter(frames: seq[HideFrame], name: string): bool =
  for k in 0 ..< frames.len - 1:
    if name in frames[k].names or name in frames[k].params:
      return true
  false

proc parenFuncParam(tokens: seq[Tok], openAt: int): int =
  ## The name in a parameter `int (name)(...)` or `int ((name))(...)`.
  ## `int (*name)(...)` is parenDecl. `int (name(...))` is not this name.
  result = -1
  let grouped = parenObject(tokens, openAt)
  if grouped.nameAt < 0 or grouped.star:
    return
  let close = matchDelim(tokens, openAt, "(", ")")
  if close < 0:
    return
  let nxt = sig(tokens, close + 1, tokens.len)
  if nxt >= tokens.len or tokens[nxt].text != "(":
    return
  var k = openAt - 1
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    dec k
  if k < 0:
    return
  let spec = tokens[k].text
  if spec in ["struct", "union", "enum"]:
    return
  if spec in declWords or spec in ["extern", "static", "auto", "register", "inline"]:
    return grouped.nameAt

proc nestedFuncName(tokens: seq[Tok], openAt, close: int): int =
  ## `name(...)` filling this parentheses group. Extra pairs around that
  ## group, `int ((name(...)))`, are the same name.
  result = -1
  var open = openAt
  var stop = close
  while true:
    let nameAt = sig(tokens, open + 1, stop)
    if nameAt >= stop:
      return
    if tokens[nameAt].text == "(":
      let inner = matchDelim(tokens, nameAt, "(", ")")
      if inner < 0 or sig(tokens, inner + 1, stop + 1) != stop:
        return
      open = nameAt
      stop = inner
      continue
    if tokens[nameAt].kind != tkIdent or isKeyword(tokens[nameAt].text):
      return
    let call = sig(tokens, nameAt + 1, stop)
    if call >= stop or tokens[call].text != "(":
      return
    let callEnd = matchDelim(tokens, call, "(", ")")
    if callEnd < 0 or sig(tokens, callEnd + 1, stop + 1) != stop:
      return
    return nameAt

proc parenFuncNested(tokens: seq[Tok], openAt: int): int =
  ## The name in a parameter `int (name(...))` or `int ((name(...)))`.
  result = -1
  let close = matchDelim(tokens, openAt, "(", ")")
  if close < 0:
    return
  var k = openAt - 1
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    dec k
  if k < 0:
    return
  let spec = tokens[k].text
  if spec in ["struct", "union", "enum"]:
    return
  if spec notin declWords and spec notin ["extern", "static", "auto", "register", "inline"]:
    return
  return nestedFuncName(tokens, openAt, close)

proc parenTypedefParam(tokens: seq[Tok], openAt: int, typedefs: HashSet[string]): int =
  ## `HideTd (name)(...)` or `HideTd ((name))(...)` when `HideTd` is a typedef
  ## already declared in this file.
  result = -1
  if typedefs.len == 0:
    return
  let grouped = parenObject(tokens, openAt)
  if grouped.nameAt < 0 or grouped.star:
    return
  let close = matchDelim(tokens, openAt, "(", ")")
  if close < 0:
    return
  let nxt = sig(tokens, close + 1, tokens.len)
  if nxt >= tokens.len or tokens[nxt].text != "(":
    return
  var k = openAt - 1
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    dec k
  if k >= 0 and tokens[k].text in typedefs:
    return grouped.nameAt

proc parenTypedefNested(tokens: seq[Tok], openAt: int, typedefs: HashSet[string]): int =
  ## `HideTd (name(...))` or `HideTd ((name(...)))` when `HideTd` is a typedef
  ## already declared in this file.
  result = -1
  if typedefs.len == 0:
    return
  let close = matchDelim(tokens, openAt, "(", ")")
  if close < 0:
    return
  var k = openAt - 1
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    dec k
  if k < 0 or tokens[k].text notin typedefs:
    return
  return nestedFuncName(tokens, openAt, close)

proc typedefKnown(frames: seq[HideFrame], name: string): bool =
  for frame in frames:
    if name in frame.typedefs:
      return true
  false

proc parenTypedef(tokens: seq[Tok], openAt: int, frames: seq[HideFrame]): int =
  ## The name in `HideTd (name)` when `HideTd` is a typedef already declared
  ## in this file, in this scope or an outer one. Stars, brackets,
  ## `HideTd (name)(...)`, `HideTd (name(...))`, and `HideTd ((name(...)))`
  ## are that name. A typedef from a closed nested brace is gone.
  result = -1
  if frames.len == 0:
    return
  var k = openAt - 1
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    dec k
  if k < 0 or not typedefKnown(frames, tokens[k].text):
    return
  let grouped = parenObject(tokens, openAt)
  if grouped.nameAt >= 0:
    return grouped.nameAt
  let close = matchDelim(tokens, openAt, "(", ")")
  if close < 0:
    return
  return nestedFuncName(tokens, openAt, close)

proc hidesTag(frames: seq[HideFrame], name: string): bool =
  ## An outer tag. The same scope is not a hide. An ordinary name is not a tag.
  for k in 0 ..< frames.len - 1:
    if name in frames[k].tags:
      return true
  false

proc tagDecl(tokens: seq[Tok], nameAt: int): bool =
  ## `struct name {` or `struct name ;`. `struct name *` is a use.
  let prev = prevSig(tokens, nameAt - 1)
  if prev < 0 or tokens[prev].text notin ["struct", "union", "enum"]:
    return false
  let nxt = sig(tokens, nameAt + 1, tokens.len)
  nxt < tokens.len and tokens[nxt].text in ["{", ";"]

proc hidesHere(frames: seq[HideFrame], name: string): bool =
  ## Current scope as well as an outer one. Parameters of this frame count.
  if frames.len == 0:
    return false
  if name in frames[^1].names or name in frames[^1].params:
    return true
  hidesOuter(frames, name)

proc citeParenParamHide(findings: var seq[Finding], path: string, tokens: seq[Tok],
    openAt, closeAt: int, frames: seq[HideFrame], pending: var HashSet[string],
    keep: bool) =
  ## A parameter written `int (name)`, `int ((name))`, `int (*name)`,
  ## `int *(name)`, `int (name)[N]`, `int (name[N])`, `int (name)(...)`,
  ## `int ((name))(...)`, or `int (name(...))` hides an outer name.
  ## `int ((name(...)))` is not seen.
  var depth = 0
  var k = openAt + 1
  while k < closeAt:
    if tokens[k].kind == tkPp:
      inc k
      continue
    let text = tokens[k].text
    if text == "(" or text == "[":
      if depth == 0 and text == "(":
        var nameAt = parenDecl(tokens, k)
        if nameAt < 0:
          nameAt = parenFuncParam(tokens, k)
        if nameAt < 0:
          nameAt = parenFuncNested(tokens, k)
        if nameAt < 0:
          nameAt = parenTypedef(tokens, k, frames)
        if nameAt >= 0 and frames.len > 0:
          let hidden = tokens[nameAt].text
          if hidden in frames[^1].names or hidesOuter(frames, hidden):
            findings.add(path, tokens[nameAt].line, "5.3",
              "identifier '" & hidden & "' hides an outer declaration", true)
          if keep:
            pending.incl(hidden)
        let inner = matchDelim(tokens, k, "(", ")")
        if inner > k and inner < closeAt:
          var nxt = inner + 1
          if nxt < closeAt and tokens[nxt].text == "(":
            let params = matchDelim(tokens, nxt, "(", ")")
            if params > nxt and params < closeAt:
              k = params + 1
              continue
          k = inner + 1
          continue
      inc depth
    elif (text == ")" or text == "]") and depth > 0:
      dec depth
    inc k

proc typedefDeclNames(tokens: seq[Tok], start: int): seq[int] =
  ## Every declarator in this typedef. A tag after `struct`, `union`, or
  ## `enum` is not one. A typedef name used as the specifier is not one:
  ## `typedef One *Name` records Name. `typedef int First, Second`,
  ## `typedef int *First, *Second`, `typedef int (First), (Second)`,
  ## `typedef int Kept, (name(void))`, and
  ## `typedef int (name(void)), (other(void))` are every name.
  var paren = 0
  var sawType = false
  var k = start + 1
  while k < tokens.len:
    if tokens[k].kind == tkPp:
      inc k
      continue
    let text = tokens[k].text
    if text == "{":
      let close = matchDelim(tokens, k, "{", "}")
      if close < 0:
        return
      k = close + 1
      continue
    if text == "(":
      if paren == 0:
        let grouped = parenObject(tokens, k)
        if grouped.nameAt >= 0:
          result.add(grouped.nameAt)
        else:
          let close = matchDelim(tokens, k, "(", ")")
          if close > k:
            let nested = nestedFuncName(tokens, k, close)
            if nested >= 0:
              result.add(nested)
      inc paren
    elif text == "[":
      inc paren
    elif (text == ")" or text == "]") and paren > 0:
      dec paren
    elif paren == 0 and text == ";":
      return
    elif paren == 0 and (text in ["struct", "union", "enum"] or text in [
        "void", "char", "short", "int", "long", "float", "double", "signed",
        "unsigned", "_Bool", "bool", "size_t", "FILE"]):
      sawType = true
    elif paren == 0 and tokens[k].kind == tkIdent and not isKeyword(text):
      let prev = prevSig(tokens, k - 1)
      if prev >= 0 and tokens[prev].text in ["struct", "union", "enum"]:
        discard
      elif not sawType:
        sawType = true
      else:
        result.add(k)
    inc k

proc citeHide(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 5.3. A declaration in an inner scope hides a name from an
  ## outer scope of this file. A parameter is outer to the function body.
  ## A for-init declarator has its own scope. `int (name)` is that name.
  ## A parameter written the same way hides an outer name.
  ## A parameter `int (name(...))` or `int ((name(...)))` hides an outer name.
  ## A file-scope typedef before the
  ## parentheses is that specifier, in this scope or an outer one.
  ## Every declarator in that typedef is a name, including a later one.
  ## A typedef from a closed nested brace is gone.
  ## A member, a name from another file, and a bare K&R name in the
  ## `(...)` stay not decided. A tag declared with `{` or `;` in an inner
  ## scope hides an outer tag. A use and a same-scope declaration stay quiet.
  ## `int (name)` between `)` and `{` is that parameter, not a file-scope name.
  var frames: seq[HideFrame] = @[]
  frames.add(HideFrame(names: initHashSet[string](), params: initHashSet[string](),
    tags: initHashSet[string](), typedefs: initHashSet[string](), pp: @[], tagPp: @[], tdPp: @[], until: -1))
  var pending = initHashSet[string]()
  var knrOpen = false
  var brace = 0
  var paren = 0
  var interiors: seq[int] = @[]
  var enumAt: seq[int] = @[]
  var i = 0
  while i < tokens.len:
    while frames.len > 1 and frames[^1].until >= 0 and i >= frames[^1].until:
      frames.setLen(frames.len - 1)
    if tokens[i].kind == tkPp:
      let word = directiveWord(tokens[i].text)
      if word in ["if", "ifdef", "ifndef", "else", "elif", "elifdef", "elifndef", "endif"]:
        branchNames(frames[^1].pp, frames[^1].names, word)
        branchNames(frames[^1].tagPp, frames[^1].tags, word)
        branchNames(frames[^1].tdPp, frames[^1].typedefs, word)
      inc i
      continue
    let text = tokens[i].text
    if text == "typedef" and paren == 0 and
        not (interiors.len > 0 and brace >= interiors[^1]):
      for tdAt in typedefDeclNames(tokens, i):
        frames[^1].typedefs.incl(tokens[tdAt].text)
    if text == "{":
      inc brace
      if opensEnum(tokens, i):
        enumAt.add(brace)
        interiors.add(brace)
      elif opensRecord(tokens, i):
        interiors.add(brace)
      else:
        var params = initHashSet[string]()
        let prev = prevSig(tokens, i - 1)
        let fromParen = prev >= 0 and tokens[prev].text == ")"
        var fnBody = knrOpen
        if fromParen:
          let open = matchParenBack(tokens, prev)
          if open > 0 and tokens[open - 1].kind == tkIdent and
              not isKeyword(tokens[open - 1].text):
            fnBody = true
        if fnBody:
          params = pending
          pending = initHashSet[string]()
          knrOpen = false
        frames.add(HideFrame(names: initHashSet[string](), params: params,
          tags: initHashSet[string](), typedefs: initHashSet[string](), pp: @[], tagPp: @[], tdPp: @[], until: -1))
    elif text == "}":
      if enumAt.len > 0 and enumAt[^1] == brace:
        enumAt.setLen(enumAt.len - 1)
      if interiors.len > 0 and interiors[^1] == brace:
        interiors.setLen(interiors.len - 1)
      elif frames.len > 1 and frames[^1].until < 0:
        frames.setLen(frames.len - 1)
      if brace > 0:
        dec brace
    elif text == "(" or text == "[":
      if text == "(" and paren == 0 and
          not (interiors.len > 0 and brace >= interiors[^1]):
        var nameAt = parenDecl(tokens, i)
        if nameAt < 0:
          nameAt = parenTypedef(tokens, i, frames)
        if nameAt >= 0:
          let hidden = tokens[nameAt].text
          if knrOpen and brace == 0:
            if hidesHere(frames, hidden):
              findings.add(path, tokens[nameAt].line, "5.3",
                "identifier '" & hidden & "' hides an outer declaration", true)
            pending.incl(hidden)
          else:
            if hidden in frames[^1].params or hidesOuter(frames, hidden):
              findings.add(path, tokens[nameAt].line, "5.3",
                "identifier '" & hidden & "' hides an outer declaration", true)
            frames[^1].names.incl(hidden)
      inc paren
    elif text == ")" or text == "]":
      if paren > 0:
        dec paren
    elif text == "for" and paren == 0 and not (interiors.len > 0 and brace >= interiors[^1]):
      let stmtEnd = skipStmt(tokens, i, tokens.len)
      let open = sig(tokens, i + 1, tokens.len)
      if open < tokens.len and tokens[open].text == "(":
        let close = matchDelim(tokens, open, "(", ")")
        if close > open:
          var depth = 0
          var names = initHashSet[string]()
          var k = open + 1
          while k < close:
            if tokens[k].kind == tkPp:
              inc k
              continue
            let part = tokens[k].text
            if part == "(" or part == "[":
              if depth == 0 and part == "(":
                var nameAt = parenDecl(tokens, k)
                if nameAt < 0:
                  nameAt = parenTypedef(tokens, k, frames)
                if nameAt >= 0:
                  let hidden = tokens[nameAt].text
                  if hidesHere(frames, hidden):
                    findings.add(path, tokens[nameAt].line, "5.3",
                      "identifier '" & hidden & "' hides an outer declaration", true)
                  names.incl(hidden)
              inc depth
            elif (part == ")" or part == "]") and depth > 0:
              dec depth
            elif depth == 0 and part == ";":
              break
            elif depth == 0 and tokens[k].kind == tkIdent and not isKeyword(part) and
                (objectDecl(tokens, k) or laterDeclarator(tokens, k)):
              if hidesHere(frames, part):
                findings.add(path, tokens[k].line, "5.3",
                  "identifier '" & part & "' hides an outer declaration", true)
              names.incl(part)
            inc k
          if names.len > 0:
            frames.add(HideFrame(names: names, params: initHashSet[string](),
              tags: initHashSet[string](), typedefs: initHashSet[string](), pp: @[], tagPp: @[], tdPp: @[], until: stmtEnd))
    elif paren == 0 and tokens[i].kind == tkIdent and not isKeyword(text) and
        i + 1 < tokens.len and tokens[i + 1].text == "(" and
        not (interiors.len > 0 and brace >= interiors[^1]):
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close >= 0:
        let tail = declaratorTail(tokens, close)
        if hasSpecifier(tokens, i) or tail == "{" or tail == "knr":
          if hidesOuter(frames, text):
            findings.add(path, tokens[i].line, "5.3",
              "identifier '" & text & "' hides an outer declaration", true)
          frames[^1].names.incl(text)
          if tail == "knr":
            knrOpen = true
            pending = initHashSet[string]()
          elif tail == "{":
            pending = initHashSet[string]()
            for param in typedParams(tokens, i + 1, close):
              if param.name in frames[^1].names or hidesOuter(frames, param.name):
                findings.add(path, param.line, "5.3",
                  "identifier '" & param.name & "' hides an outer declaration", true)
              pending.incl(param.name)
            citeParenParamHide(findings, path, tokens, i + 1, close, frames, pending, true)
          else:
            for param in typedParams(tokens, i + 1, close):
              if param.name in frames[^1].names or hidesOuter(frames, param.name):
                findings.add(path, param.line, "5.3",
                  "identifier '" & param.name & "' hides an outer declaration", true)
            var drop = initHashSet[string]()
            citeParenParamHide(findings, path, tokens, i + 1, close, frames, drop, false)
    elif paren == 0 and tokens[i].kind == tkIdent and not isKeyword(text) and
        not (interiors.len > 0 and brace >= interiors[^1]) and tagDecl(tokens, i):
      if hidesTag(frames, text):
        findings.add(path, tokens[i].line, "5.3",
          "identifier '" & text & "' hides an outer declaration", true)
      frames[^1].tags.incl(text)
    elif paren == 0 and tokens[i].kind == tkIdent and not isKeyword(text) and
        enumAt.len > 0 and brace == enumAt[^1]:
      let prev = prevSig(tokens, i - 1)
      if prev < 0 or tokens[prev].text in ["{", ",", "="]:
        if hidesHere(frames, text):
          findings.add(path, tokens[i].line, "5.3",
            "identifier '" & text & "' hides an outer declaration", true)
        frames[^1].names.incl(text)
    elif paren == 0 and tokens[i].kind == tkIdent and not isKeyword(text) and
        not (interiors.len > 0 and brace >= interiors[^1]) and
        (objectDecl(tokens, i) or laterDeclarator(tokens, i)):
      if knrOpen and brace == 0:
        if hidesHere(frames, text):
          findings.add(path, tokens[i].line, "5.3",
            "identifier '" & text & "' hides an outer declaration", true)
        pending.incl(text)
      else:
        if text in frames[^1].params or hidesOuter(frames, text):
          findings.add(path, tokens[i].line, "5.3",
            "identifier '" & text & "' hides an outer declaration", true)
        frames[^1].names.incl(text)
    inc i

proc macroClash(macros: Table[string, string], name: string): string =
  ## The macro this identifier is not distinct from, or "".
  if name.len == 0 or isKeyword(name):
    return ""
  if name in macros:
    return name
  if name.len > 31:
    let key = name[0 ..< 31]
    for macroName in macros.keys:
      if macroName != name and macroName.len > 31 and macroName[0 ..< 31] == key:
        return macroName
  ""

proc citeMacroClash(findings: var seq[Finding], path: string, tokens: seq[Tok],
                     macros: Table[string, string], at: int) =
  let other = macroClash(macros, tokens[at].text)
  if other.len == 0:
    return
  let text = if other == tokens[at].text:
      "identifier '" & tokens[at].text & "' is also a macro"
    else:
      "identifier '" & tokens[at].text & "' shares its first 31 characters with a macro"
  findings.add(path, tokens[at].line, "5.5", text, true)

proc citeMacroName(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 5.5. An identifier declared in this file whose spelling,
  ## or first 31 characters, matches a macro in this file. A macro from
  ## another file, and a difference only in case, stay not decided.
  ## `int (name)`, `int (name)(void)`, and `int (name(...))` are that name.
  var macros = initTable[string, string]()
  for tok in tokens:
    if tok.kind != tkPp:
      continue
    let name = defineName(tok.text)
    if name.len > 0 and name notin macros:
      macros[name] = name
  if macros.len == 0:
    return
  var brace = 0
  var paren = 0
  var enumAt: seq[int] = @[]
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text == "(" or text == "[":
      if text == "(" and paren == 0:
        var nameAt = parenDecl(tokens, i)
        if nameAt < 0:
          nameAt = parenFuncParam(tokens, i)
        if nameAt < 0:
          nameAt = parenFuncNested(tokens, i)
        if nameAt >= 0:
          citeMacroClash(findings, path, tokens, macros, nameAt)
      inc paren
    elif text == ")" or text == "]":
      if paren > 0:
        dec paren
    elif text == "{":
      inc brace
      if opensEnum(tokens, i):
        enumAt.add(brace)
    elif text == "}":
      if enumAt.len > 0 and enumAt[^1] == brace:
        enumAt.setLen(enumAt.len - 1)
      if brace > 0:
        dec brace
    elif text in ["struct", "union", "enum"] and paren == 0:
      let nameAt = sig(tokens, i + 1, tokens.len)
      if nameAt < tokens.len and tokens[nameAt].kind == tkIdent and
          not isKeyword(tokens[nameAt].text):
        let after = sig(tokens, nameAt + 1, tokens.len)
        if after < tokens.len and tokens[after].text in ["{", ";"]:
          citeMacroClash(findings, path, tokens, macros, nameAt)
    elif tokens[i].kind == tkIdent and not isKeyword(text):
      var decl = objectDecl(tokens, i) or laterDeclarator(tokens, i)
      if not decl and paren == 0 and i + 1 < tokens.len and tokens[i + 1].text == "(":
        let close = matchDelim(tokens, i + 1, "(", ")")
        if close >= 0:
          let tail = declaratorTail(tokens, close)
          decl = hasSpecifier(tokens, i) or tail == "{" or tail == "knr"
      if not decl and paren == 0 and i + 1 < tokens.len and tokens[i + 1].text == ":":
        let prev = prevSig(tokens, i - 1)
        decl = prev < 0 or tokens[prev].text in [";", "{", "}"]
      if not decl and enumAt.len > 0 and brace == enumAt[^1] and paren == 0:
        let prev = prevSig(tokens, i - 1)
        decl = prev < 0 or tokens[prev].text in ["{", ",", "="]
      if decl:
        citeMacroClash(findings, path, tokens, macros, i)
    inc i

proc repeatObject(tokens: seq[Tok], nameAt: int): bool =
  ## An object name in a block. `int *name`, `int name[N]`, `int a, *name`,
  ## and `int a, name[N]` count. A following `(` is a function.
  if objectDecl(tokens, nameAt) or laterDeclarator(tokens, nameAt):
    return true
  if nameAt + 1 < tokens.len and tokens[nameAt + 1].text == "(":
    return false
  var k = nameAt - 1
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    dec k
  if k < 0:
    return false
  if tokens[k].text == ",":
    var depth = 0
    while k >= 0:
      let text = tokens[k].text
      if text == ")" or text == "]":
        inc depth
      elif text == "(" or text == "[":
        if depth == 0:
          return false
        dec depth
      elif depth == 0 and text in [";", "{", "}"]:
        return false
      elif depth == 0 and text in declSpecs:
        return true
      dec k
    return false
  let spec = tokens[k].text
  if spec in ["struct", "union", "enum"]:
    return false
  spec in declWords or spec in ["extern", "static", "auto", "register", "inline"]

proc parenRepeat(tokens: seq[Tok], openAt: int): int =
  ## The name in `int (name)` or `int a, (name)`, with stars and brackets.
  ## A function declarator stays unseen.
  result = parenDecl(tokens, openAt)
  if result >= 0:
    return
  let grouped = parenObject(tokens, openAt)
  if grouped.nameAt < 0:
    return
  let close = matchDelim(tokens, openAt, "(", ")")
  if close < 0:
    return
  let nxt = sig(tokens, close + 1, tokens.len)
  if nxt < tokens.len and tokens[nxt].text == "(" and not grouped.star:
    return
  var k = openAt - 1
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    dec k
  if k < 0 or tokens[k].text != ",":
    return
  var depth = 0
  while k >= 0:
    let text = tokens[k].text
    if text == ")" or text == "]":
      inc depth
    elif text == "(" or text == "[":
      if depth == 0:
        return
      dec depth
    elif depth == 0 and text in [";", "{", "}"]:
      return
    elif depth == 0 and text in declSpecs:
      return grouped.nameAt
    dec k

proc parenFuncDecl(tokens: seq[Tok], openAt: int): bool =
  ## `int (name)` or `int (*name)` when a parameter list follows the group.
  let grouped = parenObject(tokens, openAt)
  if grouped.nameAt < 0:
    return false
  var k = openAt - 1
  while k >= 0 and tokens[k].text in ["*", "const", "volatile", "restrict"]:
    dec k
  if k < 0:
    return false
  let spec = tokens[k].text
  if spec in ["struct", "union", "enum"]:
    return false
  spec in declWords or spec in ["extern", "static", "auto", "register", "inline", "typedef"]

proc citeDupParams(findings: var seq[Finding], path: string, tokens: seq[Tok],
    openAt, closeAt: int, bare: bool) =
  ## Two parameters of one function with the same name. A call is not a
  ## declaration. `bare` reads K&R names in the `(...)`. A repeated declaration
  ## between `)` and `{` stays unseen.
  var seen = initHashSet[string]()
  template note(name: string, line: int) =
    if name in seen:
      findings.add(path, line, "5.2",
        "identifier '" & name & "' is declared again", true)
    else:
      seen.incl(name)
  for param in typedParams(tokens, openAt, closeAt):
    note(param.name, param.line)
  if bare:
    var depth = 0
    var idents: seq[tuple[name: string, line: int]] = @[]
    var typed = false
    for k in openAt + 1 ..< closeAt:
      if tokens[k].kind == tkPp:
        continue
      let text = tokens[k].text
      if text == "(" or text == "[":
        inc depth
      elif (text == ")" or text == "]") and depth > 0:
        dec depth
      elif depth == 0 and text == ",":
        if not typed and idents.len == 1 and not isKeyword(idents[0].name):
          note(idents[0].name, idents[0].line)
        idents.setLen(0)
        typed = false
      elif depth == 0 and tokens[k].kind == tkIdent:
        idents.add((text, tokens[k].line))
        if isKeyword(text) or idents.len > 1:
          typed = true
    if not typed and idents.len == 1 and not isKeyword(idents[0].name):
      note(idents[0].name, idents[0].line)
  var depth = 0
  var k = openAt + 1
  while k < closeAt:
    let text = tokens[k].text
    if text == "(" or text == "[":
      if depth == 0 and text == "(":
        let close = matchDelim(tokens, k, "(", ")")
        if close > k and close < closeAt:
          let grouped = parenObject(tokens, k)
          if grouped.nameAt >= 0:
            var nxt = close + 1
            if nxt < closeAt and tokens[nxt].text == "(":
              let params = matchDelim(tokens, nxt, "(", ")")
              if params > nxt and params < closeAt:
                if grouped.star:
                  note(tokens[grouped.nameAt].text, tokens[grouped.nameAt].line)
                k = params + 1
                continue
            note(tokens[grouped.nameAt].text, tokens[grouped.nameAt].line)
            k = close + 1
            continue
      inc depth
    elif (text == ")" or text == "]") and depth > 0:
      dec depth
    inc k

proc citeRepeat(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 5.2. The same object name declared twice in one block.
  ## `int (name)` and `int a, (name)` are that name. `int name, name` is that name.
  ## `int *name` and `int name[N]` are that name, including after a comma.
  ## Two parameters of one function are that name.
  ## Two members of one struct or union are that name. A nested struct keeps
  ## its own names. A file-scope object, a tag, and a function declarator stay quiet.
  var brace = 0
  var paren = 0
  var knr = false
  var knrNames = initHashSet[string]()
  var scopes: seq[HashSet[string]] = @[]
  scopes.add(initHashSet[string]())
  var ppStack: seq[PpNames] = @[]
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      let word = directiveWord(tokens[i].text)
      if word in ["if", "ifdef", "ifndef", "else", "elif", "elifdef", "elifndef", "endif"]:
        if scopes.len > 0:
          branchNames(ppStack, scopes[^1], word)
      inc i
      continue
    let text = tokens[i].text
    if text == "{":
      knr = false
      inc brace
      scopes.add(initHashSet[string]())
    elif text == "}":
      if brace > 0:
        dec brace
      if scopes.len > 1:
        scopes.setLen(scopes.len - 1)
    elif text == "(":
      if paren == 0:
        let prev = prevSig(tokens, i - 1)
        if prev >= 0 and tokens[prev].text == ")":
          let opened = matchParenBack(tokens, prev)
          if opened >= 0 and parenFuncDecl(tokens, opened):
            let listClose = matchDelim(tokens, i, "(", ")")
            if listClose > i:
              citeDupParams(findings, path, tokens, i, listClose, false)
      if paren == 0 and (brace > 0 or knr):
        let nameAt = parenRepeat(tokens, i)
        if nameAt >= 0:
          let hidden = tokens[nameAt].text
          if knr and brace == 0:
            if hidden in knrNames:
              findings.add(path, tokens[nameAt].line, "5.2",
                "identifier '" & hidden & "' is declared again", true)
            else:
              knrNames.incl(hidden)
          elif hidden in scopes[^1]:
            findings.add(path, tokens[nameAt].line, "5.2",
              "identifier '" & hidden & "' is declared again", true)
          else:
            scopes[^1].incl(hidden)
      inc paren
    elif text == ")":
      if paren > 0:
        dec paren
    elif paren == 0 and tokens[i].kind == tkIdent and not isKeyword(text) and
        i + 1 < tokens.len and tokens[i + 1].text == "(":
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close > i and hasSpecifier(tokens, i):
        let tail = declaratorTail(tokens, close)
        if tail == "{" or tail == "knr" or tail in [";", ","]:
          if tail == "knr":
            knr = true
            knrNames = initHashSet[string]()
          citeDupParams(findings, path, tokens, i + 1, close, tail == "knr")
    elif paren == 0 and brace > 0 and tokens[i].kind == tkIdent and not isKeyword(text) and
        repeatObject(tokens, i):
      if text in scopes[^1]:
        findings.add(path, tokens[i].line, "5.2",
          "identifier '" & text & "' is declared again", true)
      else:
        scopes[^1].incl(text)
    elif knr and brace == 0 and paren == 0 and tokens[i].kind == tkIdent and
        not isKeyword(text) and repeatObject(tokens, i):
      if text in knrNames:
        findings.add(path, tokens[i].line, "5.2",
          "identifier '" & text & "' is declared again", true)
      else:
        knrNames.incl(text)
    inc i

proc citeTagAgain(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 5.7. Two definitions of one tag in this file.
  ## A forward declaration and another file stay quiet.
  var count = initCountTable[string]()
  var defs: seq[tuple[line: int, key: string]] = @[]
  var i = 0
  while i < tokens.len:
    if tokens[i].text in ["struct", "union", "enum"]:
      let name = sig(tokens, i + 1, tokens.len)
      if name < tokens.len and tokens[name].kind == tkIdent and not isKeyword(tokens[name].text):
        let after = sig(tokens, name + 1, tokens.len)
        if after < tokens.len and tokens[after].text == "{":
          let key = tokens[i].text & " " & tokens[name].text
          count.inc(key)
          defs.add((tokens[name].line, key))
    inc i
  for def in defs:
    if count[def.key] > 1:
      findings.add(path, def.line, "5.7",
        "tag '" & def.key & "' is defined again", true)

proc citeDisagree(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 8.3 and CERT DCL40-C. Same-file declarations whose
  ## parameter counts differ. Types and another file stay not decided.
  var seen = initTable[string, seq[tuple[line: int, n: int, variadic: bool]]]()
  var i = 0
  while i + 1 < tokens.len:
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text) and tokens[i + 1].text == "(":
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close >= 0:
        let tail = declaratorTail(tokens, close)
        if tail == "{" or tail == "knr" or (tail in [";", ","] and hasSpecifier(tokens, i)):
          let arity = paramArity(tokens, i + 1, close)
          if arity.ok:
            var rows = seen.getOrDefault(tokens[i].text)
            rows.add((tokens[i].line, arity.n, arity.variadic))
            seen[tokens[i].text] = rows
    inc i
  for name, rows in seen:
    if rows.len < 2:
      continue
    var differ = false
    for row in rows:
      if row.n != rows[0].n or row.variadic != rows[0].variadic:
        differ = true
    if differ:
      let text = "declaration of '" & name & "' disagrees"
      for row in rows:
        findings.add(path, row.line, "8.3", text, true)
        findings.add(path, row.line, "DCL40-C", text, true)

proc useBeforeDecl(tokens: seq[Tok], fromAt, nameAt: int, name: string): int =
  ## A use of name in this block before any declaration of it, or -1.
  result = -1
  var j = fromAt
  while j < nameAt:
    if tokens[j].kind == tkIdent and tokens[j].text == name:
      if objectDecl(tokens, j):
        return -1
      let prev = prevSig(tokens, j - 1)
      let member = prev >= 0 and tokens[prev].text in [".", ">", "struct", "union", "enum"]
      let label = j + 1 < tokens.len and tokens[j + 1].text == ":"
      if not member and not label:
        return j
    inc j

proc citeLateDecl(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## CERT DCL31-C. A name used in a block before its declaration there.
  ## A nested brace and a file-scope name stay not decided.
  var brace = 0
  var paren = 0
  var interiors: seq[int] = @[]
  var starts: seq[int] = @[]
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text == "{":
      let record = opensRecord(tokens, i)
      inc brace
      if record:
        interiors.add(brace)
      else:
        starts.add(i)
    elif text == "}":
      if interiors.len > 0 and interiors[^1] == brace:
        interiors.setLen(interiors.len - 1)
      elif starts.len > 0:
        starts.setLen(starts.len - 1)
      if brace > 0:
        dec brace
    elif text == "(":
      inc paren
    elif text == ")":
      if paren > 0:
        dec paren
    elif paren == 0 and brace > 0 and tokens[i].kind == tkIdent and not isKeyword(text) and
        objectDecl(tokens, i) and not (interiors.len > 0 and brace >= interiors[^1]) and
        starts.len > 0:
      let use = useBeforeDecl(tokens, starts[^1] + 1, i, text)
      if use >= 0:
        findings.add(path, tokens[use].line, "DCL31-C",
          "identifier '" & text & "' is used before it is declared", true)
    inc i

proc envResult(name: string): bool =
  name in ["getenv", "setlocale", "localeconv", "strerror"]

proc plainDigits(text: string): bool =
  result = text.len > 0
  for ch in text:
    if ch < '0' or ch > '9':
      return false

proc subscriptBase(tokens: seq[Tok], closeAt: int): tuple[baseAt: int, sub: string] =
  ## `name[digits]` ending at `]`. A second subscript, or an index that
  ## is not a decimal literal, is empty.
  result = (baseAt: -1, sub: "")
  if closeAt < 0 or tokens[closeAt].text != "]":
    return
  var depth = 0
  var openAt = -1
  for k in countdown(closeAt, 0):
    if tokens[k].text == "]":
      inc depth
    elif tokens[k].text == "[":
      dec depth
      if depth == 0:
        openAt = k
        break
  if openAt < 1 or openAt + 2 != closeAt:
    return
  if tokens[openAt + 1].kind != tkNum or not plainDigits(tokens[openAt + 1].text):
    return
  let nameAt = prevSig(tokens, openAt - 1)
  if nameAt < 0 or tokens[nameAt].kind != tkIdent or isKeyword(tokens[nameAt].text):
    return
  let earlier = prevSig(tokens, nameAt - 1)
  if earlier >= 0 and tokens[earlier].text == "]":
    return
  result = (baseAt: nameAt, sub: "[" & tokens[openAt + 1].text & "]")

proc parenIsCall(tokens: seq[Tok], openAt: int): bool =
  ## An identifier or a keyword sits immediately before `(`.
  if openAt > 0:
    let before = prevSig(tokens, openAt - 1)
    if before >= 0 and tokens[before].kind == tkIdent:
      return true
  false

proc unwrapMemberParen(tokens: seq[Tok], closeAt: int): int =
  ## The identifier immediately before `)` when that `)` closes one pair.
  ## A call, a keyword such as `sizeof`, and a pair that does not end on
  ## an identifier are -1. `((name))` ends on `)`, so it is -1.
  result = -1
  let openAt = matchingOpen(tokens, closeAt)
  if openAt < 0 or parenIsCall(tokens, openAt):
    return
  let nameAt = prevSig(tokens, closeAt - 1)
  if nameAt <= openAt or tokens[nameAt].kind != tkIdent or
      isKeyword(tokens[nameAt].text):
    return
  result = nameAt

proc parenSubscript(tokens: seq[Tok], closeAt: int): tuple[baseAt: int, sub: string] =
  ## `(name)[digits]` ending at `]`. A call, two pairs, a name index,
  ## and a second subscript are empty.
  result = (baseAt: -1, sub: "")
  if closeAt < 0 or tokens[closeAt].text != "]":
    return
  var depth = 0
  var openAt = -1
  for k in countdown(closeAt, 0):
    if tokens[k].text == "]":
      inc depth
    elif tokens[k].text == "[":
      dec depth
      if depth == 0:
        openAt = k
        break
  if openAt < 1 or openAt + 2 != closeAt:
    return
  if tokens[openAt + 1].kind != tkNum or not plainDigits(tokens[openAt + 1].text):
    return
  let closeParen = prevSig(tokens, openAt - 1)
  if closeParen < 0 or tokens[closeParen].text != ")":
    return
  let nameAt = unwrapMemberParen(tokens, closeParen)
  if nameAt < 0:
    return
  let earlier = prevSig(tokens, nameAt - 1)
  if earlier >= 0 and tokens[earlier].text == "]":
    return
  result = (baseAt: nameAt, sub: "[" & tokens[openAt + 1].text & "]")

proc memberHop(tokens: seq[Tok], at: int): tuple[baseAt: int, arrow: bool, sub: string, refused: bool] =
  ## The name immediately before `at` in `name.field`, `name[digits].field`,
  ## `(name).field`, `(name.mid).field`, `(name[digits]).field`,
  ## `(name)[digits].field`, or `name->field`. `refused` means
  ## a `.` or `->` was present and the base is not a member. The caller
  ## drops the whole chain, so `((name)).field` does not keep `field`.
  result = (baseAt: -1, arrow: false, sub: "", refused: false)
  if at < 0:
    return
  let op = prevSig(tokens, at - 1)
  if op < 0:
    return
  var arrow = false
  var baseAt = -1
  if tokens[op].text == ".":
    baseAt = prevSig(tokens, op - 1)
  elif tokens[op].text == ">" and op > 0 and tokens[op - 1].text == "-":
    arrow = true
    baseAt = prevSig(tokens, op - 2)
  else:
    return
  if baseAt < 0:
    result.refused = true
    return
  var sub = ""
  if tokens[baseAt].text == ")":
    let closeAt = baseAt
    let inside = prevSig(tokens, closeAt - 1)
    if inside >= 0 and tokens[inside].text == "]":
      let skipped = subscriptBase(tokens, inside)
      let openAt = matchingOpen(tokens, closeAt)
      if skipped.baseAt < 0 or openAt < 0 or parenIsCall(tokens, openAt):
        result.refused = true
        return
      baseAt = skipped.baseAt
      sub = skipped.sub
    else:
      let nameAt = unwrapMemberParen(tokens, closeAt)
      if nameAt < 0:
        result.refused = true
        return
      baseAt = nameAt
  elif tokens[baseAt].text == "]":
    let skipped = subscriptBase(tokens, baseAt)
    if skipped.baseAt >= 0:
      baseAt = skipped.baseAt
      sub = skipped.sub
    else:
      let wrapped = parenSubscript(tokens, baseAt)
      if wrapped.baseAt < 0:
        result.refused = true
        return
      baseAt = wrapped.baseAt
      sub = wrapped.sub
  elif tokens[baseAt].kind != tkIdent or isKeyword(tokens[baseAt].text):
    result.refused = true
    return
  result = (baseAt: baseAt, arrow: arrow, sub: sub, refused: false)

proc objectAhead(tokens: seq[Tok], baseAt, fieldAt: int): int =
  ## The token before the outermost object. A `(` whose pair closes
  ## before the field is skipped, so `*(obj).member` and `q = (obj).member`
  ## see the star or the `=`. A pair that wraps the whole chain stays.
  result = prevSig(tokens, baseAt - 1)
  if result >= 0 and tokens[result].text == "(" and fieldAt > baseAt:
    let closeAt = matchDelim(tokens, result, "(", ")")
    if closeAt >= 0 and closeAt < fieldAt:
      result = prevSig(tokens, result - 1)

proc memberStore(tokens: seq[Tok], fieldAt: int): tuple[key: string, deref: bool, baseAt: int] =
  ## `obj.field`, `obj.mid.field`, `obj.nest.mid.field`,
  ## `obj.mid[digits].field`, `(obj).mid.field`, `(obj.mid).field`,
  ## `(obj.mid[digits]).field`, `(obj[digits]).mid.field`, or `->`.
  ## A fourth member is empty. Two pairs around the object, and a call
  ## before the pair, are empty. `deref` is a star written before the
  ## outermost object. `baseAt` is that object.
  result = (key: "", deref: false, baseAt: -1)
  if fieldAt < 0 or tokens[fieldAt].kind != tkIdent or isKeyword(tokens[fieldAt].text):
    return
  var hops: seq[tuple[baseAt: int, arrow: bool, sub: string]] = @[]
  var at = fieldAt
  while hops.len < 4:
    let hop = memberHop(tokens, at)
    if hop.refused:
      return
    if hop.baseAt < 0:
      break
    hops.add((baseAt: hop.baseAt, arrow: hop.arrow, sub: hop.sub))
    at = hop.baseAt
  if hops.len == 0 or hops.len > 3:
    return
  var key = tokens[fieldAt].text
  for hop in hops:
    key = tokens[hop.baseAt].text & hop.sub & (if hop.arrow: "->" else: ".") & key
  let baseAt = hops[^1].baseAt
  let ahead = objectAhead(tokens, baseAt, fieldAt)
  result = (key: key, deref: ahead >= 0 and tokens[ahead].text == "*" and
    not declStar(tokens, ahead), baseAt: baseAt)

proc copiedMember(tokens: seq[Tok], fieldAt: int): string =
  ## The name in `name = obj.field`, `name = obj.mid.field`, or `->`.
  ## A star before the outermost object, and a member on the left, are
  ## not that copy. One extra `(` whose pair closes before the field is
  ## skipped, so `name = ((obj.member[digits]).mid)[digits].field` is
  ## that copy. A third pair around that member is not.
  result = ""
  let got = memberStore(tokens, fieldAt)
  if got.key.len == 0 or got.deref or got.baseAt < 0:
    return
  var eq = objectAhead(tokens, got.baseAt, fieldAt)
  if eq >= 0 and tokens[eq].text == "(" and got.baseAt < fieldAt:
    let closeAt = matchDelim(tokens, eq, "(", ")")
    if closeAt >= 0 and closeAt < fieldAt:
      eq = prevSig(tokens, eq - 1)
  if eq < 1 or tokens[eq].text != "=" or assignEq(tokens, eq) != eq:
    return
  let destAt = prevSig(tokens, eq - 1)
  if destAt < 0 or tokens[destAt].kind != tkIdent or isKeyword(tokens[destAt].text):
    return
  let before = prevSig(tokens, destAt - 1)
  if before >= 0 and tokens[before].text in ["*", ".", ">"]:
    return
  result = tokens[destAt].text

proc parenMember(tokens: seq[Tok], fieldAt: int): tuple[key: string, deref: bool, tail: int, dest: string] =
  ## One pair around `obj.field` or `obj.mid.field`, or a star inside that
  ## pair, and the `->` forms. The `(` sits immediately before the outermost
  ## object. `deref` is a star immediately before the pair, or inside it.
  ## `dest` is the name in `name = (obj.field)`. A star inside is not a
  ## copy. A second pair leaves `)` after the first.
  result = (key: "", deref: false, tail: -1, dest: "")
  let got = memberStore(tokens, fieldAt)
  if got.key.len == 0 or got.baseAt < 0:
    return
  let baseAt = got.baseAt
  if got.deref:
    if baseAt < 1 or tokens[baseAt - 1].text != "*":
      return
    let starAt = baseAt - 1
    if starAt < 1 or tokens[starAt - 1].text != "(":
      return
    if fieldAt + 1 >= tokens.len or tokens[fieldAt + 1].text != ")":
      return
    if matchDelim(tokens, starAt - 1, "(", ")") != fieldAt + 1:
      return
    result = (key: got.key, deref: true, tail: fieldAt + 2, dest: "")
    return
  if baseAt < 1 or tokens[baseAt - 1].text != "(":
    return
  if fieldAt + 1 >= tokens.len or tokens[fieldAt + 1].text != ")":
    return
  let openAt = baseAt - 1
  if matchDelim(tokens, openAt, "(", ")") != fieldAt + 1:
    return
  var deref = false
  if openAt > 0 and tokens[openAt - 1].text == "*" and
      not declStar(tokens, openAt - 1):
    deref = true
  var dest = ""
  if not deref:
    let eq = prevSig(tokens, openAt - 1)
    if eq >= 1 and tokens[eq].text == "=" and assignEq(tokens, eq) == eq:
      let destAt = prevSig(tokens, eq - 1)
      if destAt >= 0 and tokens[destAt].kind == tkIdent and
          not isKeyword(tokens[destAt].text):
        let before = prevSig(tokens, destAt - 1)
        if not (before >= 0 and tokens[before].text in ["*", ".", ">"]):
          dest = tokens[destAt].text
  result = (key: got.key, deref: deref, tail: fieldAt + 2, dest: dest)

proc outerStar(tokens: seq[Tok], closeAt: int): bool =
  ## A dereference `*` sits immediately before the `(` that `)` closes.
  result = false
  if closeAt < 0 or closeAt >= tokens.len or tokens[closeAt].text != ")":
    return
  var depth = 0
  var openAt = -1
  for k in countdown(closeAt, 0):
    if tokens[k].text == ")":
      inc depth
    elif tokens[k].text == "(":
      dec depth
      if depth == 0:
        openAt = k
        break
  if openAt <= 0:
    return
  result = tokens[openAt - 1].text == "*" and not declStar(tokens, openAt - 1)

proc parenKey(tokens: seq[Tok], callAt: int): string =
  ## `(obj.field) = callee`, `((obj.field)) = callee`, and the `->` forms.
  ## A third pair, and a star inside the parentheses, are not this store.
  result = ""
  let eq = prevSig(tokens, callAt - 1)
  if eq < 1 or tokens[eq].text != "=" or assignEq(tokens, eq) != eq:
    return
  var close = prevSig(tokens, eq - 1)
  if close < 1 or tokens[close].text != ")":
    return
  let inner = prevSig(tokens, close - 1)
  if inner >= 0 and tokens[inner].text == ")":
    close = inner
  let fieldAt = prevSig(tokens, close - 1)
  if fieldAt < 0 or tokens[fieldAt].kind != tkIdent or isKeyword(tokens[fieldAt].text):
    return
  let wrapped = parenMember(tokens, fieldAt)
  if wrapped.key.len == 0 or wrapped.deref:
    return
  if wrapped.tail == eq or (wrapped.tail + 1 == eq and
      tokens[wrapped.tail].text == ")" and not outerStar(tokens, wrapped.tail)):
    result = wrapped.key

proc memberKey(tokens: seq[Tok], callAt: int): string =
  ## `obj.field = callee` or `obj->field = callee`. A star before the object
  ## is a dereference, not a store of the pointer.
  result = ""
  let eq = prevSig(tokens, callAt - 1)
  if eq < 1 or tokens[eq].text != "=" or assignEq(tokens, eq) != eq:
    return
  let got = memberStore(tokens, prevSig(tokens, eq - 1))
  if got.deref:
    return
  result = got.key

proc dropEnvKey(held: var Table[string, string], prefix: string) =
  var dropMem: seq[string] = @[]
  for key in held.keys:
    if key == prefix or key.startsWith(prefix & ".") or
        key.startsWith(prefix & "->") or key.startsWith(prefix & "["):
      dropMem.add(key)
  for key in dropMem:
    held.del(key)

proc citeEnvWrite(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## CERT ENV30-C. A write through a pointer stored from getenv, setlocale,
  ## localeconv, or strerror on this straight line. `q = p` keeps the fact.
  ## `obj.member[i] =` and `*obj.member =` are that write, and so is `->`.
  ## `q = obj.member` and `q = obj->member` keep the fact. One pair of
  ## parentheses is that member. `(obj.member) = callee` keeps the fact,
  ## and so does `->`. `(*obj.member) =` is that write. A star on the
  ## member does not keep the fact. One pair around that subscript is the
  ## same write. A second pair around a store is that store. A third pair
  ## is not. `obj.mid.member` and `obj->mid.member` are that member.
  ## One pair around that chain is the same member. `obj.mid[digits].member`
  ## is that member. `obj.nest.mid.member` is that member. A name index,
  ## a second subscript, and a fourth member are not. `(obj).mid.member`
  ## and `(obj.mid).member` are that member, and so is `->`. Two pairs
  ## around the object, and a call before that pair, are not. Assigning
  ## the object, `(obj)`, the middle member, `(obj).mid`, or the member,
  ## drops it. `(obj.mid[digits]).member` and `(obj[digits]).mid.member`
  ## are that member. A name index and a second subscript inside the
  ## parentheses are not. `obj.member->mid[digits].field` is that member,
  ## and so is `obj->member->mid[digits].field`. A name index and a second
  ## subscript on that member are not. `obj[digits].member->mid[digits].field`
  ## is that member, and so is `(obj)[digits]`. A name as either index is not.
  ## `obj.member[digits]->mid[digits].field` is that member, and so is `->`.
  ## A name as the first index is not. `obj.member.mid[digits].field` is
  ## that member, and so is `obj->member.mid[digits].field`. A name index
  ## there is not. `obj.member[digits].mid.field` is that member. A name
  ## as that index is not. `obj.member[digits].mid[digits].field` is that
  ## member. A name as either index is not. `obj[digits].member.mid.field`
  ## is that member, and so is `(obj)[digits]`. A name index is not. A
  ## fourth member, including `obj[digits].a.b.c`, is not.
  ## `obj[digits]->member.mid.field` is that member. A name index, and
  ## `obj[digits]->a.b.c`, are not. `obj[digits]->mid[digits].field` is
  ## that member. A name as either index is not.
  ## `obj[digits]->member->mid[digits].field` is that member. A name as
  ## either index is not. `obj[digits]->member[digits].mid[digits].field`
  ## is that member. A name as any index is not.
  ## `obj[digits].member[digits].mid[digits].field` is that member. A name
  ## as any index is not. `(obj.member)[digits].mid[digits].field` and
  ## `(obj.member[digits]).mid[digits].field` are that member, and so is
  ## `->`. A name as either index is not.
  ## `(obj).member[digits].mid[digits].field` is that member, and so is
  ## `(obj)->`. A name as either index is not.
  ## `(obj.member[digits].mid[digits].field)` is that member, and so is
  ## `(obj->member[digits].mid[digits].field)`. Two pairs around that
  ## chain are not. A name as either index is not.
  ## `(obj.member[digits].mid[digits]).field` is that member, and so is
  ## `(obj->member[digits].mid[digits]).field`. Two pairs around that
  ## subscript are not. A name as either index is not.
  ## `(obj.member[digits].mid)[digits].field` is that member, and so is
  ## `(obj->member[digits].mid)[digits].field`. Two pairs around that
  ## member are not. A name as either index is not.
  ## `(*obj.member[digits].mid[digits].field) =` is that write, and so is
  ## `(*obj->member[digits].mid[digits].field) =`, including `[0]`. A copy
  ## of that star is not. Two pairs around that star are not. A name as
  ## either index is not.
  ## `((obj.member[digits].mid[digits].field)[digits]) =` is that write,
  ## and so is `->`. A third pair around that subscript is not. A name
  ## as either index is not.
  ## `((obj.member[digits].mid[digits]).field[digits]) =` is that write,
  ## and so is `->`. A third pair around that subscript is not. A name
  ## as either index is not.
  ## `*(obj.member[digits].mid[digits]).field[digits] =` is that write,
  ## and so is `->`. Two pairs around that member are not. A name as
  ## either index is not.
  ## `*((obj.member[digits].mid[digits]).field[digits]) =` is that write,
  ## and so is `->`. A third pair around that subscript is not. A name
  ## as either index is not.
  ## `*((obj.member[digits].mid[digits]).field) =` is that write, and so
  ## is `->`. Two pairs around that star are not. A name as either index
  ## is not.
  ## `*(obj.member[digits].mid)[digits].field[digits] =` is that write,
  ## and so is `->`. Two pairs around that member are not. A name as
  ## either index is not.
  ## `*((obj.member[digits].mid)[digits].field[digits]) =` is that write,
  ## and so is `->`. A third pair around that subscript is not. A name
  ## as either index is not.
  ## `*((obj.member[digits].mid)[digits].field) =` is that write, and so
  ## is `->`. Two pairs around that star are not. A name as either index
  ## is not.
  ## `name = ((obj.member[digits].mid[digits]).field)` keeps that pointer,
  ## and so does `->`. Three pairs around that copy are not. A star before
  ## the outer pair is not. A name as either index is not.
  ## `name = ((obj.member[digits].mid)[digits].field)` keeps that pointer,
  ## and so does `->`. Three pairs around that copy are not. A star before
  ## the outer pair is not. A name as either index is not.
  ## `name = ((obj.member)[digits].mid[digits].field)` keeps that pointer,
  ## and so does `->`. Three pairs around that copy are not. A star before
  ## the outer pair is not. A name as either index is not.
  ## `name = ((obj).member[digits].mid[digits].field)` keeps that pointer,
  ## and so does `(obj)->`. Three pairs around that copy are not. A star
  ## before the outer pair is not. A name as either index is not.
  ## `name = ((obj.member[digits]).mid[digits].field)` keeps that pointer,
  ## and so does `->`. Three pairs around that copy are not. A star before
  ## the outer pair is not. A name as either index is not.
  ## `name = (obj.member[digits]).mid[digits].field` keeps that pointer,
  ## and so does `->`. A star before that pair is not. A name as either
  ## index is not.
  ## `name = ((obj.member[digits]).mid)[digits].field` keeps that pointer,
  ## and so does `->`. Three pairs around that member are not. A star
  ## before the outer pair is not. A name as either index is not.
  ## `name = ((obj).member[digits].mid)[digits].field` keeps that pointer,
  ## and so does `(obj)->`. Three pairs around that member are not. A
  ## star before the outer pair is not. A name as either index is not.
  ## `name = ((obj.member)[digits].mid)[digits].field` keeps that pointer,
  ## and so does `->`. Three pairs around that member are not. A star
  ## before the outer pair is not. A name as either index is not.
  var brace = 0
  var paren = 0
  var held = initTable[string, string]()
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      held.clear()
      inc i
      continue
    let text = tokens[i].text
    if text == "{":
      inc brace
      inc i
      continue
    if text == "}":
      if brace > 0:
        dec brace
      if brace == 0:
        held.clear()
      inc i
      continue
    if text == "(":
      if paren == 0 and i > 0 and tokens[i - 1].kind == tkIdent and envResult(tokens[i - 1].text):
        let dest = callDest(tokens, i - 1)
        if dest.len > 0:
          held[dest] = tokens[i - 1].text
        else:
          let mem = memberKey(tokens, i - 1)
          if mem.len > 0:
            held[mem] = tokens[i - 1].text
          else:
            let wrapped = parenKey(tokens, i - 1)
            if wrapped.len > 0:
              held[wrapped] = tokens[i - 1].text
      inc paren
      inc i
      continue
    if text == ")":
      if paren > 0:
        dec paren
      inc i
      continue
    if paren != 0 or brace == 0:
      if paren != 0 and brace > 0 and tokens[i].kind == tkIdent and
          not isKeyword(text):
        let wrapped = parenMember(tokens, i)
        if wrapped.key.len > 0 and wrapped.tail < tokens.len:
          let nxt = tokens[wrapped.tail].text
          if nxt == "=" and assignEq(tokens, wrapped.tail) == wrapped.tail and
              not wrapped.deref:
            dropEnvKey(held, wrapped.key)
          elif nxt == ")" and not wrapped.deref and
              wrapped.tail + 1 < tokens.len and
              tokens[wrapped.tail + 1].text == "=" and
              assignEq(tokens, wrapped.tail + 1) == wrapped.tail + 1 and
              not outerStar(tokens, wrapped.tail):
            dropEnvKey(held, wrapped.key)
          elif wrapped.key in held and nxt in [";", ","] and
              wrapped.dest.len > 0:
            held[wrapped.dest] = held[wrapped.key]
          elif wrapped.key in held and nxt == "[":
            let endb = matchDelim(tokens, wrapped.tail, "[", "]")
            if endb > i:
              var eqAt = endb + 1
              if eqAt < tokens.len and tokens[eqAt].text == ")":
                var depth = 0
                var openAt = -1
                for k in countdown(eqAt, 0):
                  if tokens[k].text == ")":
                    inc depth
                  elif tokens[k].text == "(":
                    dec depth
                    if depth == 0:
                      openAt = k
                      break
                if openAt >= 0 and eqAt + 1 < tokens.len:
                  eqAt = eqAt + 1
              if eqAt < tokens.len and assignEq(tokens, eqAt) == eqAt:
                findings.add(path, tokens[i].line, "ENV30-C",
                  "pointer from '" & held[wrapped.key] & "' is written", true)
          elif wrapped.key in held and wrapped.deref and
              assignEq(tokens, wrapped.tail) == wrapped.tail:
            findings.add(path, tokens[i].line, "ENV30-C",
              "pointer from '" & held[wrapped.key] & "' is written", true)
        elif i + 1 < tokens.len and tokens[i + 1].text == "[":
          let got = memberStore(tokens, i)
          if got.key.len > 0 and got.key in held:
            let endb = matchDelim(tokens, i + 1, "[", "]")
            if endb > i:
              var eqAt = endb + 1
              if eqAt < tokens.len and tokens[eqAt].text == ")":
                var depth = 0
                var openAt = -1
                for k in countdown(eqAt, 0):
                  if tokens[k].text == ")":
                    inc depth
                  elif tokens[k].text == "(":
                    dec depth
                    if depth == 0:
                      openAt = k
                      break
                if openAt >= 0 and eqAt + 1 < tokens.len:
                  eqAt = eqAt + 1
              if eqAt < tokens.len and assignEq(tokens, eqAt) == eqAt:
                findings.add(path, tokens[i].line, "ENV30-C",
                  "pointer from '" & held[got.key] & "' is written", true)
        elif i + 1 < tokens.len and tokens[i + 1].text == ")" and
            i + 2 < tokens.len and assignEq(tokens, i + 2) == i + 2 and
            outerStar(tokens, i + 1):
          let got = memberStore(tokens, i)
          if got.key.len > 0 and got.key in held:
            findings.add(path, tokens[i].line, "ENV30-C",
              "pointer from '" & held[got.key] & "' is written", true)
        elif i + 1 < tokens.len and tokens[i + 1].text == ")" and
            i + 2 < tokens.len and tokens[i + 2].text in [";", ","] and
            not outerStar(tokens, i + 1):
          let got = memberStore(tokens, i)
          if got.key.len > 0 and not got.deref and got.key in held:
            let openAt = matchingOpen(tokens, i + 1)
            if openAt > 0:
              let eq = prevSig(tokens, openAt - 1)
              if eq >= 1 and tokens[eq].text == "=" and
                  assignEq(tokens, eq) == eq:
                let destAt = prevSig(tokens, eq - 1)
                if destAt >= 0 and tokens[destAt].kind == tkIdent and
                    not isKeyword(tokens[destAt].text):
                  let before = prevSig(tokens, destAt - 1)
                  if not (before >= 0 and tokens[before].text in ["*", ".", ">"]):
                    held[tokens[destAt].text] = held[got.key]
        if i > 0 and tokens[i - 1].text == "(" and
            i + 1 < tokens.len and tokens[i + 1].text == ")" and
            i + 2 < tokens.len and tokens[i + 2].text == "=" and
            assignEq(tokens, i + 2) == i + 2 and
            not (i > 1 and tokens[i - 2].text == "*" and
              not declStar(tokens, i - 2)):
          var dropObj: seq[string] = @[]
          for key in held.keys:
            if key.startsWith(text & ".") or key.startsWith(text & "->"):
              dropObj.add(key)
          for key in dropObj:
            held.del(key)
      inc i
      continue
    if text in ["if", "for", "while", "do", "switch", "goto", "return",
                "break", "continue", "case", "default"]:
      held.clear()
      inc i
      continue
    if tokens[i].kind == tkIdent and not isKeyword(text):
      let prev = prevSig(tokens, i - 1)
      let star = prev >= 0 and tokens[prev].text == "*"
      if text in held:
        if star and i + 1 < tokens.len and assignEq(tokens, i + 1) == i + 1:
          findings.add(path, tokens[i].line, "ENV30-C",
            "pointer from '" & held[text] & "' is written", true)
        elif i + 1 < tokens.len and tokens[i + 1].text == "[":
          let endb = matchDelim(tokens, i + 1, "[", "]")
          if endb > i and endb + 1 < tokens.len and assignEq(tokens, endb + 1) == endb + 1:
            findings.add(path, tokens[i].line, "ENV30-C",
              "pointer from '" & held[text] & "' is written", true)
      if not star and i + 1 < tokens.len and tokens[i + 1].text == "=" and
          assignEq(tokens, i + 1) == i + 1:
        if i + 3 < tokens.len and tokens[i + 2].kind == tkIdent and
            not isKeyword(tokens[i + 2].text) and
            tokens[i + 3].text in [";", ","] and tokens[i + 2].text in held:
          held[text] = held[tokens[i + 2].text]
        elif text in held:
          held.del(text)
        var dropMem: seq[string] = @[]
        for key in held.keys:
          if key.startsWith(text & ".") or key.startsWith(text & "->"):
            dropMem.add(key)
        for key in dropMem:
          held.del(key)
      let got = memberStore(tokens, i)
      if got.key.len > 0:
        let nxt = if i + 1 < tokens.len: tokens[i + 1].text else: ""
        if nxt == "=" and assignEq(tokens, i + 1) == i + 1 and not got.deref:
          dropEnvKey(held, got.key)
        elif got.key in held:
          if nxt in [";", ","] and not got.deref:
            let dest = copiedMember(tokens, i)
            if dest.len > 0:
              held[dest] = held[got.key]
          elif nxt == "[":
            let endb = matchDelim(tokens, i + 1, "[", "]")
            if endb > i and endb + 1 < tokens.len and assignEq(tokens, endb + 1) == endb + 1:
              findings.add(path, tokens[i].line, "ENV30-C",
                "pointer from '" & held[got.key] & "' is written", true)
          elif nxt == "=" and got.deref and assignEq(tokens, i + 1) == i + 1:
            findings.add(path, tokens[i].line, "ENV30-C",
              "pointer from '" & held[got.key] & "' is written", true)
    inc i

proc identUses(path: string, tokens: seq[Tok]): seq[NameUse]

include certrows
include misrarows

proc fileNames*(path, src: string): tuple[words: seq[NameUse], macros: seq[MacroDef]] =
  ## Ordinary names and macro definitions of one file, for 2.3 and 2.5.
  let tokens = lex(src)
  (nameWords(path, tokens), macroDefs(path, tokens))

proc check*(path, src: string): tuple[findings: seq[Finding], funcs: seq[FuncBody], tags: seq[TagRef], typedefs: seq[TypedefRef], objs: seq[ExtObj], uses: seq[NameUse], ignored: seq[IgnoredCall]] =
  resetNear()
  let tokens = lex(src)
  var findings: seq[Finding] = @[]
  var ignored: seq[IgnoredCall] = @[]
  citeHeaderGuard(findings, path, tokens)
  citeDistinctMacros(findings, path, tokens)
  citeIfOne(findings, path, tokens)
  citeConditionals(findings, path, tokens)
  citePrototypes(findings, path, tokens)
  citeCommas(findings, path, tokens)
  citeFlexible(findings, path, tokens)
  citeFamSyntax(findings, path, tokens)
  citeZeroDiv(findings, path, tokens)
  citeUnsigned(findings, path, tokens)
  citeShifts(findings, path, tokens)
  citeTrigraphs(findings, path, src)
  citeStaticBound(findings, path, tokens)
  citeLexical(findings, path, src)
  citeInline(findings, path, tokens)
  citeBoolSwitch(findings, path, tokens)
  citeBoolCtrl(findings, path, tokens)
  citeNest(findings, path, tokens)
  citeExternArray(findings, path, tokens)
  citeEnumDup(findings, path, tokens)
  citeMacros(findings, path, tokens)
  citeStringAssign(findings, path, tokens)
  citeAssignUse(findings, path, tokens)
  citeLogical(findings, path, tokens)
  citeSizeof(findings, path, tokens)
  citeSelectionAssign(findings, path, tokens)
  citeMacroDirective(findings, path, tokens)
  citeUnseq(findings, path, tokens)
  citeInitList(findings, path, tokens)
  citeBitField(findings, path, tokens)
  citeDesignators(findings, path, tokens)
  citeAggregate(findings, path, tokens)
  citeImplicitInt(findings, path, tokens)
  citeFileDeref(findings, path, tokens)
  citeConstCast(findings, path, tokens)
  citeLocaleStore(findings, path, tokens)
  citeArity(findings, path, tokens)
  citeUsedReturn(findings, ignored, path, tokens)
  citeSelfAssign(findings, path, tokens)
  citeArrayBound(findings, path, tokens)
  citeVla(findings, path, tokens)
  citeFnCast(findings, path, tokens)
  citePtrInt(findings, path, tokens)
  citeVoidArith(findings, path, tokens)
  citeFromVoid(findings, path, tokens)
  citeObjPtr(findings, path, tokens)
  citeFloatPtr(findings, path, tokens)
  citePtrArith(findings, path, tokens)
  citeNullConst(findings, path, tokens)
  citeStrWidth(findings, path, tokens)
  citeStrRoom(findings, path, tokens)
  citeRepeat(findings, path, tokens)
  citeHide(findings, path, tokens)
  citeMacroName(findings, path, tokens)
  citeTagAgain(findings, path, tokens)
  citeDisagree(findings, path, tokens)
  citeLateDecl(findings, path, tokens)
  citeEnvWrite(findings, path, tokens)
  citeIncludes(findings, path, tokens)
  citeMacroSemi(findings, path, tokens)
  citeCert(findings, path, tokens)
  citeMisra(findings, path, src, tokens)
  var sawCode = false
  for tok in tokens:
    if tok.kind == tkPp:
      let header = headerOf(tok.text)
      if header.len > 0:
        let hit = headerRule(baseHeader(header))
        if hit.isSome:
          findings.add(path, tok.line, hit.get.id, "header <" & baseHeader(header) & ">", true)
        if sawCode:
          findings.add(path, tok.line, "20.1", "include after code: " & header, true)
      let defined = defineName(tok.text)
      if defined.len > 0 and isKeyword(defined):
        findings.add(path, tok.line, "20.4", "macro hides keyword " & defined, true)
      if defined.len > 0 and reservedName(defined):
        findings.add(path, tok.line, "DCL37-C", "reserved macro '" & defined & "'", true)
        findings.add(path, tok.line, "21.1", "reserved macro '" & defined & "'", true)
      let removed = undefName(tok.text)
      if removed.len > 0:
        findings.add(path, tok.line, "20.5", "undef '" & removed & "'", false)
        if reservedName(removed):
          findings.add(path, tok.line, "21.1", "reserved macro '" & removed & "'", true)
      citeDirective(findings, path, tok.line, tok.text)
      continue
    if tok.kind == tkNum and isOctal(tok.text):
      findings.add(path, tok.line, "7.1", "octal constant " & tok.text, true)
    if tok.kind == tkNum and badSuffix(tok.text):
      findings.add(path, tok.line, "7.3", "lowercase L in " & tok.text, true)
      findings.add(path, tok.line, "DCL16-C", "lowercase L in " & tok.text, true)
    if tok.kind == tkIdent and tok.text == "restrict":
      findings.add(path, tok.line, "8.14", "restrict", true)
    if tok.kind == tkIdent and tok.text == "union":
      findings.add(path, tok.line, "19.2", "union", false)
    if tok.kind == tkIdent:
      let hit = useRule(tok.text)
      if hit.isSome:
        findings.add(path, tok.line, hit.get.id, hit.get.what & " '" & tok.text & "'", true)
    sawCode = true

  var funcs: seq[FuncBody] = @[]
  var knownTd = initHashSet[string]()
  var ppTd: seq[PpNames] = @[]
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      let word = directiveWord(tokens[i].text)
      if word in ["if", "ifdef", "ifndef", "else", "elif", "elifdef", "elifndef", "endif"]:
        branchNames(ppTd, knownTd, word)
      inc i
      continue
    if tokens[i].text == "typedef":
      for tdAt in typedefDeclNames(tokens, i):
        knownTd.incl(tokens[tdAt].text)
    var nameAt = -1
    var paramOpen = -1
    var defAt = -1
    if tokens[i].text == "(" and i > 0 and tokens[i - 1].text in knownTd:
      let grouped = parenTypedefParam(tokens, i, knownTd)
      if grouped >= 0:
        let groupClose = matchDelim(tokens, i, "(", ")")
        let tail = if groupClose >= 0: sig(tokens, groupClose + 1, tokens.len) else: -1
        if tail >= 0 and tail < tokens.len and tokens[tail].text == "(":
          nameAt = grouped
          paramOpen = tail
      if nameAt < 0:
        let nested = parenTypedefNested(tokens, i, knownTd)
        if nested >= 0:
          let groupClose = matchDelim(tokens, i, "(", ")")
          let after = if groupClose >= 0: sig(tokens, groupClose + 1, tokens.len) else: -1
          let params = sig(tokens, nested + 1, tokens.len)
          if params < tokens.len and tokens[params].text == "(" and
              after >= 0 and after < tokens.len and tokens[after].text == "{":
            nameAt = nested
            paramOpen = params
            defAt = after
    elif tokens[i].text == "(" and i > 0 and tokens[i - 1].kind == tkIdent and
        not isKeyword(tokens[i - 1].text):
      nameAt = i - 1
      paramOpen = i
    elif tokens[i].text == "(":
      let grouped = parenFuncParam(tokens, i)
      if grouped >= 0:
        let groupClose = matchDelim(tokens, i, "(", ")")
        let tail = if groupClose >= 0: sig(tokens, groupClose + 1, tokens.len) else: -1
        if tail >= 0 and tail < tokens.len and tokens[tail].text == "(":
          nameAt = grouped
          paramOpen = tail
      if nameAt < 0:
        let nested = parenFuncNested(tokens, i)
        if nested >= 0:
          let groupClose = matchDelim(tokens, i, "(", ")")
          let after = if groupClose >= 0: sig(tokens, groupClose + 1, tokens.len) else: -1
          let params = sig(tokens, nested + 1, tokens.len)
          if params < tokens.len and tokens[params].text == "(" and
              after >= 0 and after < tokens.len and tokens[after].text == "{":
            nameAt = nested
            paramOpen = params
            defAt = after
    if nameAt >= 0:
      let name = tokens[nameAt].text
      let close = matchDelim(tokens, paramOpen, "(", ")")
      var nxt = if defAt >= 0: defAt elif close >= 0: close + 1 else: -1
      while nxt >= 0 and nxt < tokens.len and tokens[nxt].kind == tkPp and defAt < 0:
        inc nxt
      let isDef = not isKeyword(name) and close >= 0 and nxt >= 0 and nxt < tokens.len and tokens[nxt].text == "{"
      if isDef and reservedName(name):
        findings.add(path, tokens[nameAt].line, "DCL37-C", "reserved function '" & name & "'", true)
      if isDef:
        let finish = matchDelim(tokens, nxt, "{", "}")
        if finish < 0:
          break
        var calls: seq[string] = @[]
        var seen = initHashSet[string]()
        var returns = 0
        for inner in tokens[nxt + 1 ..< finish]:
          if inner.text == "return":
            inc returns
          if inner.text == "goto":
            findings.add(path, inner.line, "15.1", "goto", false)
        var j = nxt + 1
        while j < finish:
          if tokens[j].text == "(" and tokens[j - 1].kind == tkIdent and not isKeyword(tokens[j - 1].text):
            let callee = tokens[j - 1].text
            let hit = callRule(callee)
            if hit.isSome:
              var label = hit.get.what & " '" & callee & "'"
              if hit.get.extra.len > 0:
                label = hit.get.extra & ", " & label
              findings.add(path, tokens[j - 1].line, hit.get.id, label, true)
            for cert in certForCall(callee):
              findings.add(path, tokens[j - 1].line, cert.id, cert.detail & " '" & callee & "'", true)
            if callee == "free":
              let argClose = matchDelim(tokens, j, "(", ")")
              if argClose > j and freeOfAddress(tokens, j, argClose):
                let text = "free of a non-allocated object"
                findings.add(path, tokens[j - 1].line, "MEM34-C", text, true)
                findings.add(path, tokens[j - 1].line, "22.2", text, true)
            if ignoresResult(callee) and resultIgnored(tokens, j - 1, j):
              findings.add(path, tokens[j - 1].line, "ERR33-C", "ignored return '" & callee & "'", true)
            let slot = formatSlot(callee)
            if slot >= 0:
              let span = argSpan(tokens, j, slot)
              if not literalFormat(tokens, span.lo, span.hi):
                findings.add(path, tokens[j - 1].line, "FIO30-C",
                  "format is not a string literal '" & callee & "'", true)
            if callee notin seen:
              seen.incl(callee)
              calls.add(callee)
          inc j
        if returns > 1:
          findings.add(path, tokens[nameAt].line, "15.5", name & " returns in " & $returns & " places", false)
        if returns == 0 and returnsValue(tokens, nameAt):
          findings.add(path, tokens[nameAt].line, "MSC37-C", name & " has no return", true)
        if returnsValue(tokens, nameAt):
          var k = nxt + 1
          while k < finish:
            if tokens[k].text == "return":
              let expr = sig(tokens, k + 1, finish)
              if expr < finish and tokens[expr].text == ";":
                var nth = 0
                var prev = k - 1
                while prev >= 0 and tokens[prev].line == tokens[k].line:
                  if tokens[prev].text == "return":
                    inc nth
                  dec prev
                if not gapHasChar(src, tokens[k].line, tokens[expr].line, nth):
                  findings.add(path, tokens[k].line, "17.4", "return has no expression", true)
            inc k
        citeBraceBody(findings, path, tokens, nxt + 1, finish)
        citeElseIf(findings, path, tokens, nxt + 1, finish)
        citeSwitchDecl(findings, path, tokens, nxt + 1, finish)
        citeSwitches(findings, path, src, tokens, nxt + 1, finish)
        citeParams(findings, path, tokens, paramOpen, close, nxt + 1, finish)
        citeArraySizeof(findings, path, tokens, paramOpen, close, nxt + 1, finish)
        citeSpuriousWake(findings, path, tokens, nxt + 1, finish)
        citeNull(findings, path, tokens, nxt + 1, finish)
        citeKnown(findings, path, tokens, nxt + 1, finish)
        citeUninit(findings, path, tokens, nxt + 1, finish)
        citeFreed(findings, path, tokens, nxt + 1, finish)
        citeClosed(findings, path, tokens, nxt + 1, finish)
        citeStale(findings, path, tokens, nxt + 1, finish)
        citeDangling(findings, path, tokens, paramOpen, close, nxt + 1, finish)
        citeParamMod(findings, path, tokens, paramOpen, close, nxt + 1, finish)
        citeFlow(findings, path, tokens, nxt + 1, finish)
        citeLoops(findings, path, tokens, nxt + 1, finish)
        citeReach(findings, path, tokens, nxt + 1, finish)
        citeInvariant(findings, path, tokens, nxt + 1, finish)
        citeFloatFor(findings, path, tokens, nxt + 1, finish)
        citeCharIo(findings, path, tokens, paramOpen, finish)
        var external = true
        var spec = paramOpen - 1
        var specDepth = 0
        while spec > 0:
          dec spec
          let word = tokens[spec].text
          if specDepth == 0 and (word == ";" or word == "{" or word == "}"):
            break
          if word == ")" or word == "]":
            inc specDepth
          elif (word == "(" or word == "[") and specDepth > 0:
            dec specDepth
          elif specDepth == 0 and word == "static":
            external = false
        funcs.add FuncBody(path: path, line: tokens[nameAt].line, name: name,
          calls: calls, external: external, returns: returnsValue(tokens, nameAt))
        i = finish + 1
        continue
    inc i
  mirrorCert(findings)
  (findings, funcs, tagRefs(path, tokens), typedefRefs(path, tokens), extObjs(path, tokens), identUses(path, tokens), ignored)

proc samePrefix*(funcs: seq[FuncBody]): seq[Finding] =
  ## MISRA C:2012 5.1. External function names that share their first 31
  ## characters and then differ. static is internal. An object is not seen.
  var group = initTable[string, seq[FuncBody]]()
  for fn in funcs:
    if fn.external:
      var key = fn.name
      if key.len > 31:
        key = key[0 ..< 31]
      group.mgetOrPut(key, @[]).add(fn)
  for key, items in group:
    var names = initHashSet[string]()
    for fn in items:
      names.incl(fn.name)
    if names.len > 1:
      for fn in items:
        result.add Finding(path: fn.path, line: fn.line, rule: "5.1",
          text: "external '" & fn.name & "' shares its first 31 characters",
          required: true)

proc uniqueExternal*(funcs: seq[FuncBody], objs: seq[ExtObj]): seq[Finding] =
  ## MISRA C:2012 5.8. External definitions whose names are not unique.
  ## The first 31 characters are the name. A static function, an `extern`
  ## declaration with no initializer, and tentative definitions of one object
  ## in one file stay quiet. `int (name)` is that object. A `static` one
  ## stays quiet here. `int (name)(void)` and `int (name(void))` are that
  ## function. A typedef name before the parentheses stays not decided.
  type Row = object
    path: string
    line: int
    name: string
    isFunc: bool
    tentative: bool
    live: bool
  var group = initTable[string, seq[Row]]()
  for fn in funcs:
    if fn.external:
      var key = fn.name
      if key.len > 31:
        key = key[0 ..< 31]
      group.mgetOrPut(key, @[]).add(Row(path: fn.path, line: fn.line, name: fn.name,
        isFunc: true, tentative: false, live: false))
  for obj in objs:
    if obj.internal:
      continue
    var key = obj.name
    if key.len > 31:
      key = key[0 ..< 31]
    group.mgetOrPut(key, @[]).add(Row(path: obj.path, line: obj.line, name: obj.name,
      isFunc: false, tentative: obj.tentative, live: obj.live))
  for _, rows in group:
    var names = initHashSet[string]()
    var paths = initHashSet[string]()
    var funcsN = 0
    var defs = 0
    var live = false
    for row in rows:
      names.incl(row.name)
      paths.incl(row.path)
      if row.isFunc:
        inc funcsN
      elif not row.tentative:
        inc defs
      if row.live:
        live = true
    let clash = names.len > 1 or paths.len > 1 or funcsN > 1 or
      (funcsN > 0 and rows.len > funcsN) or (defs > 1 and live)
    if clash:
      for row in rows:
        result.add Finding(path: row.path, line: row.line, rule: "5.8",
          text: "external '" & row.name & "' is not unique", required: true)

proc uniqueInternal*(funcs: seq[FuncBody], objs: seq[ExtObj]): seq[Finding] =
  ## MISRA C:2012 5.9. Static file-scope definitions whose names are not unique.
  ## The first 31 characters are the name. An external definition, a block-scope
  ## static, and tentative definitions of one object in one file stay quiet.
  ## `static int (name)` is that object. `static int (name)(void)` and
  ## `static int (name(void))` are that function. A typedef name before the
  ## parentheses stays not decided.
  type Row = object
    path: string
    line: int
    name: string
    isFunc: bool
    tentative: bool
    live: bool
  var group = initTable[string, seq[Row]]()
  for fn in funcs:
    if not fn.external:
      var key = fn.name
      if key.len > 31:
        key = key[0 ..< 31]
      group.mgetOrPut(key, @[]).add(Row(path: fn.path, line: fn.line, name: fn.name,
        isFunc: true, tentative: false, live: false))
  for obj in objs:
    if not obj.internal:
      continue
    var key = obj.name
    if key.len > 31:
      key = key[0 ..< 31]
    group.mgetOrPut(key, @[]).add(Row(path: obj.path, line: obj.line, name: obj.name,
      isFunc: false, tentative: obj.tentative, live: obj.live))
  for _, rows in group:
    var names = initHashSet[string]()
    var paths = initHashSet[string]()
    var funcsN = 0
    var defs = 0
    var live = false
    for row in rows:
      names.incl(row.name)
      paths.incl(row.path)
      if row.isFunc:
        inc funcsN
      elif not row.tentative:
        inc defs
      if row.live:
        live = true
    let clash = names.len > 1 or paths.len > 1 or funcsN > 1 or
      (funcsN > 0 and rows.len > funcsN) or (defs > 1 and live)
    if clash:
      for row in rows:
        result.add Finding(path: row.path, line: row.line, rule: "5.9",
          text: "static '" & row.name & "' is not unique", required: false)

proc usedAcross*(funcs: seq[FuncBody], ignored: seq[IgnoredCall]): seq[Finding] =
  ## MISRA C:2012 17.7 for an external function defined in another file that
  ## was passed. A static function is not visible there. A void definition
  ## of the same name keeps the call quiet.
  var nonvoid = initHashSet[string]()
  var voids = initHashSet[string]()
  for fn in funcs:
    if not fn.external:
      continue
    if fn.returns:
      nonvoid.incl(fn.name)
    else:
      voids.incl(fn.name)
  for call in ignored:
    if call.name in nonvoid and call.name notin voids:
      result.add Finding(path: call.path, line: call.line, rule: "17.7",
        text: "return value of '" & call.name & "' is not used", required: true)

proc identUses(path: string, tokens: seq[Tok]): seq[NameUse] =
  for tok in tokens:
    if tok.kind == tkIdent and not isKeyword(tok.text):
      result.add NameUse(path: path, name: tok.text)

proc oneFile*(funcs: seq[FuncBody], objs: seq[ExtObj], uses: seq[NameUse]): seq[Finding] =
  ## MISRA C:2012 8.7. An external function or object whose name appears in
  ## only one of the files passed. One file is not enough to decide. `main`
  ## is quiet. A static definition is quiet.
  var files = initHashSet[string]()
  var where = initTable[string, seq[string]]()
  for item in uses:
    files.incl(item.path)
    if item.name notin where:
      where[item.name] = @[item.path]
    elif item.path notin where[item.name]:
      where[item.name].add(item.path)
  for fn in funcs:
    files.incl(fn.path)
  for obj in objs:
    files.incl(obj.path)
  if files.len < 2:
    return
  var cited = initHashSet[string]()
  for fn in funcs:
    if not fn.external or fn.name == "main":
      continue
    let spots = if fn.name in where: where[fn.name].len else: 0
    let key = fn.path & "\0" & fn.name
    if spots <= 1 and key notin cited:
      cited.incl(key)
      result.add Finding(path: fn.path, line: fn.line, rule: "8.7",
        text: "external '" & fn.name & "' is referenced in one file", required: false)
  for obj in objs:
    if obj.internal:
      continue
    let spots = if obj.name in where: where[obj.name].len else: 0
    let key = obj.path & "\0" & obj.name
    if spots <= 1 and key notin cited:
      cited.incl(key)
      result.add Finding(path: obj.path, line: obj.line, rule: "8.7",
        text: "external '" & obj.name & "' is referenced in one file", required: false)

proc dupDefs*(funcs: seq[FuncBody]): seq[Finding] =
  ## MISRA C:2012 8.6. An external function defined more than once
  ## in the files that were passed. static has internal linkage.
  var count = initCountTable[string]()
  for fn in funcs:
    if fn.external:
      count.inc(fn.name)
  for fn in funcs:
    if fn.external and count[fn.name] > 1:
      result.add Finding(path: fn.path, line: fn.line, rule: "8.6",
        text: "external '" & fn.name & "' has another definition", required: true)

proc recursive*(funcs: seq[FuncBody]): seq[Finding] =
  ## Each function that sits on a direct-call cycle, once.
  var byName = initTable[string, seq[int]]()
  for i, fn in funcs:
    byName.mgetOrPut(fn.name, @[]).add(i)
  var mark = newSeq[int](funcs.len)
  var stack: seq[int] = @[]
  var onCycle = initHashSet[int]()

  proc targets(callee: string): seq[int] =
    byName.getOrDefault(callee)

  proc visit(node: int) =
    mark[node] = 1
    stack.add(node)
    for callee in funcs[node].calls:
      for nxt in targets(callee):
        if mark[nxt] == 1:
          let at = stack.find(nxt)
          if at >= 0:
            for k in at ..< stack.len:
              onCycle.incl(stack[k])
        elif mark[nxt] == 0:
          visit(nxt)
    discard stack.pop()
    mark[node] = 2

  for i in 0 ..< funcs.len:
    if mark[i] == 0:
      visit(i)
  var ids = newSeq[int]()
  for id in onCycle:
    ids.add(id)
  ids.sort()
  for id in ids:
    result.add Finding(path: funcs[id].path, line: 0, rule: "17.2",
      text: funcs[id].name & " is recursive", required: true)
