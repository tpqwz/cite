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

proc ifZeroOrOne(body: string): string =
  ## "ok" when the literal is 0 or 1, "bad" when it is another integer,
  ## "near" when it is not one literal.
  var s = stripDirectiveNote(body)
  if s.len >= 3 and s[0] == '(' and s[^1] == ')':
    var depth = 0
    var wraps = true
    for i, c in s:
      if c == '(':
        inc depth
      elif c == ')':
        dec depth
        if depth == 0 and i != s.len - 1:
          wraps = false
    if wraps and depth == 0:
      s = s[1 .. ^2].strip()
  while s.len > 0 and s[^1] in {'u', 'U', 'l', 'L'}:
    s.setLen(s.len - 1)
  if s.len == 0:
    return "near"
  var base = 10
  var digits = s
  if s.len > 2 and s[0] == '0' and s[1] in {'x', 'X'}:
    base = 16
    digits = s[2 .. ^1]
  elif s.len > 1 and s[0] == '0':
    base = 8
    digits = s
  if digits.len == 0:
    return "near"
  var value = 0
  var above = false
  for c in digits:
    let d = ifDigit(c, base)
    if d < 0:
      return "near"
    if not above:
      value = value * base + d
      if value > 1:
        above = true
  if above: "bad" else: "ok"

proc citeIfOne(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 20.8. A #if or #elif whose condition is one integer literal
  ## other than 0 or 1. defined() is 0 or 1. Any other expression stays not decided.
  for tok in tokens:
    if tok.kind != tkPp:
      continue
    let word = directiveWord(tok.text)
    if word notin ["if", "elif"]:
      continue
    let rest = stripDirectiveNote(afterDirective(tok.text))
    if definedTest(rest):
      continue
    let kind = ifZeroOrOne(rest)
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
  var depth = 0
  var idents: seq[string] = @[]
  var typed = false
  for k in openAt + 1 ..< closeAt:
    let text = tokens[k].text
    if text == "(" or text == "[":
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

proc arrayParamNames(tokens: seq[Tok], openAt, closeAt: int): seq[string] =
  ## Parameter names whose declarator contains [] at parenthesis depth 0.
  ## `int (*a)[4]` is a pointer. A typedef that hides the brackets is not seen.
  var depth = 0
  var idents: seq[string] = @[]
  var typed = false
  var array = false
  for k in openAt + 1 ..< closeAt:
    let text = tokens[k].text
    if text == "(" or text == "[":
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

proc citeParams(findings: var seq[Finding], path: string, tokens: seq[Tok],
                openAt, closeAt, bodyLo, bodyHi: int) =
  ## MISRA C:2012 2.7. A simple parameter name that never occurs in the body.
  for name in simpleParamNames(tokens, openAt, closeAt):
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
    elif text == "," and stack.len > 0 and brace == stack[^1].braceAt:
      let top = stack[^1]
      if top.kind == pkExpr or (top.kind == pkFor and not forInitIsDecl(tokens, top.openAt, i)):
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
  ## MISRA C:2012 17.8. A simple parameter that is assigned or incremented.
  var names = initHashSet[string]()
  for name in simpleParamNames(tokens, openAt, closeAt):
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

proc mutableCharStar(tokens: seq[Tok], eqAt: int): bool =
  ## The declarator before `=` is `char *` with no const on the char.
  ## `char * const` still points at a mutable char. A typedef is not seen.
  var i = prevSig(tokens, eqAt - 1)
  if i < 0 or tokens[i].kind != tkIdent or isKeyword(tokens[i].text):
    return false
  var reversed: seq[string] = @[]
  i = prevSig(tokens, i - 1)
  while i >= 0:
    let text = tokens[i].text
    if text in [";", "{", "}", ",", "=", "("]:
      break
    reversed.add(text)
    i = prevSig(tokens, i - 1)
  var sawChar = false
  var stars = 0
  var constOnChar = false
  for k in countdown(reversed.len - 1, 0):
    let text = reversed[k]
    if text == "*":
      inc stars
    elif text == "char":
      sawChar = true
    elif text == "const" and stars == 0:
      constOnChar = true
    elif text notin ["static", "extern", "volatile", "signed", "unsigned",
        "auto", "register", "inline", "const"]:
      return false
  sawChar and stars == 1 and not constOnChar

proc citeStringAssign(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 7.4, the declaration. A later assignment stays not decided.
  var i = 0
  while i + 1 < tokens.len:
    if tokens[i].text == "=" and tokens[i + 1].kind == tkStr and
        (i == 0 or tokens[i - 1].text != "=") and
        (i + 2 >= tokens.len or tokens[i + 2].text != "=") and
        mutableCharStar(tokens, i):
      findings.add(path, tokens[i].line, "7.4", "string literal assigned to char *", true)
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

proc citeLogical(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## 13.5, the visible slice. A call on the right stays not decided.
  var i = 0
  while i < tokens.len:
    let kind = logicalKind(tokens, i)
    if kind.len > 0:
      let hi = logicalRhs(tokens, i + 2, kind)
      if argSideEffect(tokens, i + 2, hi, false):
        findings.add(path, tokens[i].line, "13.5", "logical operand has a side effect", true)
      i += 2
    else:
      inc i

proc citeSizeof(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## 13.6. The operand in parentheses. An unparenthesized operand is not seen.
  var i = 0
  while i < tokens.len:
    if tokens[i].text == "sizeof":
      let nxt = sig(tokens, i + 1, tokens.len)
      if nxt < tokens.len and tokens[nxt].text == "(":
        let close = matchDelim(tokens, nxt, "(", ")")
        if close > nxt and argSideEffect(tokens, nxt + 1, close, true):
          findings.add(path, tokens[i].line, "13.6", "sizeof operand has a side effect", true)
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
  ## An empty for-condition is not an expression. A value that folds to a
  ## constant is not seen.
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
      while k < tokens.len and (tokens[k].text == "+" or tokens[k].text == "-"):
        if tokens[k].text == "-":
          neg = not neg
        inc k
      if k < tokens.len and tokens[k].kind == tkNum:
        let lit = literalBits(tokens[k].text)
        if lit.ok and ((neg and lit.value > 0) or lit.value >= 64):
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

proc citeCharIo(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## CERT FIO34-C. getc, getchar, or fgetc stored into a char this function declares.
  ## A typedef, a declaration in another file, and a call through a pointer stay not decided.
  var scopes = @[IoScope(aggregate: false, names: initTable[string, int]())]
  var pending = false
  var paren = 0
  var k = lo
  while k < hi:
    if tokens[k].kind == tkPp:
      inc k
      continue
    let text = tokens[k].text
    if text == "(":
      inc paren
    elif text == ")" and paren > 0:
      dec paren
    elif paren == 0 and text == "{":
      scopes.add(IoScope(aggregate: pending, names: initTable[string, int]()))
      pending = false
    elif paren == 0 and text == "}":
      if scopes.len > 1:
        scopes.setLen(scopes.len - 1)
      pending = false
    elif paren == 0 and text == ";":
      pending = false
    elif paren == 0 and text in ["struct", "union", "enum"]:
      pending = true
    elif text == "char":
      noteChars(scopes, tokens, k, hi)
    elif text in ["getc", "getchar", "fgetc"]:
      citeStore(findings, path, tokens, scopes, k, lo)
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

proc typeBefore(tokens: seq[Tok], at: int): bool =
  if at < 0:
    return false
  let text = tokens[at].text
  if text in declWords or text in ["restrict", "extern", "typedef", "inline", "register", "auto"]:
    return true
  if tokens[at].kind == tkIdent:
    let prev = prevSig(tokens, at - 1)
    return prev >= 0 and tokens[prev].text in ["struct", "union", "enum"]
  false

proc citeNest(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 18.5. Three or more stars before a declarator name.
  ## A typedef, a macro, and parentheses around the star are not seen.
  var i = 0
  while i < tokens.len:
    if tokens[i].text == "*":
      if typeBefore(tokens, prevSig(tokens, i - 1)):
        var stars = 0
        var k = i
        while k < tokens.len and (tokens[k].text == "*" or
            tokens[k].text in ["const", "volatile", "restrict"]):
          if tokens[k].text == "*":
            inc stars
          inc k
        if stars > 2 and k < tokens.len and tokens[k].kind == tkIdent:
          findings.add(path, tokens[i].line, "18.5", "more than two pointer levels", false)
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

proc typedefNameAt(tokens: seq[Tok], start: int): int =
  ## The last declarator name of this typedef, outside braces and parentheses.
  ## `typedef void (*fn)(int)` has no such name and stays not decided.
  result = -1
  var paren = 0
  var k = start + 1
  while k < tokens.len:
    if tokens[k].kind == tkPp:
      inc k
      continue
    let text = tokens[k].text
    if text == "{":
      let close = matchDelim(tokens, k, "{", "}")
      if close < 0:
        return -1
      k = close + 1
      continue
    if text == "(" or text == "[":
      inc paren
    elif (text == ")" or text == "]") and paren > 0:
      dec paren
    elif paren == 0 and text == ";":
      return result
    elif paren == 0 and tokens[k].kind == tkIdent and not isKeyword(text):
      result = k
    inc k
  return -1

proc typedefRefs(path: string, tokens: seq[Tok]): seq[TypedefRef] =
  ## One typedef name. `live` means an earlier declaration of that name is
  ## still visible, so a `#else` arm does not make a second name.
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
      let nameAt = typedefNameAt(tokens, i)
      if nameAt >= 0:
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
proc matchParenBack(tokens: seq[Tok], closeAt: int): int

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

proc extObjs(path: string, tokens: seq[Tok]): seq[ExtObj] =
  ## A file-scope object. `static` is internal linkage. `extern` without an
  ## initializer is not a definition. A second tentative in this file is the
  ## same object, so `live` is only a repeated sighting.
  var seen = initHashSet[string]()
  var seenStatic = initHashSet[string]()
  var pp: seq[PpNames] = @[]
  var ppStatic: seq[PpNames] = @[]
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
      inc i
      continue
    let text = tokens[i].text
    if text == "{":
      knr = false
      inc brace
    elif text == "}":
      if brace > 0:
        dec brace
    elif text == "(" or text == "[":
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
        else:
          dropAtom(flow, name, atNull)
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
  ## `s.x =` writes a member. `s.x +=` and `s->x` do not.
  var k = nameAt + 1
  if k >= hi or tokens[k].text != ".":
    return false
  while k + 1 < hi and tokens[k].text == "." and tokens[k + 1].kind == tkIdent:
    k += 2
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
      noteUninit(findings, path, tokens, j, lo, hi, uninit)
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
    inc j

proc takeLocal(tokens: seq[Tok], start, hi: int, autos, persists: var HashSet[string]): int =
  ## One declaration, from its first specifier through `;`.
  ## `static` and `extern` outlive the block. A tag before `{` is not an object.
  ## A name inside `()` is a function or a nested declarator, and is not taken.
  result = -1
  var paren = 0
  var bracket = 0
  var brace = 0
  var nameAt = -1
  var kept = false
  var j = start
  while j < hi:
    if tokens[j].kind == tkPp:
      inc j
      continue
    let text = tokens[j].text
    if text == "(":
      if paren == 0 and bracket == 0 and brace == 0:
        nameAt = -1
      inc paren
    elif text == ")" and paren > 0:
      dec paren
    elif text == "[":
      inc bracket
    elif text == "]" and bracket > 0:
      dec bracket
    elif text == "{":
      if paren == 0 and bracket == 0 and brace == 0:
        let prev = prevSig(tokens, j - 1)
        if prev < 0 or tokens[prev].text != "=":
          nameAt = -1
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
      elif text == "," or text == ";":
        if nameAt >= 0:
          let name = tokens[nameAt].text
          if kept:
            persists.incl(name)
          else:
            autos.incl(name)
        nameAt = -1
        if text == ";":
          return j + 1
    inc j

proc returnedObject(tokens: seq[Tok], retAt, hi: int): int =
  ## The object of `return &name`, or -1. Wrapping parentheses are allowed.
  ## A member, an element, and any token after the name are quiet.
  result = -1
  var j = retAt + 1
  var paren = 0
  while j < hi and tokens[j].text == "(":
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
  var closed = 0
  while j < hi and closed < paren and tokens[j].text == ")":
    inc closed
    inc j
  if j < hi and tokens[j].text in [".", "[", "-"]:
    return -1
  if j >= hi or tokens[j].text != ";":
    return -1

proc citeDangling(findings: var seq[Finding], path: string, tokens: seq[Tok],
                  openAt, closeAt, bodyLo, bodyHi: int) =
  ## MISRA C:2012 18.6. `return &` of a non-static local or a parameter.
  ## A static or extern object, a member, and an element stay quiet.
  var autos = initHashSet[string]()
  var persists = initHashSet[string]()
  var params = initHashSet[string]()
  for name in simpleParamNames(tokens, openAt, closeAt):
    params.incl(name)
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
        let nxt = takeLocal(tokens, j, bodyHi, autos, persists)
        if nxt > j:
          j = nxt
          continue
    inc j
  j = bodyLo
  while j < bodyHi:
    if tokens[j].text == "return":
      let nameAt = returnedObject(tokens, j, bodyHi)
      if nameAt >= 0:
        let name = tokens[nameAt].text
        if name in params or (name in autos and name notin persists):
          findings.add(path, tokens[j].line, "18.6",
            "address of '" & name & "' outlives it", true)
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
    inc j

proc staleFn(name: string): bool =
  name in ["getenv", "setlocale", "localeconv", "strerror",
           "asctime", "ctime", "gmtime", "localtime"]

proc callDest(tokens: seq[Tok], callAt: int): string =
  ## The name in `name = callee`. A member or a dereference is not that name.
  result = ""
  let eq = prevSig(tokens, callAt - 1)
  if eq < 1 or tokens[eq].text != "=" or assignEq(tokens, eq) != eq:
    return
  let nameAt = prevSig(tokens, eq - 1)
  if nameAt < 0 or tokens[nameAt].kind != tkIdent or isKeyword(tokens[nameAt].text):
    return
  let before = prevSig(tokens, nameAt - 1)
  if before >= 0 and tokens[before].text in [".", ">", "*"]:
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
  var brace = 0
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp:
      inc i
      continue
    let text = tokens[i].text
    if text == "{":
      inc brace
    elif text == "}" and brace > 0:
      dec brace
    elif brace == 0 and tokens[i].kind == tkIdent and not isKeyword(text) and
        i + 1 < tokens.len and tokens[i + 1].text == "(":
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

proc memberPtr(tokens: seq[Tok], nameAt, lo: int): tuple[ok: bool, stars: int, cnst: bool, vol: bool] =
  ## A field `const T *name` or `const T **name`. A const after the star is not seen.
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
      else: messy = true
    elif text == "volatile":
      if stars == 0: vol = true
      else: messy = true
    elif text == "(" or text == "[":
      messy = true
    inc k
  if messy or stars == 0 or not cnst and not vol:
    return
  (ok: true, stars: stars, cnst: cnst, vol: vol)

proc recordStruct(fields: var Table[string, Table[string, tuple[stars: int, cnst: bool, vol: bool]]],
    aliases: var Table[string, string], tokens: seq[Tok], structAt: int) =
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
    if text in ["(", "[", "{"]:
      inc depth
    elif text in [")", "]", "}"] and depth > 0:
      dec depth
    elif depth == 0 and (text == ";" or text == ","):
      memberLo = j + 1
    elif depth == 0 and tokens[j].kind == tkIdent and not isKeyword(text):
      let fact = memberPtr(tokens, j, memberLo)
      if fact.ok and fact.stars >= 1 and fact.stars <= 2:
        fields[key][text] = (stars: fact.stars, cnst: fact.cnst, vol: fact.vol)
    inc j

proc declFact(tokens: seq[Tok], nameAt: int, aliases: Table[string, string]):
    tuple[ok: bool, cnst: bool, vol: bool, stru: string] =
  ## One star. Qualifiers before the star belong to the pointee.
  if nameAt + 1 < tokens.len and tokens[nameAt + 1].text == "(":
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
      else: messy = true
    elif text == "volatile":
      if stars == 0: vol = true
      else: messy = true
    elif text == "(" or text == "[":
      messy = true
    elif tokens[k2].kind == tkIdent and not isKeyword(text):
      typeName = text
    inc k2
  if messy or stars != 1:
    return
  var stru = ""
  if typeName.len > 0 and typeName in aliases:
    stru = aliases[typeName]
  if not cnst and not vol and stru.len == 0:
    return
  (ok: true, cnst: cnst, vol: vol, stru: stru)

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
  ## the parse can name. `sizeof(char *)` stays quiet.
  var fields = initTable[string, Table[string, tuple[stars: int, cnst: bool, vol: bool]]]()
  var aliases = initTable[string, string]()
  var s = 0
  while s < tokens.len:
    if tokens[s].text in ["struct", "union"]:
      recordStruct(fields, aliases, tokens, s)
    inc s
  var brace = 0
  var paren = 0
  var interiors: seq[int] = @[]
  var pending = initTable[string, tuple[cnst: bool, vol: bool, stru: string]]()
  var live = initTable[string, tuple[depth: int, cnst: bool, vol: bool, stru: string]]()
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
      else:
        for name, fact in pending:
          live[name] = (depth: brace, cnst: fact.cnst, vol: fact.vol, stru: fact.stru)
        pending.clear()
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
    elif text == "(":
      inc paren
      let form = castPointee(tokens, i)
      if form.ok:
        var op = form.closeAt + 1
        if op < tokens.len and tokens[op].text == "(":
          let inner = matchDelim(tokens, op, "(", ")")
          if inner > op:
            inc op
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
          if field.len > 0 and base in live and live[base].stru.len > 0 and
              live[base].stru in fields and field in fields[live[base].stru]:
            let fact = fields[live[base].stru][field]
            var level = fact.stars
            if n < tokens.len and tokens[n].text == "[":
              dec level
            if level == 1:
              lostC = fact.cnst and not form.cnst
              lostV = fact.vol and not form.vol
              label = field
          elif field.len == 0 and base in live and
              not (n < tokens.len and tokens[n].text in ["[", ".", "-"]):
            lostC = live[base].cnst and not form.cnst
            lostV = live[base].vol and not form.vol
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
    elif tokens[i].kind == tkIdent and not isKeyword(text):
      let inside = interiors.len > 0 and brace >= interiors[^1]
      if not inside:
        let fact = declFact(tokens, i, aliases)
        if fact.ok:
          let nxt = if i + 1 < tokens.len: tokens[i + 1].text else: ""
          if paren > 0 and nxt in [",", ")"]:
            pending[text] = (cnst: fact.cnst, vol: fact.vol, stru: fact.stru)
          elif paren == 0:
            live[text] = (depth: brace, cnst: fact.cnst, vol: fact.vol, stru: fact.stru)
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
  ## `char *name` or `char * const name`. const or volatile on the char is quiet.
  ## `signed char *` and `char **` stay not decided.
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
  let prev = prevSig(tokens, k - 1)
  prev < 0 or tokens[prev].text notin ["signed", "unsigned", "const", "volatile", ".", ">"]

proc localeStoreFn(name: string): bool =
  name in ["getenv", "setlocale", "localeconv", "strerror"]

proc citeLocaleStore(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 21.19. A store of getenv, setlocale, localeconv, or strerror
  ## into a simple char * whose pointee is not const. A store through * or .
  ## is not that name. asctime and ctime stay on 21.20.
  var brace = 0
  var paren = 0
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
      if i > 0 and tokens[i - 1].kind == tkIdent and localeStoreFn(tokens[i - 1].text):
        let dest = callDest(tokens, i - 1)
        if dest.len > 0 and dest in live:
          findings.add(path, tokens[i - 1].line, "21.19",
            "pointer from '" & tokens[i - 1].text & "' is not const", true)
      inc paren
    elif text == ")":
      if paren > 0:
        dec paren
    elif text == ";":
      pending.setLen(0)
    elif tokens[i].kind == tkIdent and not isKeyword(text) and mutableCharPtr(tokens, i):
      let inside = interiors.len > 0 and brace >= interiors[^1]
      if not inside:
        let nxt = if i + 1 < tokens.len: tokens[i + 1].text else: ""
        if paren > 0 and nxt in [",", ")"]:
          pending.add(text)
        elif paren == 0:
          live[text] = brace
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

proc citeUsedReturn(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 17.7. A call whose value is thrown away, when this file
  ## defines that function with a non-void return. A void function is quiet.
  ## An assignment, a return, and any other use are quiet. A cast to void
  ## still throws the value away. A function this file does not define, and
  ## a call through a pointer, stay not decided.
  var returns = initHashSet[string]()
  var voids = initHashSet[string]()
  var i = 0
  while i + 1 < tokens.len:
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text) and tokens[i + 1].text == "(":
      let close = matchDelim(tokens, i + 1, "(", ")")
      if close >= 0:
        let tail = declaratorTail(tokens, close)
        if tail == "{" or tail == "knr":
          if returnsValue(tokens, i):
            returns.incl(tokens[i].text)
          else:
            voids.incl(tokens[i].text)
    inc i
  i = 0
  while i + 1 < tokens.len:
    if tokens[i].kind == tkIdent and not isKeyword(tokens[i].text) and tokens[i + 1].text == "(":
      let name = tokens[i].text
      if name in returns and name notin voids:
        let close = matchDelim(tokens, i + 1, "(", ")")
        if close >= 0:
          let tail = declaratorTail(tokens, close)
          let decl = tail == "{" or tail == "knr" or
              (tail in [";", ","] and hasSpecifier(tokens, i))
          if not decl and resultIgnored(tokens, i, i + 1):
            findings.add(path, tokens[i].line, "17.7",
              "return value of '" & name & "' is not used", true)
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

proc isPtrDecl(tokens: seq[Tok], nameAt: int): bool =
  ## A declarator with a `*` before the name. A typedef that hides it is quiet.
  ## `*p` as a use has no type word, so it is not a declaration.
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
  ## A pointer hidden by a typedef is not seen.
  var brace = 0
  var paren = 0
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
          if sawStar and zeroAt(tokens, close + 1):
            findings.add(path, tokens[i].line, "11.9",
              "integer zero used as a pointer", true)
      inc paren
    elif text == ")":
      if paren > 0:
        dec paren
    elif text == ";":
      pending.setLen(0)
    elif tokens[i].kind == tkIdent and not isKeyword(text):
      let inside = interiors.len > 0 and brace >= interiors[^1]
      let decl = not inside and isPtrDecl(tokens, i)
      if decl:
        let nxt = if i + 1 < tokens.len: tokens[i + 1].text else: ""
        if paren > 0 and nxt in ["=", ",", ")", ";"]:
          pending.add(text)
        elif paren == 0:
          live[text] = brace
      let prev = prevSig(tokens, i - 1)
      let thru = prev >= 0 and tokens[prev].text in ["*", ".", ">", "&", "["]
      if (decl or (text in live and not thru)) and not inside:
        var hit = false
        if i + 2 < tokens.len and tokens[i + 1].text == "=" and tokens[i + 2].text == "=" and
            zeroAt(tokens, i + 3):
          hit = true
        elif i + 3 < tokens.len and tokens[i + 1].text == "!" and tokens[i + 2].text == "=" and
            zeroAt(tokens, i + 3):
          hit = true
        elif i + 1 < tokens.len and tokens[i + 1].text == "=" and
            assignEq(tokens, i + 1) == i + 1 and zeroAt(tokens, i + 2):
          hit = true
        elif prev > 1 and tokens[prev].text == "=" and tokens[prev - 1].text == "=" and
            zeroAt(tokens, prev - 2):
          hit = true
        elif prev > 1 and tokens[prev].text == "=" and tokens[prev - 1].text == "!" and
            zeroAt(tokens, prev - 2):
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
  var depth = 0
  var idents: seq[tuple[name: string, line: int]] = @[]
  var typed = false
  for k in openAt + 1 ..< closeAt:
    if tokens[k].kind == tkPp:
      continue
    let text = tokens[k].text
    if text == "(" or text == "[":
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
  pp: seq[PpNames]
  until: int

proc hidesOuter(frames: seq[HideFrame], name: string): bool =
  for k in 0 ..< frames.len - 1:
    if name in frames[k].names or name in frames[k].params:
      return true
  false

proc hidesHere(frames: seq[HideFrame], name: string): bool =
  ## Current scope as well as an outer one. Parameters of this frame count.
  if frames.len == 0:
    return false
  if name in frames[^1].names or name in frames[^1].params:
    return true
  hidesOuter(frames, name)

proc citeHide(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 5.3. A declaration in an inner scope hides a name from an
  ## outer scope of this file. A parameter is outer to the function body.
  ## A for-init declarator has its own scope. A member, a tag, a declarator
  ## in parentheses, a name from another file, and a K&R name in the `(...)`
  ## stay not decided.
  var frames: seq[HideFrame] = @[]
  frames.add(HideFrame(names: initHashSet[string](), params: initHashSet[string](),
    pp: @[], until: -1))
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
      inc i
      continue
    let text = tokens[i].text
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
          pp: @[], until: -1))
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
              pp: @[], until: stmtEnd))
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
          else:
            for param in typedParams(tokens, i + 1, close):
              if param.name in frames[^1].names or hidesOuter(frames, param.name):
                findings.add(path, param.line, "5.3",
                  "identifier '" & param.name & "' hides an outer declaration", true)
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

proc citeRepeat(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 5.2. The same object name declared twice in one block.
  ## A parameter, a file-scope object, and a tag stay quiet.
  var brace = 0
  var paren = 0
  var interiors: seq[int] = @[]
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
      let record = opensRecord(tokens, i)
      inc brace
      scopes.add(initHashSet[string]())
      if record:
        interiors.add(brace)
    elif text == "}":
      if interiors.len > 0 and interiors[^1] == brace:
        interiors.setLen(interiors.len - 1)
      if brace > 0:
        dec brace
      if scopes.len > 1:
        scopes.setLen(scopes.len - 1)
    elif text == "(":
      inc paren
    elif text == ")":
      if paren > 0:
        dec paren
    elif paren == 0 and brace > 0 and tokens[i].kind == tkIdent and not isKeyword(text) and
        objectDecl(tokens, i) and not (interiors.len > 0 and brace >= interiors[^1]):
      if text in scopes[^1]:
        findings.add(path, tokens[i].line, "5.2",
          "identifier '" & text & "' is declared again", true)
      else:
        scopes[^1].incl(text)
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

proc citeEnvWrite(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## CERT ENV30-C. A write through a pointer stored from getenv, setlocale,
  ## localeconv, or strerror on this straight line.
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
      inc paren
      inc i
      continue
    if text == ")":
      if paren > 0:
        dec paren
      inc i
      continue
    if paren != 0 or brace == 0:
      inc i
      continue
    if text in ["if", "for", "while", "do", "switch", "goto", "return",
                "break", "continue", "case", "default"]:
      held.clear()
      inc i
      continue
    if tokens[i].kind == tkIdent and not isKeyword(text) and text in held:
      let prev = prevSig(tokens, i - 1)
      let star = prev >= 0 and tokens[prev].text == "*"
      if star and i + 1 < tokens.len and assignEq(tokens, i + 1) == i + 1:
        findings.add(path, tokens[i].line, "ENV30-C",
          "pointer from '" & held[text] & "' is written", true)
      elif i + 1 < tokens.len and tokens[i + 1].text == "[":
        let endb = matchDelim(tokens, i + 1, "[", "]")
        if endb > i and endb + 1 < tokens.len and assignEq(tokens, endb + 1) == endb + 1:
          findings.add(path, tokens[i].line, "ENV30-C",
            "pointer from '" & held[text] & "' is written", true)
      elif not star and i + 1 < tokens.len and tokens[i + 1].text == "=" and
          assignEq(tokens, i + 1) == i + 1:
        held.del(text)
    inc i

proc check*(path, src: string): tuple[findings: seq[Finding], funcs: seq[FuncBody], tags: seq[TagRef], typedefs: seq[TypedefRef], objs: seq[ExtObj]] =
  resetNear()
  let tokens = lex(src)
  var findings: seq[Finding] = @[]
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
  citeUsedReturn(findings, path, tokens)
  citeSelfAssign(findings, path, tokens)
  citeArrayBound(findings, path, tokens)
  citeVla(findings, path, tokens)
  citeFnCast(findings, path, tokens)
  citePtrInt(findings, path, tokens)
  citeVoidArith(findings, path, tokens)
  citeFromVoid(findings, path, tokens)
  citeObjPtr(findings, path, tokens)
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
  var i = 0
  while i < tokens.len:
    if tokens[i].text == "(" and i > 0 and tokens[i - 1].kind == tkIdent:
      let name = tokens[i - 1].text
      let close = matchDelim(tokens, i, "(", ")")
      var nxt = if close >= 0: close + 1 else: -1
      while nxt >= 0 and nxt < tokens.len and tokens[nxt].kind == tkPp:
        inc nxt
      let isDef = not isKeyword(name) and close >= 0 and nxt >= 0 and nxt < tokens.len and tokens[nxt].text == "{"
      if isDef and reservedName(name):
        findings.add(path, tokens[i - 1].line, "DCL37-C", "reserved function '" & name & "'", true)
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
          findings.add(path, tokens[i - 1].line, "15.5", name & " returns in " & $returns & " places", false)
        if returns == 0 and returnsValue(tokens, i - 1):
          findings.add(path, tokens[i - 1].line, "MSC37-C", name & " has no return", true)
        if returnsValue(tokens, i - 1):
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
        citeParams(findings, path, tokens, i, close, nxt + 1, finish)
        citeArraySizeof(findings, path, tokens, i, close, nxt + 1, finish)
        citeSpuriousWake(findings, path, tokens, nxt + 1, finish)
        citeNull(findings, path, tokens, nxt + 1, finish)
        citeUninit(findings, path, tokens, nxt + 1, finish)
        citeFreed(findings, path, tokens, nxt + 1, finish)
        citeClosed(findings, path, tokens, nxt + 1, finish)
        citeStale(findings, path, tokens, nxt + 1, finish)
        citeDangling(findings, path, tokens, i, close, nxt + 1, finish)
        citeParamMod(findings, path, tokens, i, close, nxt + 1, finish)
        citeFlow(findings, path, tokens, nxt + 1, finish)
        citeLoops(findings, path, tokens, nxt + 1, finish)
        citeReach(findings, path, tokens, nxt + 1, finish)
        citeInvariant(findings, path, tokens, nxt + 1, finish)
        citeFloatFor(findings, path, tokens, nxt + 1, finish)
        citeCharIo(findings, path, tokens, i, finish)
        var external = true
        var spec = i - 1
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
        funcs.add FuncBody(path: path, line: tokens[i - 1].line, name: name,
          calls: calls, external: external)
        i = finish + 1
        continue
    inc i
  (findings, funcs, tagRefs(path, tokens), typedefRefs(path, tokens), extObjs(path, tokens))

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
  ## in one file stay quiet. A declarator in parentheses stays not decided.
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
