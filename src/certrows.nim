## CERT C rows that read a declaration, a call, or one function body.
## Included by check.nim, so the token helpers there are in scope.
## A name is looked up in the function that uses it, then at file scope.
## Nested blocks share the function's names. A typedef is a type name only
## when it is written before a declarator.

const
  cStorage = ["static", "extern", "auto", "register", "_Thread_local", "thread_local",
              "typedef", "inline", "_Noreturn", "constexpr"]
  cQual = ["const", "volatile", "restrict", "_Atomic"]
  cBase = ["void", "char", "short", "int", "long", "float", "double", "signed",
           "unsigned", "_Bool", "bool", "_Complex"]
  ctrlWords = ["if", "else", "for", "while", "do", "switch", "goto", "return",
               "break", "continue", "case", "default"]

type
  CDecl = object
    name, base, sign: string
    stars: int
    dims: seq[int]
    cnst, vol, atomic, isStatic, isExtern, isFunc, isTypedef, fnPtr, inline: bool
    at, initLo, initHi: int
  FnDef = object
    name: string
    nameAt, paramOpen, paramClose, bodyOpen, bodyClose: int
    isStatic, isInline: bool
  Scope = Table[string, CDecl]

proc tx(tokens: seq[Tok], i: int): string =
  if i >= 0 and i < tokens.len: tokens[i].text else: ""

proc plainIdent(tokens: seq[Tok], i: int): bool =
  i >= 0 and i < tokens.len and tokens[i].kind == tkIdent and not isKeyword(tokens[i].text)

proc operandEnd(tokens: seq[Tok], i: int): bool =
  ## The token at i can end an operand, so a sign after it is binary.
  if i < 0 or i >= tokens.len:
    return false
  let t = tokens[i]
  (t.kind == tkIdent and not isKeyword(t.text)) or t.kind in {tkNum, tkStr} or
    t.text in [")", "]"]

proc memberBefore(tokens: seq[Tok], i: int): bool =
  ## The name at i follows `.` or `->`.
  tx(tokens, i - 1) == "." or (tx(tokens, i - 1) == ">" and tx(tokens, i - 2) == "-")

proc numValue(text: string): tuple[ok: bool, value: uint64, unsigned: bool, longs: int] =
  ## An integer constant. A floating constant is not ok.
  var body = text
  var uns = false
  var longs = 0
  while body.len > 0 and body[^1] in {'u', 'U', 'l', 'L'}:
    if body[^1] in {'u', 'U'}:
      uns = true
    else:
      inc longs
    body.setLen(body.len - 1)
  if body.len == 0:
    return
  var base = 10'u64
  var i = 0
  if body.len > 2 and body[0] == '0' and body[1] in {'x', 'X'}:
    base = 16
    i = 2
  elif body.len > 1 and body[0] == '0':
    base = 8
    i = 1
  var v = 0'u64
  while i < body.len:
    let c = body[i]
    var d: uint64
    if c in {'0' .. '9'}:
      d = uint64(ord(c) - ord('0'))
    elif c in {'a' .. 'f'}:
      d = uint64(ord(c) - ord('a') + 10)
    elif c in {'A' .. 'F'}:
      d = uint64(ord(c) - ord('A') + 10)
    else:
      return
    if d >= base:
      return
    if v > (high(uint64) - d) div base:
      return
    v = v * base + d
    inc i
  (true, v, uns, longs)

proc floatValue(text: string): tuple[ok: bool, value: float] =
  ## A decimal floating constant.
  if text.len > 1 and text[0] == '0' and text[1] in {'x', 'X'}:
    return
  if '.' notin text and 'e' notin text and 'E' notin text:
    return
  var body = text
  while body.len > 0 and body[^1] in {'f', 'F', 'l', 'L'}:
    body.setLen(body.len - 1)
  try:
    (true, parseFloat(body))
  except ValueError:
    (false, 0.0)

proc skipAttr(tokens: seq[Tok], k, hi: int): int =
  result = k
  while result + 1 < hi and tokens[result].text in ["__attribute__", "__attribute",
      "__declspec", "alignas", "_Alignas"] and tokens[result + 1].text == "(":
    let close = matchDelim(tokens, result + 1, "(", ")")
    if close < 0:
      return
    result = close + 1

proc parseDecl(tokens: seq[Tok], start, hi: int): tuple[decls: seq[CDecl], stop: int] =
  ## One declaration from start. `stop` is the `;`, the `{` of a function
  ## body, or where the parse gave up. A statement that is not a declaration
  ## has no decls.
  var k = start
  var d = CDecl(initLo: -1, initHi: -1)
  var sawType = false
  result.stop = start
  while k < hi:
    k = skipAttr(tokens, k, hi)
    if k >= hi:
      break
    if tokens[k].kind == tkPp:
      inc k
      continue
    let w = tokens[k].text
    if w in cStorage:
      case w
      of "static": d.isStatic = true
      of "extern": d.isExtern = true
      of "typedef": d.isTypedef = true
      of "inline": d.inline = true
      else: discard
      inc k
    elif w in cQual:
      if w == "_Atomic" and tx(tokens, k + 1) == "(":
        let close = matchDelim(tokens, k + 1, "(", ")")
        if close < 0:
          return
        d.atomic = true
        d.base = "_Atomic"
        sawType = true
        k = close + 1
        continue
      if w == "const":
        d.cnst = true
      elif w == "volatile":
        d.vol = true
      elif w == "_Atomic":
        d.atomic = true
      inc k
    elif w in cBase:
      case w
      of "signed", "unsigned":
        d.sign = w
      of "long":
        if d.base == "long":
          d.base = "long long"
        elif d.base == "double":
          d.base = "long double"
        else:
          d.base = "long"
      of "int":
        if d.base.len == 0:
          d.base = "int"
      of "double":
        d.base = if d.base == "long": "long double" else: "double"
      else:
        d.base = w
      sawType = true
      inc k
    elif w in ["struct", "union", "enum"]:
      var j = skipAttr(tokens, k + 1, hi)
      if plainIdent(tokens, j):
        d.base = w & " " & tokens[j].text
        inc j
      else:
        d.base = w
      if tx(tokens, j) == "{":
        let close = matchDelim(tokens, j, "{", "}")
        if close < 0:
          return
        j = close + 1
      sawType = true
      k = j
    elif not sawType and plainIdent(tokens, k) and
        (plainIdent(tokens, k + 1) or tx(tokens, k + 1) == "*" or tx(tokens, k + 1) in cQual):
      d.base = w
      sawType = true
      inc k
    else:
      break
  if not sawType:
    return
  if d.base.len == 0:
    d.base = "int"
  while k < hi:
    var e = d
    e.stars = 0
    e.dims = @[]
    e.initLo = -1
    e.initHi = -1
    while k < hi and (tokens[k].text == "*" or tokens[k].text in cQual):
      if tokens[k].text == "*":
        inc e.stars
      inc k
    k = skipAttr(tokens, k, hi)
    if tx(tokens, k) == "(":
      let close = matchDelim(tokens, k, "(", ")")
      if close < 0 or close >= hi:
        break
      var nameAt = -1
      var inner = 0
      for m in k + 1 ..< close:
        if tokens[m].text == "*":
          inc inner
        elif plainIdent(tokens, m) and nameAt < 0:
          nameAt = m
        elif tokens[m].text in ["(", "["]:
          break
      if nameAt < 0:
        break
      e.name = tokens[nameAt].text
      e.at = nameAt
      e.stars += inner
      k = close + 1
      if tx(tokens, k) == "(":
        let pclose = matchDelim(tokens, k, "(", ")")
        if pclose < 0:
          break
        if inner > 0:
          e.fnPtr = true
        else:
          e.isFunc = true
        k = pclose + 1
      while tx(tokens, k) == "[":
        let bclose = matchDelim(tokens, k, "[", "]")
        if bclose < 0:
          break
        k = bclose + 1
    elif plainIdent(tokens, k):
      e.name = tokens[k].text
      e.at = k
      inc k
      if tx(tokens, k) == "(":
        let pclose = matchDelim(tokens, k, "(", ")")
        if pclose < 0:
          break
        e.isFunc = true
        k = skipAttr(tokens, pclose + 1, hi)
        if tx(tokens, k) == "{":
          result.decls.add e
          result.stop = k
          return
      while tx(tokens, k) == "[":
        let bclose = matchDelim(tokens, k, "[", "]")
        if bclose < 0:
          break
        if bclose == k + 2 and tokens[k + 1].kind == tkNum and numValue(tokens[k + 1].text).ok:
          e.dims.add int(min(numValue(tokens[k + 1].text).value, uint64(high(int32))))
        elif bclose == k + 1:
          e.dims.add 0
        else:
          e.dims.add -1
        k = bclose + 1
    else:
      break
    if tx(tokens, k) == ":":
      while k < hi and tokens[k].text notin [",", ";"]:
        inc k
    k = skipAttr(tokens, k, hi)
    if tx(tokens, k) == "=":
      e.initLo = k + 1
      var depth = 0
      var m = k + 1
      while m < hi:
        let t = tokens[m].text
        if t in ["(", "[", "{"]:
          inc depth
        elif t in [")", "]", "}"]:
          if depth == 0:
            break
          dec depth
        elif depth == 0 and t in [",", ";"]:
          break
        inc m
      e.initHi = m
      k = m
    result.decls.add e
    if tx(tokens, k) == ",":
      inc k
      continue
    break
  result.stop = k

proc fileScan(tokens: seq[Tok]): tuple[decls: seq[CDecl], fns: seq[FnDef]] =
  ## File-scope declarations in order, and the function definitions.
  var i = 0
  while i < tokens.len:
    if tokens[i].kind == tkPp or tokens[i].text in [";", "}"]:
      inc i
      continue
    let got = parseDecl(tokens, i, tokens.len)
    if got.decls.len == 0:
      if tokens[i].text == "{":
        let close = matchDelim(tokens, i, "{", "}")
        i = if close > i: close + 1 else: i + 1
        continue
      var j = i
      while j < tokens.len and tokens[j].text notin [";", "{"]:
        inc j
      if j < tokens.len and tokens[j].text == "{":
        let close = matchDelim(tokens, j, "{", "}")
        i = if close > j: close + 1 else: j + 1
      else:
        i = j + 1
      continue
    for d in got.decls:
      result.decls.add d
    if tx(tokens, got.stop) == "{":
      let last = got.decls[^1]
      let close = matchDelim(tokens, got.stop, "{", "}")
      if last.isFunc and close > got.stop and tx(tokens, last.at + 1) == "(":
        result.fns.add FnDef(name: last.name, nameAt: last.at, paramOpen: last.at + 1,
          paramClose: matchDelim(tokens, last.at + 1, "(", ")"), bodyOpen: got.stop,
          bodyClose: close, isStatic: last.isStatic, isInline: last.inline)
      i = if close > got.stop: close + 1 else: got.stop + 1
      continue
    i = max(got.stop, i) + 1

proc declsIn(tokens: seq[Tok], lo, hi: int): seq[CDecl] =
  ## Block-scope declarations in order, including a for-init.
  var i = lo
  while i < hi:
    let prev = prevSig(tokens, i - 1)
    let start = i == lo or tx(tokens, prev) in [";", "{", "}"] or
      (tx(tokens, prev) == "(" and tx(tokens, prevSig(tokens, prev - 1)) == "for")
    if start and tokens[i].kind != tkPp and tokens[i].text notin ctrlWords:
      let got = parseDecl(tokens, i, hi)
      if got.decls.len > 0:
        for d in got.decls:
          if not d.isFunc:
            result.add d
        i = max(got.stop, i + 1)
        continue
    inc i

proc paramDecls(tokens: seq[Tok], openAt, closeAt: int): seq[CDecl] =
  var depth = 0
  var start = openAt + 1
  for i in openAt + 1 .. closeAt:
    let t = tokens[i].text
    if i == closeAt or (t == "," and depth == 0):
      let got = parseDecl(tokens, start, i)
      for d in got.decls:
        result.add d
      start = i + 1
    elif t in ["(", "[", "{"]:
      inc depth
    elif t in [")", "]", "}"]:
      dec depth

proc callAt(tokens: seq[Tok], i: int): bool =
  plainIdent(tokens, i) and tx(tokens, i + 1) == "(" and not memberBefore(tokens, i)

proc callArgs(tokens: seq[Tok], openAt: int): seq[(int, int)] =
  let close = matchDelim(tokens, openAt, "(", ")")
  if close <= openAt + 1:
    return
  var depth = 0
  var start = openAt + 1
  for i in openAt + 1 ..< close:
    let t = tokens[i].text
    if t in ["(", "[", "{"]:
      inc depth
    elif t in [")", "]", "}"]:
      dec depth
    elif t == "," and depth == 0:
      result.add (start, i)
      start = i + 1
  result.add (start, close)

proc stripParens(tokens: seq[Tok], lo, hi: int): (int, int) =
  var a = lo
  var b = hi
  while b - a >= 2 and tokens[a].text == "(" and matchDelim(tokens, a, "(", ")") == b - 1:
    inc a
    dec b
  (a, b)

proc nameArg(tokens: seq[Tok], lo, hi: int): string =
  let (a, b) = stripParens(tokens, lo, hi)
  if b - a == 1 and plainIdent(tokens, a): tokens[a].text else: ""

proc addrArg(tokens: seq[Tok], lo, hi: int): string =
  let (a, b) = stripParens(tokens, lo, hi)
  if b - a == 2 and tokens[a].text == "&" and plainIdent(tokens, a + 1): tokens[a + 1].text else: ""

proc stringsOnly(tokens: seq[Tok], lo, hi: int): bool =
  let (a, b) = stripParens(tokens, lo, hi)
  if b <= a:
    return false
  for m in a ..< b:
    if tokens[m].kind != tkStr:
      return false
  true

proc simpleAssign(tokens: seq[Tok], eqAt: int): bool =
  ## A plain `=` that is not part of `==`, `!=`, `<=`, `>=`, or `op=`.
  tx(tokens, eqAt) == "=" and assignEq(tokens, eqAt) == eqAt and tx(tokens, eqAt + 1) != "="

proc rhsEnd(tokens: seq[Tok], lo, hi: int): int =
  var depth = 0
  result = lo
  while result < hi:
    let t = tokens[result].text
    if t in ["(", "[", "{"]:
      inc depth
    elif t in [")", "]", "}"]:
      if depth == 0:
        return
      dec depth
    elif depth == 0 and t in [";", ","]:
      return
    inc result

proc isCharDecl(d: CDecl): bool =
  d.base == "char" and not d.isFunc and not d.fnPtr

proc lookup(scope: Scope, name: string, d: var CDecl): bool =
  if name in scope:
    d = scope[name]
    return not d.isTypedef
  false

proc charExpr(tokens: seq[Tok], lo, hi: int, scope: Scope): bool =
  ## A plain or signed `char` read: a name, `*p`, or `p[i]`.
  let (a, b) = stripParens(tokens, lo, hi)
  var d: CDecl
  if b - a == 1 and plainIdent(tokens, a) and lookup(scope, tokens[a].text, d):
    return isCharDecl(d) and d.sign != "unsigned" and d.stars == 0 and d.dims.len == 0
  if b - a == 2 and tokens[a].text == "*" and plainIdent(tokens, a + 1) and
      lookup(scope, tokens[a + 1].text, d):
    return isCharDecl(d) and d.sign != "unsigned" and
      ((d.stars == 1 and d.dims.len == 0) or (d.stars == 0 and d.dims.len == 1))
  if plainIdent(tokens, a) and tx(tokens, a + 1) == "[" and
      matchDelim(tokens, a + 1, "[", "]") == b - 1 and lookup(scope, tokens[a].text, d):
    return isCharDecl(d) and d.sign != "unsigned" and
      ((d.stars == 1 and d.dims.len == 0) or (d.stars == 0 and d.dims.len == 1))
  false

proc intOperand(tokens: seq[Tok], lo, hi: int): tuple[ok, neg: bool, mag: uint64] =
  var (a, b) = stripParens(tokens, lo, hi)
  var neg = false
  if b - a == 2 and tokens[a].text in ["-", "+"]:
    neg = tokens[a].text == "-"
    inc a
  if b - a != 1 or tokens[a].kind != tkNum:
    return
  let v = numValue(tokens[a].text)
  if not v.ok:
    return
  (true, neg and v.value != 0, v.value)

proc floatOperand(tokens: seq[Tok], lo, hi: int): tuple[ok: bool, value: float] =
  var (a, b) = stripParens(tokens, lo, hi)
  var sign = 1.0
  if b - a == 2 and tokens[a].text in ["-", "+"]:
    if tokens[a].text == "-":
      sign = -1.0
    inc a
  if b - a != 1 or tokens[a].kind != tkNum:
    return
  let v = floatValue(tokens[a].text)
  if not v.ok:
    return
  (true, sign * v.value)

proc intRange(d: CDecl): tuple[ok: bool, lo: float, hi: float] =
  ## The range of an integer object whose width does not depend on the target.
  if d.stars != 0 or d.dims.len != 0 or d.isFunc or d.fnPtr:
    return
  case d.base
  of "char":
    if d.sign == "unsigned": (true, 0.0, 255.0)
    elif d.sign == "signed": (true, -128.0, 127.0)
    else: (true, -128.0, 255.0)
  of "short":
    if d.sign == "unsigned": (true, 0.0, 65535.0) else: (true, -32768.0, 32767.0)
  of "int":
    if d.sign == "unsigned": (true, 0.0, 4294967295.0)
    else: (true, -2147483648.0, 2147483647.0)
  of "long long":
    if d.sign == "unsigned": (true, 0.0, 18446744073709551615.0)
    else: (true, -9223372036854775808.0, 9223372036854775807.0)
  else:
    (false, 0.0, 0.0)

type Target = object
  decl: CDecl
  lo, hi, line: int

proc targetsIn(tokens: seq[Tok], lo, hi: int, scope: Scope, decls: seq[CDecl]): seq[Target] =
  ## Each initializer, and each statement `name = rhs`.
  for d in decls:
    if d.initLo >= 0:
      result.add Target(decl: d, lo: d.initLo, hi: d.initHi, line: tokens[d.at].line)
  for k in lo ..< hi:
    if plainIdent(tokens, k) and simpleAssign(tokens, k + 1) and
        tx(tokens, prevSig(tokens, k - 1)) in [";", "{", "}", ")", "else"]:
      var d: CDecl
      if lookup(scope, tokens[k].text, d):
        result.add Target(decl: d, lo: k + 2, hi: rhsEnd(tokens, k + 2, hi), line: tokens[k].line)

proc certVaArg(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## EXP47-C. `va_arg` with a type that default argument promotion changes.
  const promoted = ["char", "signed char", "unsigned char", "char signed", "char unsigned",
    "short", "short int", "signed short", "signed short int", "unsigned short",
    "unsigned short int", "short unsigned", "short unsigned int", "short signed",
    "float", "_Bool", "bool"]
  for i in 0 ..< tokens.len:
    if tokens[i].text == "va_arg" and tx(tokens, i + 1) == "(":
      let args = callArgs(tokens, i + 1)
      if args.len == 2:
        var words: seq[string] = @[]
        for k in args[1][0] ..< args[1][1]:
          words.add tokens[k].text
        if words.join(" ") in promoted:
          findings.add(path, tokens[i].line, "EXP47-C",
            "va_arg type '" & words.join(" ") & "' is promoted", true)

proc citeIntLiterals(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## INT32-C and INT30-C. Two integer constants joined by `+`, `-`, or `*`
  ## whose int or unsigned int result does not fit. The operation has to be
  ## evaluated first: a tighter operator on either side is not read.
  var k = 0
  while k + 2 < tokens.len:
    if tokens[k].kind == tkNum and tokens[k + 2].kind == tkNum and
        tokens[k + 1].text in ["+", "-", "*"]:
      let op = tokens[k + 1].text
      let prevAt = prevSig(tokens, k - 1)
      let prev = tx(tokens, prevAt)
      let next = tx(tokens, k + 3)
      let unaryMinus = prev == "-" and not operandEnd(tokens, prevSig(tokens, prevAt - 1))
      var fits = true
      if prev in ["*", "/", "%", ")", "~", "!", ".", "]"] or next in ["(", "[", "."]:
        fits = false
      if op != "*" and (prev in ["+", "-"] or next in ["*", "/", "%"]):
        fits = false
      let l = numValue(tokens[k].text)
      let r = numValue(tokens[k + 2].text)
      if fits and l.ok and r.ok and l.longs == 0 and r.longs == 0:
        if not l.unsigned and not r.unsigned and l.value <= 2147483647'u64 and
            r.value <= 2147483647'u64:
          var over = false
          if op == "*":
            let limit = if unaryMinus: 2147483648'u64 else: 2147483647'u64
            over = l.value != 0 and (r.value > high(uint64) div l.value or
              l.value * r.value > limit)
          elif op == "+" and not unaryMinus:
            over = l.value + r.value > 2147483647'u64
          if over:
            findings.add(path, tokens[k].line, "INT32-C",
              "constant " & op & " overflows int", true)
        elif (l.unsigned or r.unsigned) and l.value <= 4294967295'u64 and
            r.value <= 4294967295'u64 and not unaryMinus:
          var wraps = false
          if op == "*":
            wraps = l.value != 0 and l.value * r.value > 4294967295'u64
          elif op == "+":
            wraps = l.value + r.value > 4294967295'u64
          else:
            wraps = l.value < r.value
          if wraps:
            findings.add(path, tokens[k].line, "INT30-C",
              "unsigned constant " & op & " wraps", true)
    inc k

proc citeFormatCount(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## FIO47-C. A literal format of a printf or scanf call that is not a `v`
  ## call: an unknown conversion, or fewer arguments than conversions.
  ## A positional `%1$d` is not read.
  for i in 0 ..< tokens.len:
    if not callAt(tokens, i):
      continue
    let name = tokens[i].text
    let slot = formatSlot(name)
    if slot < 0 or (name.len > 0 and name[0] == 'v') or "vs" in name or "vf" in name:
      continue
    let args = callArgs(tokens, i + 1)
    if args.len <= slot:
      continue
    var fmt = ""
    var literal = true
    var sawStr = false
    for m in args[slot][0] ..< args[slot][1]:
      if tokens[m].kind == tkStr:
        fmt.add tokens[m].span
        sawStr = true
      elif tokens[m].text in ["L", "u", "U", "u8", "(", ")"]:
        discard
      else:
        literal = false
    if not literal or not sawStr:
      continue
    let scan = "scanf" in name
    var need = 0
    var bad = false
    var positional = false
    var p = 0
    while p < fmt.len:
      if fmt[p] == '\\' and p + 1 < fmt.len:
        p += 2
        continue
      if fmt[p] != '%':
        inc p
        continue
      inc p
      if p < fmt.len and fmt[p] == '%':
        inc p
        continue
      var q = p
      while q < fmt.len and fmt[q] in {'0' .. '9'}:
        inc q
      if q < fmt.len and fmt[q] == '$' and q > p:
        positional = true
        break
      if scan:
        var suppress = false
        if p < fmt.len and fmt[p] == '*':
          suppress = true
          inc p
        while p < fmt.len and fmt[p] in {'0' .. '9'}:
          inc p
        while p < fmt.len and fmt[p] in {'h', 'l', 'j', 'z', 't', 'L'}:
          inc p
        if p >= fmt.len:
          bad = true
          break
        let c = fmt[p]
        if c == '[':
          inc p
          if p < fmt.len and fmt[p] == '^':
            inc p
          if p < fmt.len and fmt[p] == ']':
            inc p
          while p < fmt.len and fmt[p] != ']':
            inc p
        elif c notin {'d', 'i', 'o', 'u', 'x', 'X', 'a', 'A', 'e', 'E', 'f', 'F', 'g',
                      'G', 'c', 's', 'p', 'n'}:
          bad = true
          break
        inc p
        if not suppress:
          inc need
      else:
        while p < fmt.len and fmt[p] in {'-', '+', ' ', '#', '0', '\''}:
          inc p
        if p < fmt.len and fmt[p] == '*':
          inc need
          inc p
        else:
          while p < fmt.len and fmt[p] in {'0' .. '9'}:
            inc p
        if p < fmt.len and fmt[p] == '.':
          inc p
          if p < fmt.len and fmt[p] == '*':
            inc need
            inc p
          else:
            while p < fmt.len and fmt[p] in {'0' .. '9'}:
              inc p
        while p < fmt.len and fmt[p] in {'h', 'l', 'j', 'z', 't', 'L'}:
          inc p
        if p >= fmt.len or fmt[p] notin {'d', 'i', 'o', 'u', 'x', 'X', 'f', 'F', 'e',
            'E', 'g', 'G', 'a', 'A', 'c', 's', 'p', 'n'}:
          bad = true
          break
        inc p
        inc need
    if positional:
      continue
    if bad:
      findings.add(path, tokens[i].line, "FIO47-C",
        "format has an unknown conversion '" & name & "'", true)
    elif args.len - slot - 1 < need:
      findings.add(path, tokens[i].line, "FIO47-C",
        "format needs more arguments '" & name & "'", true)

proc boolish(tokens: seq[Tok], lo, hi: int): bool =
  ## An operand whose top level is a comparison or a `!`.
  let (a, b) = stripParens(tokens, lo, hi)
  if b <= a:
    return false
  if tokens[a].text == "!" and tx(tokens, a + 1) != "=":
    var q = a
    while q < b and tokens[q].text == "!":
      inc q
    if q < b and tokens[q].text == "(":
      q = matchDelim(tokens, q, "(", ")") + 1
    elif q < b and (plainIdent(tokens, q) or tokens[q].kind == tkNum):
      inc q
    else:
      return false
    while q > 0 and q < b:
      if tokens[q].text in ["(", "["]:
        q = matchDelim(tokens, q, tokens[q].text, (if tokens[q].text == "(": ")" else: "]")) + 1
      elif tokens[q].text == "." and plainIdent(tokens, q + 1):
        q += 2
      elif tokens[q].text == "-" and tx(tokens, q + 1) == ">" and plainIdent(tokens, q + 2):
        q += 3
      else:
        break
    return q == b
  var depth = 0
  for m in a ..< b:
    let t = tokens[m].text
    if t in ["(", "["]:
      inc depth
    elif t in [")", "]"]:
      dec depth
    elif depth == 0 and t in ["?", ","]:
      return false
  depth = 0
  for m in a ..< b:
    let t = tokens[m].text
    if t in ["(", "["]:
      inc depth
    elif t in [")", "]"]:
      dec depth
    elif depth == 0:
      if t == "=" and (tx(tokens, m + 1) == "=" or tx(tokens, m - 1) == "!"):
        return true
      if t == "<" and tx(tokens, m + 1) != "<" and tx(tokens, m - 1) != "<":
        return true
      if t == ">" and tx(tokens, m + 1) != ">" and tx(tokens, m - 1) notin [">", "-"]:
        return true
  false

proc castBefore(tokens: seq[Tok], k: int): bool =
  ## The `)` before k closes a cast, so the token at k is unary.
  if tx(tokens, k - 1) != ")":
    return false
  var depth = 0
  var o = k - 1
  while o >= 0:
    if tokens[o].text == ")":
      inc depth
    elif tokens[o].text == "(":
      dec depth
      if depth == 0:
        break
    dec o
  if o < 0 or operandEnd(tokens, o - 1) or o + 1 >= k - 1:
    return false
  for m in o + 1 ..< k - 1:
    let t = tokens[m].text
    if not (t == "*" or t in cBase or t in cQual or t in ["struct", "union", "enum"] or
        plainIdent(tokens, m)):
      return false
  tokens[k - 2].text == "*" or tokens[k - 2].text in cBase or
    tx(tokens, o + 1) in ["struct", "union", "enum"]

proc citeBitwiseBool(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## EXP46-C. A binary `&` or `|` whose operand is a comparison or a `!`.
  for k in 1 ..< tokens.len:
    let op = tokens[k].text
    if op notin ["&", "|"] or tx(tokens, k + 1) in [op, "="] or tx(tokens, k - 1) == op:
      continue
    if not operandEnd(tokens, k - 1) or castBefore(tokens, k):
      continue
    var depth = 0
    var l = k - 1
    while l >= 0:
      let t = tokens[l]
      if t.kind == tkPp:
        break
      if t.text in [")", "]"]:
        inc depth
      elif t.text in ["(", "["]:
        if depth == 0:
          break
        dec depth
      elif depth == 0:
        if t.text in [",", ";", "{", "}", "?", ":", "return"]:
          break
        if t.text == "|" or (op == "&" and t.text in ["^", "&"]):
          break
        if t.text == "=" and not (tx(tokens, l + 1) == "=" or tx(tokens, l - 1) in
            ["=", "!", "<", ">"]):
          break
      dec l
    var r = k + 1
    depth = 0
    while r < tokens.len:
      let t = tokens[r]
      if t.kind == tkPp:
        break
      if t.text in ["(", "["]:
        inc depth
      elif t.text in [")", "]"]:
        if depth == 0:
          break
        dec depth
      elif depth == 0:
        if t.text in [",", ";", "{", "}", "?", ":"]:
          break
        if t.text == "|" or (op == "&" and t.text in ["^", "&"]):
          break
        if t.text == "=" and not (tx(tokens, r + 1) == "=" or tx(tokens, r - 1) in
            ["=", "!", "<", ">"]):
          break
      inc r
    if boolish(tokens, l + 1, k) or boolish(tokens, k + 1, r):
      findings.add(path, tokens[k].line, "EXP46-C",
        "bitwise " & op & " on a boolean operand", true)

proc litAt(tokens: seq[Tok], i: int): int =
  ## A small integer constant at i, or -1.
  if i < 0 or i >= tokens.len or tokens[i].kind != tkNum:
    return -1
  let v = numValue(tokens[i].text)
  if not v.ok or v.value > 1_000_000'u64:
    return -1
  int(v.value)

proc baseOf(tokens: seq[Tok], lo, hi: int): (string, int) =
  ## The object a pointer argument starts from and its literal offset in
  ## elements: `name`, `name + 2`, `&name[1]`, or `&name[1] + 2`. An offset
  ## that is not a decimal literal gives no object.
  let (a, b) = stripParens(tokens, lo, hi)
  if b <= a:
    return ("", 0)
  var name = ""
  var off = 0
  var q = a
  if plainIdent(tokens, a):
    name = tokens[a].text
    q = a + 1
  elif tokens[a].text == "&" and plainIdent(tokens, a + 1) and tx(tokens, a + 2) == "[":
    let close = matchDelim(tokens, a + 2, "[", "]")
    let v = litAt(tokens, a + 3)
    if close != a + 4 or v < 0:
      return ("", 0)
    name = tokens[a + 1].text
    off = v
    q = close + 1
  else:
    return ("", 0)
  if q == b:
    return (name, off)
  if q + 2 == b and tokens[q].text in ["+", "-"]:
    let v = litAt(tokens, q + 1)
    if v >= 0:
      return (name, (if tokens[q].text == "+": off + v else: off - v))
  ("", 0)

proc charArray(tokens: seq[Tok], name: string): bool =
  ## This file declares `name` only as a `char` array.
  var seen = false
  for m in 1 ..< tokens.len - 1:
    if tokens[m].text == name and plainIdent(tokens, m) and tokens[m + 1].text == "[" and
        tokens[m - 1].text in ["char", "int", "short", "long", "float", "double", "*"]:
      if tokens[m - 1].text != "char":
        return false
      seen = true
  seen

proc citeOverlap(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## EXP43-C. The destination and a source of a restrict-qualified copy are
  ## the same object at the same literal offset, or a `char` array whose
  ## literal offsets are closer than a literal byte count. memmove is quiet.
  for i in 0 ..< tokens.len:
    if not callAt(tokens, i):
      continue
    let name = tokens[i].text
    var first = -1
    case name
    of "memcpy", "strcpy", "strncpy", "strcat", "strncat", "wmemcpy", "wcscpy", "wcsncpy",
       "wcscat", "wcsncat":
      first = 1
    of "sprintf":
      first = 2
    of "snprintf":
      first = 3
    else:
      continue
    let args = callArgs(tokens, i + 1)
    if args.len <= first:
      continue
    let (dst, dOff) = baseOf(tokens, args[0][0], args[0][1])
    if dst.len == 0:
      continue
    let last = if name in ["sprintf", "snprintf"]: args.len - 1 else: first
    for n in first .. last:
      let (src, sOff) = baseOf(tokens, args[n][0], args[n][1])
      if src != dst:
        continue
      var overlap = sOff == dOff
      if not overlap and name == "memcpy" and args.len == 3 and
          args[2][1] == args[2][0] + 1 and charArray(tokens, dst):
        let size = litAt(tokens, args[2][0])
        overlap = size > 0 and abs(sOff - dOff) < size
      if overlap:
        findings.add(path, tokens[i].line, "EXP43-C",
          "'" & dst & "' is both destination and source of '" & name & "'", true)
        break

proc citeStreamArg(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## FIO41-C. The stream argument of getc, putc, getwc, or putwc has a side effect.
  for i in 0 ..< tokens.len:
    if callAt(tokens, i) and tokens[i].text in ["getc", "putc", "getwc", "putwc"]:
      let args = callArgs(tokens, i + 1)
      let slot = if tokens[i].text in ["getc", "getwc"]: 0 else: 1
      if args.len == slot + 1 and argSideEffect(tokens, args[slot][0], args[slot][1], true):
        findings.add(path, tokens[i].line, "FIO41-C",
          "stream argument of '" & tokens[i].text & "' has a side effect", true)

proc citeSeedDomain(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MSC32-C a constant seed. FLP32-C a constant argument outside the domain
  ## of sqrt, log, acos, or asin.
  for i in 0 ..< tokens.len:
    if not callAt(tokens, i):
      continue
    let name = tokens[i].text
    let args = callArgs(tokens, i + 1)
    if args.len != 1:
      continue
    var (a, b) = args[0]
    if name in ["srand", "srandom"]:
      if tokens[a].text == "(":
        let close = matchDelim(tokens, a, "(", ")")
        var isCast = close > a
        for m in a + 1 ..< max(close, a + 1):
          if tokens[m].text notin cBase:
            isCast = false
        if isCast:
          a = close + 1
      if intOperand(tokens, a, b).ok:
        findings.add(path, tokens[i].line, "MSC32-C", "constant seed '" & name & "'", true)
      continue
    var base = name
    if base.len > 1 and base[^1] in {'f', 'l'} and base[0 .. ^2] in
        ["sqrt", "log", "log10", "log2", "acos", "asin"]:
      base = base[0 .. ^2]
    if base notin ["sqrt", "log", "log10", "log2", "acos", "asin"]:
      continue
    var value = 0.0
    let f = floatOperand(tokens, a, b)
    let n = intOperand(tokens, a, b)
    if f.ok:
      value = f.value
    elif n.ok:
      value = float(n.mag)
      if n.neg:
        value = -value
    else:
      continue
    var outside = false
    case base
    of "sqrt": outside = value < 0
    of "log", "log10", "log2": outside = value <= 0
    else: outside = value < -1 or value > 1
    if outside:
      findings.add(path, tokens[i].line, "FLP32-C",
        "constant argument is outside the domain of '" & name & "'", true)

proc citeFlexObject(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MEM33-C. An object, a parameter, or a return value of a struct whose last
  ## member in this file is a flexible array. A pointer is quiet.
  var flex = initHashSet[string]()
  for i in 0 ..< tokens.len:
    if tokens[i].text == "struct" and plainIdent(tokens, i + 1) and tx(tokens, i + 2) == "{":
      let close = matchDelim(tokens, i + 2, "{", "}")
      if close > 4 and tokens[close - 1].text == ";" and tokens[close - 2].text == "]" and
          tokens[close - 3].text == "[" and plainIdent(tokens, close - 4):
        flex.incl(tokens[i + 1].text)
  for i in 0 ..< tokens.len:
    if tokens[i].text != "struct" or tx(tokens, i + 1) notin flex:
      continue
    var j = i + 2
    if tx(tokens, j) == "{":
      let close = matchDelim(tokens, j, "{", "}")
      if close < 0:
        continue
      j = close + 1
    while tx(tokens, j) in cQual:
      inc j
    if not plainIdent(tokens, j):
      continue
    var typedefd = false
    var depth = 0
    var b = i - 1
    while b >= 0:
      let t = tokens[b].text
      if tokens[b].kind == tkPp:
        break
      if t in [")", "]"]:
        inc depth
      elif t in ["(", "["]:
        if depth == 0:
          break
        dec depth
      elif depth == 0 and t in [";", "{", "}"]:
        break
      elif t == "typedef":
        typedefd = true
      dec b
    if not typedefd:
      findings.add(path, tokens[j].line, "MEM33-C",
        "'" & tokens[j].text & "' copies a struct with a flexible array member", true)

proc citeTemporary(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## EXP35-C. `f(...).m[i]` modified, where `f` is written in this file as
  ## returning `struct Tag` by value and `m` is an array member of that tag.
  var arrays = initTable[string, HashSet[string]]()
  for i in 0 ..< tokens.len:
    if tokens[i].text == "struct" and plainIdent(tokens, i + 1) and tx(tokens, i + 2) == "{":
      let close = matchDelim(tokens, i + 2, "{", "}")
      var members = initHashSet[string]()
      var depth = 0
      for m in i + 3 ..< max(close, i + 3):
        if tokens[m].text == "{":
          inc depth
        elif tokens[m].text == "}":
          dec depth
        elif depth == 0 and plainIdent(tokens, m) and tx(tokens, m + 1) == "[":
          members.incl(tokens[m].text)
      arrays[tokens[i + 1].text] = members
  var returns = initTable[string, string]()
  var depth = 0
  for i in 0 ..< tokens.len:
    if tokens[i].text == "{":
      inc depth
    elif tokens[i].text == "}":
      dec depth
    elif depth == 0 and tokens[i].text == "struct" and plainIdent(tokens, i + 1) and
        plainIdent(tokens, i + 2) and tx(tokens, i + 3) == "(" and tokens[i + 1].text in arrays:
      returns[tokens[i + 2].text] = tokens[i + 1].text
  for i in 0 ..< tokens.len:
    if not callAt(tokens, i) or tokens[i].text notin returns:
      continue
    let close = matchDelim(tokens, i + 1, "(", ")")
    if close < 0 or tx(tokens, close + 1) != "." or not plainIdent(tokens, close + 2) or
        tokens[close + 2].text notin arrays[returns[tokens[i].text]] or
        tx(tokens, close + 3) != "[":
      continue
    let sub = matchDelim(tokens, close + 3, "[", "]")
    if sub < 0:
      continue
    var before = prevSig(tokens, i - 1)
    while tx(tokens, before) == "(":
      before = prevSig(tokens, before - 1)
    var after = sub + 1
    while tx(tokens, after) == ")":
      inc after
    let incr = (tx(tokens, before) in ["+", "-"] and tx(tokens, before - 1) == tx(tokens, before)) or
      (tx(tokens, after) in ["+", "-"] and tx(tokens, after + 1) == tx(tokens, after))
    if incr or assignEq(tokens, sub + 1) >= 0:
      findings.add(path, tokens[i].line, "EXP35-C",
        "'" & tokens[close + 2].text & "' of the value returned by '" & tokens[i].text &
        "' is modified", true)

proc citeAsctime(findings: var seq[Finding], path: string, tokens: seq[Tok], fn: FnDef) =
  ## MSC33-C. `asctime(&t)` while a field of the local `struct tm t` holds a
  ## literal outside its range on this straight line. A designated initializer
  ## and `t.field = n` set a field. A control word, a brace, and any other use
  ## of `&t` forget the fields.
  const ranges = {"tm_sec": (0'i64, 60'i64), "tm_min": (0'i64, 59'i64),
    "tm_hour": (0'i64, 23'i64), "tm_mday": (1'i64, 31'i64), "tm_mon": (0'i64, 11'i64),
    "tm_year": (-2899'i64, 8099'i64), "tm_wday": (0'i64, 6'i64),
    "tm_yday": (0'i64, 365'i64)}.toTable
  var bad = initTable[string, string]()
  var tms = initHashSet[string]()
  var k = fn.bodyOpen + 1
  while k < fn.bodyClose:
    let t = tokens[k].text
    if t in ctrlWords or t in ["{", "}"]:
      bad.clear()
    if t == "struct" and tx(tokens, k + 1) == "tm" and plainIdent(tokens, k + 2):
      let name = tokens[k + 2].text
      tms.incl(name)
      bad.del(name)
      if tx(tokens, k + 3) == "=" and tx(tokens, k + 4) == "{":
        let close = matchDelim(tokens, k + 4, "{", "}")
        var m = k + 5
        while m < close:
          if tokens[m].text == "." and plainIdent(tokens, m + 1) and tx(tokens, m + 2) == "=" and
              tokens[m + 1].text in ranges:
            let v = intOperand(tokens, m + 3, rhsEnd(tokens, m + 3, close))
            let r = ranges[tokens[m + 1].text]
            if v.ok:
              let n = if v.neg: -int64(v.mag) else: int64(v.mag)
              if n < r[0] or n > r[1]:
                bad[name] = tokens[m + 1].text
          inc m
        k = close + 1
        continue
    if plainIdent(tokens, k) and tokens[k].text in tms and not memberBefore(tokens, k):
      let name = tokens[k].text
      if tx(tokens, k + 1) == "." and plainIdent(tokens, k + 2) and simpleAssign(tokens, k + 3) and
          tokens[k + 2].text in ranges:
        let v = intOperand(tokens, k + 4, rhsEnd(tokens, k + 4, fn.bodyClose))
        let r = ranges[tokens[k + 2].text]
        var n = 0'i64
        if v.ok:
          n = if v.neg: -int64(v.mag) else: int64(v.mag)
        if v.ok and (n < r[0] or n > r[1]):
          bad[name] = tokens[k + 2].text
        elif bad.getOrDefault(name) == tokens[k + 2].text:
          bad.del(name)
      elif tx(tokens, k - 1) == "&" and name in bad:
        let open = k - 2
        if tx(tokens, open) == "(" and callAt(tokens, open - 1) and tokens[open - 1].text == "asctime":
          findings.add(path, tokens[k].line, "MSC33-C",
            "'" & name & "." & bad[name] & "' is out of range for asctime", true)
        else:
          bad.del(name)
      elif simpleAssign(tokens, k + 1):
        bad.del(name)
    inc k

proc citeFgetsFail(findings: var seq[Finding], path: string, tokens: seq[Tok], fn: FnDef) =
  ## FIO40-C. The buffer of `fgets` or `fgetws` read in the branch where the
  ## call failed, before a reset. `if (!fgets(buf, ...))`,
  ## `if (fgets(buf, ...) == NULL)`, and `if (NULL == fgets(buf, ...))` are
  ## that branch. `buf[0] = ...`, `*buf = ...`, and a call that writes `buf`
  ## first are a reset.
  for k in fn.bodyOpen + 1 ..< fn.bodyClose:
    if tokens[k].text != "if" or tx(tokens, k + 1) != "(":
      continue
    let close = matchDelim(tokens, k + 1, "(", ")")
    if close < 0:
      continue
    var call = -1
    var a = k + 2
    if tx(tokens, a) == "!" and callAt(tokens, a + 1):
      call = a + 1
      if matchDelim(tokens, a + 2, "(", ")") + 1 != close:
        call = -1
    elif callAt(tokens, a):
      let e = matchDelim(tokens, a + 1, "(", ")")
      if e > 0 and tx(tokens, e + 1) == "=" and tx(tokens, e + 2) == "=" and
          tx(tokens, e + 3) in ["NULL", "0"] and e + 4 == close:
        call = a
    elif tx(tokens, a) in ["NULL", "0"] and tx(tokens, a + 1) == "=" and tx(tokens, a + 2) == "=" and
        callAt(tokens, a + 3):
      if matchDelim(tokens, a + 4, "(", ")") + 1 == close:
        call = a + 3
    if call < 0 or tokens[call].text notin ["fgets", "fgetws"]:
      continue
    let args = callArgs(tokens, call + 1)
    if args.len != 3:
      continue
    let buf = nameArg(tokens, args[0][0], args[0][1])
    if buf.len == 0:
      continue
    var lo = close + 1
    var hi = -1
    if tx(tokens, lo) == "{":
      hi = matchDelim(tokens, lo, "{", "}")
      inc lo
    else:
      hi = skipStmt(tokens, lo, fn.bodyClose)
    if hi < 0:
      continue
    for m in lo ..< hi:
      if not (plainIdent(tokens, m) and tokens[m].text == buf) or memberBefore(tokens, m):
        continue
      let reset = (tx(tokens, m + 1) == "[" and tx(tokens, m + 2) == "0" and
          tx(tokens, m + 3) == "]" and simpleAssign(tokens, m + 4)) or
        (tx(tokens, m - 1) == "*" and not operandEnd(tokens, m - 2) and simpleAssign(tokens, m + 1)) or
        (tx(tokens, m - 1) == "(" and callAt(tokens, m - 2) and
          tokens[m - 2].text in ["memset", "strcpy", "strncpy", "snprintf", "sprintf", "wcscpy",
            "wmemset"])
      if not reset:
        findings.add(path, tokens[m].line, "FIO40-C",
          "'" & buf & "' is read after " & tokens[call].text & " failed", true)
      break

proc citeMacroIdent(findings: var seq[Finding], path: string, tokens: seq[Tok],
                    decls: seq[CDecl], fns: seq[FnDef]) =
  ## MSC38-C. A predefined name that may be only a macro: `#undef`, a
  ## declaration, or a call written `(name)(...)`.
  const names = ["assert", "errno", "math_errhandling", "setjmp", "va_arg", "va_copy",
                 "va_end", "va_start"]
  for tok in tokens:
    if tok.kind == tkPp and undefName(tok.text) in names:
      findings.add(path, tok.line, "MSC38-C", "'" & undefName(tok.text) & "' may only be a macro", true)
  var seen = initHashSet[string]()
  var all = decls
  for fn in fns:
    for d in declsIn(tokens, fn.bodyOpen + 1, fn.bodyClose):
      all.add d
  for d in all:
    if d.name in names and ($tokens[d.at].line & d.name) notin seen:
      seen.incl($tokens[d.at].line & d.name)
      findings.add(path, tokens[d.at].line, "MSC38-C", "'" & d.name & "' may only be a macro", true)
  for i in 1 ..< tokens.len - 2:
    if tokens[i].text in names and tokens[i - 1].text == "(" and tokens[i + 1].text == ")" and
        tokens[i + 2].text == "(" and ($tokens[i].line & tokens[i].text) notin seen:
      seen.incl($tokens[i].line & tokens[i].text)
      findings.add(path, tokens[i].line, "MSC38-C", "'" & tokens[i].text & "' may only be a macro", true)

proc citeUcnPaste(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## PRE30-C. `##` beside a `\u` or `\U` in a macro body, or a same-file
  ## macro that pastes, called with an argument that starts with one.
  var pasting = initHashSet[string]()
  for tok in tokens:
    if tok.kind != tkPp:
      continue
    let mac = macroParams(tok.text)
    let body = if mac.name.len > 0: mac.body else: ""
    if "##" notin body:
      continue
    pasting.incl(mac.name)
    var at = body.find("##")
    while at >= 0:
      let before = body[0 ..< at].strip()
      let after = body[at + 2 .. ^1].strip()
      var ucn = after.len >= 2 and after[0] == '\\' and after[1] in {'u', 'U'}
      var b = before.len - 1
      while b >= 0 and before[b] in {'0' .. '9', 'a' .. 'f', 'A' .. 'F'}:
        dec b
      if b >= 0 and before[b] in {'u', 'U'} and b >= 1 and before[b - 1] == '\\':
        ucn = true
      if ucn:
        findings.add(path, tok.line, "PRE30-C", "universal character name built by ##", true)
        break
      at = body.find("##", at + 2)
  for i in 0 ..< tokens.len:
    if tokens[i].kind == tkIdent and tokens[i].text in pasting and tx(tokens, i + 1) == "(":
      for (a, b) in callArgs(tokens, i + 1):
        if b - a >= 2 and tokens[a].text == "\\" and tokens[a + 1].kind == tkIdent and
            tokens[a + 1].text[0] in {'u', 'U'}:
          findings.add(path, tokens[i].line, "PRE30-C", "universal character name built by ##", true)
          break

proc citeLinkage(findings: var seq[Finding], path: string, tokens: seq[Tok], decls: seq[CDecl]) =
  ## DCL36-C. A file-scope name declared with external linkage and then
  ## `static`, or an object declared `static` and then with no storage class.
  var first = initTable[string, CDecl]()
  for d in decls:
    if d.isTypedef or d.name.len == 0:
      continue
    if d.name notin first:
      first[d.name] = d
      continue
    let p = first[d.name]
    if (not p.isStatic and d.isStatic) or
        (p.isStatic and not d.isFunc and not p.isFunc and not d.isStatic and not d.isExtern):
      findings.add(path, tokens[d.at].line, "DCL36-C",
        "'" & d.name & "' is declared with internal and external linkage", true)

proc fnIndex(fns: seq[FnDef]): Table[string, int] =
  for n, fn in fns:
    result[fn.name] = n

proc certHandlers(findings: var seq[Finding], path: string, tokens: seq[Tok],
                  fns: seq[FnDef], fileTab: Scope) =
  ## SIG30-C, SIG31-C, SIG34-C, SIG35-C, ERR32-C on a handler passed to
  ## `signal` and defined in this file. ENV32-C on an `atexit` handler.
  ## CON37-C, CON33-C, and CON30-C on the file. `sigaction` is not followed.
  const unsafe = ["printf", "fprintf", "sprintf", "snprintf", "vprintf", "vfprintf",
    "vsprintf", "vsnprintf", "puts", "fputs", "putchar", "putc", "fputc", "fwrite", "fread",
    "fgets", "fgetc", "getc", "getchar", "scanf", "fscanf", "sscanf", "fflush", "fopen",
    "fclose", "freopen", "malloc", "calloc", "realloc", "aligned_alloc", "free", "exit",
    "atexit", "longjmp", "raise", "strerror", "perror", "setlocale", "localeconv", "getenv",
    "system", "rand", "srand", "strtok", "localtime", "gmtime", "asctime", "ctime", "mktime",
    "time", "syslog"]
  const racy = ["strtok", "asctime", "ctime", "localtime", "gmtime", "setlocale", "strerror",
    "rand", "srand", "getenv", "tmpnam"]
  let byName = fnIndex(fns)
  var threads = false
  var tssDelete = false
  var calls: seq[int] = @[]
  for i in 0 ..< tokens.len:
    if callAt(tokens, i):
      calls.add i
      if tokens[i].text in ["thrd_create", "pthread_create"]:
        threads = true
      if tokens[i].text == "tss_delete":
        tssDelete = true
  var bodyDone = initHashSet[string]()
  for i in calls:
    let name = tokens[i].text
    if threads and name == "signal":
      findings.add(path, tokens[i].line, "CON37-C", "signal in a program that creates threads", true)
    if threads and name in racy:
      findings.add(path, tokens[i].line, "CON33-C",
        "'" & name & "' is not safe in a program that creates threads", true)
    if name == "tss_create" and not tssDelete:
      findings.add(path, tokens[i].line, "CON30-C", "thread-specific storage is never deleted", true)
    let args = callArgs(tokens, i + 1)
    if name in ["atexit", "at_quick_exit"] and args.len == 1:
      let h = nameArg(tokens, args[0][0], args[0][1])
      if h in byName:
        let fn = fns[byName[h]]
        for k in fn.bodyOpen + 1 ..< fn.bodyClose:
          if callAt(tokens, k) and tokens[k].text in ["exit", "quick_exit", "longjmp"]:
            findings.add(path, tokens[k].line, "ENV32-C",
              "exit handler '" & h & "' does not return", true)
      continue
    if name != "signal" or args.len != 2:
      continue
    let sigName = nameArg(tokens, args[0][0], args[0][1])
    let h = nameArg(tokens, args[1][0], args[1][1])
    if h notin byName:
      continue
    let fn = fns[byName[h]]
    if sigName in ["SIGFPE", "SIGILL", "SIGSEGV"]:
      var ends = false
      for k in fn.bodyOpen + 1 ..< fn.bodyClose:
        if callAt(tokens, k) and tokens[k].text in ["abort", "_Exit", "quick_exit", "exit"]:
          ends = true
      if not ends:
        findings.add(path, tokens[fn.nameAt].line, "SIG35-C",
          "handler '" & h & "' returns from " & sigName, true)
    if h in bodyDone:
      continue
    bodyDone.incl(h)
    var local = initHashSet[string]()
    if fn.paramClose > fn.paramOpen:
      for d in paramDecls(tokens, fn.paramOpen, fn.paramClose):
        local.incl(d.name)
    for d in declsIn(tokens, fn.bodyOpen + 1, fn.bodyClose):
      local.incl(d.name)
    var sawSignal = false
    var errnoDone = false
    var shared = initHashSet[string]()
    for k in fn.bodyOpen + 1 ..< fn.bodyClose:
      if callAt(tokens, k):
        let callee = tokens[k].text
        if callee in unsafe:
          findings.add(path, tokens[k].line, "SIG30-C",
            "'" & callee & "' is not async-signal-safe in handler '" & h & "'", true)
        if callee == "signal":
          sawSignal = true
          findings.add(path, tokens[k].line, "SIG34-C",
            "signal called inside handler '" & h & "'", true)
        continue
      if tokens[k].text == "errno" and sawSignal and not errnoDone and
          not simpleAssign(tokens, k + 1):
        errnoDone = true
        findings.add(path, tokens[k].line, "ERR32-C",
          "errno read after signal in handler '" & h & "'", true)
      if plainIdent(tokens, k) and not memberBefore(tokens, k) and tokens[k].text notin local and
          tokens[k].text in fileTab and tokens[k].text notin shared and tokens[k].text != "errno":
        let d = fileTab[tokens[k].text]
        if d.isFunc or d.isTypedef or d.cnst:
          continue
        if not ((d.vol and d.base == "sig_atomic_t") or d.atomic or d.base.startsWith("atomic_")):
          shared.incl(tokens[k].text)
          findings.add(path, tokens[k].line, "SIG31-C",
            "'" & tokens[k].text & "' is not volatile sig_atomic_t in handler '" & h & "'", true)

proc allocAt(tokens: seq[Tok], at, hi: int): tuple[rule, release: string] =
  ## The whole right-hand side is one allocation or open, with an optional cast.
  var m = at
  if tx(tokens, m) == "(":
    let close = matchDelim(tokens, m, "(", ")")
    if close > m:
      var isCast = true
      for q in m + 1 ..< close:
        if not (tokens[q].kind == tkIdent or tokens[q].text == "*"):
          isCast = false
      if isCast:
        m = close + 1
  let stop = rhsEnd(tokens, m, hi)
  if callAt(tokens, m) and tx(tokens, stop) == ";" and matchDelim(tokens, m + 1, "(", ")") + 1 == stop:
    if tokens[m].text in ["malloc", "calloc", "realloc", "aligned_alloc", "strdup", "strndup"]:
      return ("MEM31-C", "free")
    if tokens[m].text in ["fopen", "tmpfile", "fdopen"]:
      return ("FIO42-C", "fclose")
  ("", "")

proc typeOfWords(words: seq[string]): string =
  for w in words:
    case w
    of "signed", "unsigned":
      if result.len == 0:
        result = "int"
    of "long":
      result = if result == "long": "long long" elif result == "double": "long double" else: "long"
    of "int":
      if result.len == 0:
        result = "int"
    of "double":
      result = if result == "long": "long double" else: "double"
    else:
      if w notin cQual:
        result = w

proc citeStore(findings: var seq[Finding], path: string, tokens: seq[Tok], tg: Target,
               scope: Scope) =
  ## STR34-C a plain char stored into a wider integer. INT31-C an integer
  ## constant outside the target range. FLP34-C a floating constant outside
  ## the target range. FLP36-C an integer constant a floating target cannot
  ## hold exactly. A negative constant stored into an unsigned type is quiet.
  let d = tg.decl
  if d.stars != 0 or d.dims.len != 0 or d.isFunc or d.fnPtr or d.isTypedef or tg.hi <= tg.lo:
    return
  if d.base in ["int", "long", "long long", "short"] and charExpr(tokens, tg.lo, tg.hi, scope):
    findings.add(path, tg.line, "STR34-C", "char is widened without a cast to unsigned char", true)
  let range = intRange(d)
  let n = intOperand(tokens, tg.lo, tg.hi)
  let f = floatOperand(tokens, tg.lo, tg.hi)
  if range.ok and n.ok and not (n.neg and d.sign == "unsigned"):
    let v = if n.neg: -float(n.mag) else: float(n.mag)
    if v < range.lo or v > range.hi:
      findings.add(path, tg.line, "INT31-C", "constant does not fit in '" & d.name & "'", true)
  if range.ok and f.ok:
    if (d.sign == "unsigned" and f.value <= -1.0) or f.value >= range.hi + 1.0 or
        f.value <= range.lo - 1.0:
      findings.add(path, tg.line, "FLP34-C", "floating constant does not fit in '" & d.name & "'", true)
  if d.base == "float" and f.ok and abs(f.value) > 3.4028234663852886e38:
    findings.add(path, tg.line, "FLP34-C", "floating constant does not fit in '" & d.name & "'", true)
  if d.base in ["float", "double"] and n.ok:
    var exact = true
    if d.base == "float" and n.mag > 16777216'u64:
      let g = float32(n.mag)
      exact = float64(g) < 1.8446744073709552e19 and uint64(g) == n.mag
    elif d.base == "double" and n.mag > 9007199254740992'u64:
      let g = float64(n.mag)
      exact = g < 1.8446744073709552e19 and uint64(g) == n.mag
    if not exact:
      findings.add(path, tg.line, "FLP36-C", "integer constant is not exact in '" & d.name & "'", true)

proc loopMask(tokens: seq[Tok], lo, hi: int): seq[bool] =
  result = newSeq[bool](max(hi - lo, 0))
  var j = lo
  while j < hi:
    let t = tokens[j].text
    if t in ["for", "while", "do"] and not (t == "while" and isDoWhile(tokens, j)):
      let finish = skipStmt(tokens, j, hi)
      for m in j ..< min(max(finish, j + 1), hi):
        result[m - lo] = true
    inc j

proc certBody(findings: var seq[Finding], path: string, tokens: seq[Tok], fn: FnDef,
              fileTab: Scope, fileStatic: HashSet[string], pairs: var seq[(string, string, int)]) =
  let lo = fn.bodyOpen + 1
  let hi = fn.bodyClose
  var params: seq[CDecl] = @[]
  if fn.paramClose > fn.paramOpen:
    params = paramDecls(tokens, fn.paramOpen, fn.paramClose)
  let body = declsIn(tokens, lo, hi)
  var scope = fileTab
  var localNames = initHashSet[string]()
  var paramNames = initHashSet[string]()
  for d in params:
    scope[d.name] = d
    localNames.incl(d.name)
    paramNames.incl(d.name)
  for d in body:
    scope[d.name] = d
    localNames.incl(d.name)
  let inLoop = loopMask(tokens, lo, hi)
  var d: CDecl

  # CON41-C, MSC40-C, ENV31-C, and the calls a line can see.
  if fn.isInline and not fn.isStatic:
    for b in body:
      if b.isStatic and not b.cnst:
        findings.add(path, tokens[b.at].line, "MSC40-C",
          "inline function '" & fn.name & "' defines a modifiable static", true)
    var named = initHashSet[string]()
    for k in lo ..< hi:
      if plainIdent(tokens, k) and tokens[k].text in fileStatic and
          tokens[k].text notin localNames and tokens[k].text notin named and
          not memberBefore(tokens, k):
        named.incl(tokens[k].text)
        findings.add(path, tokens[k].line, "MSC40-C",
          "inline function '" & fn.name & "' refers to static '" & tokens[k].text & "'", true)
  var envp = ""
  if fn.name == "main" and params.len == 3:
    envp = params[2].name
  var envChanged = false
  var envDone = false

  # Straight-line facts. A control word clears them.
  var lit = initHashSet[string]()
  var streams = initTable[string, string]()
  var checked = initTable[string, int]()
  var joined = initHashSet[string]()
  var locked = initHashSet[string]()
  var lockOrder: seq[string] = @[]
  var passedAp = initHashSet[string]()
  var gotPos = initHashSet[string]()
  var fgetsBufs = initHashSet[string]()
  var zeroed = false
  var pending = false
  var declAts = initHashSet[int]()
  for b in body:
    declAts.incl(b.at)
  var stores: seq[(int, string, bool)] = @[]
  for b in body:
    if b.initLo >= 0:
      stores.add (b.initHi, b.name, callAt(tokens, b.initLo) and tokens[b.initLo].text == "aligned_alloc")
  for k in lo ..< hi:
    if plainIdent(tokens, k) and simpleAssign(tokens, k + 1) and not memberBefore(tokens, k):
      var m = k + 2
      if tx(tokens, m) == "(":
        let close = matchDelim(tokens, m, "(", ")")
        if close > m:
          m = close + 1
      stores.add (rhsEnd(tokens, k + 2, hi), tokens[k].text,
        callAt(tokens, m) and tokens[m].text == "aligned_alloc")
  var noTerm = initHashSet[string]()
  for b in body:
    if b.initLo >= 0 and isCharDecl(b) and b.stars == 0 and b.dims.len == 1 and b.dims[0] > 0 and
        stringsOnly(tokens, b.initLo, b.initHi):
      var n = 0
      for m in b.initLo ..< b.initHi:
        if tokens[m].kind == tkStr:
          n += literalChars(tokens[m].span)
      if n == b.dims[0]:
        noTerm.incl(b.name)
  var known = initTable[string, int64]()
  for k in lo ..< hi:
    let t = tokens[k].text
    # ARR32-C a variable-length array bound known here to be zero or negative.
    if t in ctrlWords or t in ["{", "}"]:
      known.clear()
    elif plainIdent(tokens, k) and not memberBefore(tokens, k):
      if k in declAts and tx(tokens, k + 1) == "[" and plainIdent(tokens, k + 2) and
          tx(tokens, k + 3) == "]" and tokens[k + 2].text in known and known[tokens[k + 2].text] <= 0:
        findings.add(path, tokens[k].line, "ARR32-C",
          "bound '" & tokens[k + 2].text & "' of '" & t & "' is not positive", true)
      var storeLo = -1
      var storeHi = -1
      if k in declAts and lookup(scope, t, d) and d.at == k and d.initLo >= 0:
        storeLo = d.initLo
        storeHi = d.initHi
      elif simpleAssign(tokens, k + 1):
        storeLo = k + 2
        storeHi = rhsEnd(tokens, k + 2, hi)
      if storeLo >= 0:
        let v = intOperand(tokens, storeLo, storeHi)
        if v.ok and v.mag <= uint64(high(int32)):
          known[t] = if v.neg: -int64(v.mag) else: int64(v.mag)
        else:
          known.del(t)
      elif assignEq(tokens, k + 1) >= 0 or tx(tokens, k - 1) == "&" or
          (tx(tokens, k + 1) in ["+", "-"] and tx(tokens, k + 2) == tx(tokens, k + 1)) or
          (tx(tokens, k - 1) in ["+", "-"] and tx(tokens, k - 2) == tx(tokens, k - 1)):
        known.del(t)
    if t in ctrlWords and t notin ["if", "while", "for", "switch"]:
      streams.clear()
      joined.clear()
      if t in ["else", "case", "default", "goto", "return", "break", "continue"]:
        lockOrder.setLen(0)
        locked.clear()
    if t in ["if", "while", "for", "switch", "do"]:
      streams.clear()
      joined.clear()
    if envp.len > 0 and callAt(tokens, k) and t in ["setenv", "putenv", "unsetenv"]:
      envChanged = true
    if envp.len > 0 and envChanged and not envDone and t == envp and plainIdent(tokens, k) and
        not memberBefore(tokens, k):
      envDone = true
      findings.add(path, tokens[k].line, "ENV31-C",
        "'" & envp & "' is read after the environment changed", true)
    if t == "errno" and plainIdent(tokens, k):
      if simpleAssign(tokens, k + 1):
        zeroed = true
        pending = false
      elif pending:
        pending = false
        findings.add(path, tokens[k].line, "ERR30-C", "errno read without being set to zero first", true)
    # STR30-C stores into a pointer that holds a string literal.
    if plainIdent(tokens, k) and not memberBefore(tokens, k) and lookup(scope, t, d) and
        isCharDecl(d) and d.stars == 1 and d.dims.len == 0 and not d.cnst:
      if k == d.at:
        if d.initLo >= 0 and stringsOnly(tokens, d.initLo, d.initHi):
          lit.incl(t)
        else:
          lit.excl(t)
      elif simpleAssign(tokens, k + 1) and tx(tokens, k - 1) != "*":
        let stop = rhsEnd(tokens, k + 2, hi)
        if stringsOnly(tokens, k + 2, stop): lit.incl(t) else: lit.excl(t)
      elif t in lit:
        var write = false
        if tx(tokens, k + 1) == "[":
          let close = matchDelim(tokens, k + 1, "[", "]")
          write = close > 0 and (assignEq(tokens, close + 1) >= 0 or
            (tx(tokens, close + 1) in ["+", "-"] and tx(tokens, close + 2) == tx(tokens, close + 1)))
        elif tx(tokens, k - 1) == "*" and not operandEnd(tokens, k - 2):
          var after = k + 1
          if tx(tokens, after) in ["+", "-"] and tx(tokens, after + 1) == tx(tokens, after):
            after += 2
          write = assignEq(tokens, after) >= 0
        elif tx(tokens, k - 1) == "(" and tx(tokens, k - 2) == "*" and not operandEnd(tokens, k - 3):
          let close = matchDelim(tokens, k - 1, "(", ")")
          write = close > 0 and assignEq(tokens, close + 1) >= 0
        if write:
          findings.add(path, tokens[k].line, "STR30-C", "string literal is modified through '" & t & "'", true)
    if tokens[k].kind == tkStr and tx(tokens, k + 1) == "[":
      let close = matchDelim(tokens, k + 1, "[", "]")
      if close > 0 and assignEq(tokens, close + 1) >= 0:
        findings.add(path, tokens[k].line, "STR30-C", "string literal is modified", true)
    # ARR30-C a constant index outside a constant bound.
    if plainIdent(tokens, k) and tx(tokens, k + 1) == "[" and not memberBefore(tokens, k) and
        lookup(scope, t, d) and d.stars == 0 and d.dims.len > 0 and d.dims[0] > 0 and
        k notin declAts and not d.isFunc and not d.fnPtr and t notin paramNames:
      let close = matchDelim(tokens, k + 1, "[", "]")
      let idx = intOperand(tokens, k + 2, close)
      let prev = tx(tokens, k - 1)
      let unevaluated = prev == "sizeof" or (prev == "(" and tx(tokens, k - 2) == "sizeof")
      let address = prev == "&" and not operandEnd(tokens, k - 2) and close + 1 < hi and
        tx(tokens, close + 1) != "["
      if idx.ok and not unevaluated and close > 0:
        let bound = uint64(d.dims[0])
        if idx.neg or idx.mag > bound or (idx.mag == bound and not address):
          findings.add(path, tokens[k].line, "ARR30-C",
            "constant index is outside '" & t & "'", true)
    # ARR37-C arithmetic on the address of an object that is not an array.
    if t == "&" and not operandEnd(tokens, k - 1) and tx(tokens, k - 1) != "&" and
        tx(tokens, k + 1) != "&" and plainIdent(tokens, k + 1) and
        lookup(scope, tokens[k + 1].text, d) and d.dims.len == 0 and not d.isFunc:
      var after = k + 2
      if tx(tokens, k - 1) == "(" and tx(tokens, k + 2) == ")":
        after = k + 3
      let nx = tx(tokens, after)
      var e: CDecl
      let intRight = tokens.len > after + 1 and (tokens[after + 1].kind == tkNum or
        (plainIdent(tokens, after + 1) and lookup(scope, tokens[after + 1].text, e) and
         e.stars == 0 and e.dims.len == 0 and e.base in ["int", "long", "long long", "short", "char"]))
      let arith = (nx == "+" and tx(tokens, after + 1) notin ["+", "="]) or
        (nx == "-" and tx(tokens, after + 1) notin ["-", "=", ">"] and intRight)
      let before = tx(tokens, k - 1) == "+" and tx(tokens, k - 2) != "+" and
        operandEnd(tokens, k - 2) and tx(tokens, k + 2) notin ["[", ".", "-", "("]
      if (arith and tx(tokens, k + 2) notin ["[", "."]) or before:
        findings.add(path, tokens[k].line, "ARR37-C",
          "arithmetic on the address of '" & tokens[k + 1].text & "', which is not an array", true)
    # ARR39-C a pointer offset that is already scaled by sizeof.
    if plainIdent(tokens, k) and not memberBefore(tokens, k) and lookup(scope, t, d) and
        not d.isFunc and not d.fnPtr and
        (d.base in ["short", "int", "long", "long long", "float", "double", "long double",
          "_Bool", "bool"] or d.base.startsWith("struct ") or d.base.startsWith("union ") or
          (d.base.len == 0 and d.sign.len > 0)) and
        (d.stars >= 1 or d.dims.len > 0) and k != d.at and
        tx(tokens, k - 1) notin ["*", "&", ")", "sizeof"] and
        tx(tokens, k + 1) in ["+", "-"] and tx(tokens, k + 2) notin [tx(tokens, k + 1), ">"]:
      var start = k + 2
      var stops = @[";", ",", ")", "]", "}", "?", ":", "+", "-", "<", ">", "=", "!", "&", "|", "^"]
      if tx(tokens, k + 2) == "=":
        start = k + 3
        stops = @[";", ",", ")", "]", "}"]
      var depth = 0
      var m = start
      var scaled = false
      var divided = false
      while m < hi:
        let s = tokens[m].text
        if s in ["(", "["]:
          inc depth
        elif s in [")", "]"] and depth > 0:
          dec depth
        elif depth == 0 and s in stops:
          break
        if s == "sizeof":
          scaled = true
        elif s == "/":
          divided = true
        inc m
      if scaled and not divided:
        findings.add(path, tokens[k].line, "ARR39-C",
          "offset of '" & t & "' is already scaled by sizeof", true)
    # ARR36-C two different arrays subtracted or compared.
    if plainIdent(tokens, k) and not memberBefore(tokens, k) and lookup(scope, t, d) and
        d.stars == 0 and d.dims.len > 0 and k != d.at and t notin paramNames and
        tx(tokens, k - 1) notin ["&", "*", "sizeof"]:
      var other = -1
      let op = tx(tokens, k + 1)
      if op == "-" and tx(tokens, k + 2) notin ["-", "=", ">"]:
        other = k + 2
      elif op in ["<", ">"] and tx(tokens, k + 2) != op:
        other = if tx(tokens, k + 2) == "=": k + 3 else: k + 2
      var e: CDecl
      if other > 0 and plainIdent(tokens, other) and tokens[other].text != t and
          lookup(scope, tokens[other].text, e) and e.stars == 0 and e.dims.len > 0 and
          tokens[other].text notin paramNames and tx(tokens, other + 1) notin ["[", "(", "."]:
        findings.add(path, tokens[k].line, "ARR36-C",
          "'" & t & "' and '" & tokens[other].text & "' are different arrays", true)
    if t == "&" and not operandEnd(tokens, k - 1) and plainIdent(tokens, k + 1) and
        tx(tokens, k + 2) == "[" and lookup(scope, tokens[k + 1].text, d) and d.stars == 0 and
        d.dims.len > 0:
      let close = matchDelim(tokens, k + 2, "[", "]")
      var e: CDecl
      if close > 0 and tx(tokens, close + 1) == "-" and tx(tokens, close + 2) == "&" and
          plainIdent(tokens, close + 3) and tokens[close + 3].text != tokens[k + 1].text and
          tx(tokens, close + 4) == "[" and lookup(scope, tokens[close + 3].text, e) and
          e.stars == 0 and e.dims.len > 0:
        findings.add(path, tokens[k].line, "ARR36-C",
          "'" & tokens[k + 1].text & "' and '" & tokens[close + 3].text & "' are different arrays", true)
    # EXP39-C and EXP40-C through `*(T *)&name`.
    if t == "*" and not operandEnd(tokens, k - 1) and tx(tokens, k + 1) == "(":
      let close = matchDelim(tokens, k + 1, "(", ")")
      if close > k + 2 and tokens[close - 1].text == "*" and tx(tokens, close + 1) == "&" and
          plainIdent(tokens, close + 2) and lookup(scope, tokens[close + 2].text, d) and
          d.stars == 0 and d.dims.len == 0 and tx(tokens, close + 3) notin ["[", ".", "-"]:
        var words: seq[string] = @[]
        var plain = true
        for m in k + 2 ..< close - 1:
          if tokens[m].text in cBase or tokens[m].text in cQual:
            words.add tokens[m].text
          else:
            plain = false
        let castBase = typeOfWords(words)
        let target = tokens[close + 2].text
        if plain and castBase.len > 0 and castBase notin ["char", "void"] and
            d.base in ["short", "int", "long", "long long", "float", "double", "long double", "char"] and
            castBase != d.base and not d.isTypedef:
          findings.add(path, tokens[k].line, "EXP39-C",
            "'" & target & "' is read through an incompatible type", true)
        if d.cnst and (assignEq(tokens, close + 3) >= 0 or
            (tx(tokens, close + 3) in ["+", "-"] and tx(tokens, close + 4) == tx(tokens, close + 3))):
          findings.add(path, tokens[k].line, "EXP40-C", "constant '" & target & "' is modified", true)
    if plainIdent(tokens, k) and not memberBefore(tokens, k) and lookup(scope, t, d) and
        d.cnst and d.stars == 0 and d.dims.len == 0 and k != d.at and not d.isFunc and
        tx(tokens, k - 1) notin ["*", "&"] and
        (assignEq(tokens, k + 1) >= 0 or (tx(tokens, k + 1) in ["+", "-"] and tx(tokens, k + 2) == tx(tokens, k + 1)) or
         (tx(tokens, k - 1) in ["+", "-"] and tx(tokens, k - 2) == tx(tokens, k - 1))):
      findings.add(path, tokens[k].line, "EXP40-C", "constant '" & t & "' is modified", true)
    # EXP36-C a char pointer cast to a pointer of a stricter type.
    if t == "(" and not operandEnd(tokens, k - 1):
      let close = matchDelim(tokens, k, "(", ")")
      if close > k + 2 and tokens[close - 1].text == "*" and tokens[close - 2].text != "*":
        var base = ""
        var words = true
        var m = k + 1
        while m < close - 1:
          let w = tokens[m].text
          if w == "struct" and plainIdent(tokens, m + 1):
            base = "struct"
            m += 2
            continue
          if w in ["short", "int", "long", "float", "double"]:
            base = w
          elif w notin ["signed", "unsigned"] and w notin cQual:
            words = false
          inc m
        if words and base.len > 0:
          var src = ""
          if plainIdent(tokens, close + 1) and tx(tokens, close + 2) notin ["[", ".", "(", "-"] and
              lookup(scope, tokens[close + 1].text, d) and isCharDecl(d) and
              ((d.stars == 1 and d.dims.len == 0) or (d.stars == 0 and d.dims.len > 0)):
            src = tokens[close + 1].text
          elif tx(tokens, close + 1) == "&" and plainIdent(tokens, close + 2) and
              tx(tokens, close + 3) notin ["[", ".", "-"] and lookup(scope, tokens[close + 2].text, d) and
              isCharDecl(d) and d.stars == 0 and d.dims.len == 0:
            src = tokens[close + 2].text
          if src.len > 0:
            findings.add(path, tokens[k].line, "EXP36-C",
              "'" & src & "' is cast to a more strictly aligned pointer", true)
    # FIO37-C `buf[strlen(buf) - 1]` after fgets.
    if plainIdent(tokens, k) and t in fgetsBufs and tx(tokens, k + 1) == "[" and
        tx(tokens, k + 2) == "strlen" and tx(tokens, k + 3) == "(" and tx(tokens, k + 4) == t and
        tx(tokens, k + 5) == ")" and tx(tokens, k + 6) == "-" and tx(tokens, k + 7) == "1" and
        tx(tokens, k + 8) == "]":
      findings.add(path, tokens[k].line, "FIO37-C", "fgets result in '" & t & "' may be empty", true)
    # FIO38-C a FILE object.
    if plainIdent(tokens, k) and not memberBefore(tokens, k) and lookup(scope, t, d) and
        d.base == "FILE" and d.stars == 0 and d.dims.len == 0 and not d.isFunc and not d.isExtern:
      if (k == d.at and d.initLo >= 0) or (k != d.at and simpleAssign(tokens, k + 1)):
        findings.add(path, tokens[k].line, "FIO38-C", "FILE object '" & t & "' is a copy", true)
    if t == "*" and not operandEnd(tokens, k - 1) and plainIdent(tokens, k + 1) and
        simpleAssign(tokens, k + 2) and tx(tokens, k + 3) == "*" and plainIdent(tokens, k + 4) and
        tx(tokens, k + 5) == ";" and lookup(scope, tokens[k + 1].text, d) and d.base == "FILE" and
        d.stars == 1:
      var e: CDecl
      if lookup(scope, tokens[k + 4].text, e) and e.base == "FILE" and e.stars == 1:
        findings.add(path, tokens[k].line, "FIO38-C", "FILE object is copied", true)
    # CON40-C an atomic name read again in its own assignment.
    if plainIdent(tokens, k) and simpleAssign(tokens, k + 1) and lookup(scope, t, d) and
        (d.atomic or d.base.startsWith("atomic_")) and d.stars == 0 and
        tx(tokens, prevSig(tokens, k - 1)) in [";", "{", "}", ")", "else"]:
      let stop = rhsEnd(tokens, k + 2, hi)
      for m in k + 2 ..< stop:
        if tokens[m].text == t and plainIdent(tokens, m) and not memberBefore(tokens, m):
          findings.add(path, tokens[k].line, "CON40-C", "atomic '" & t & "' is read twice", true)
          break
    if not callAt(tokens, k):
      continue
    let args = callArgs(tokens, k + 1)
    template argName(n: int): string =
      (if args.len > n: nameArg(tokens, args[n][0], args[n][1]) else: "")
    template argAddr(n: int): string =
      (if args.len > n: addrArg(tokens, args[n][0], args[n][1]) else: "")
    case t
    of "atomic_compare_exchange_weak", "atomic_compare_exchange_weak_explicit":
      if not inLoop[k - lo]:
        findings.add(path, tokens[k].line, "CON41-C", "'" & t & "' is not in a loop", true)
    of "strtol", "strtoll", "strtoul", "strtoull", "strtoimax", "strtoumax", "strtod",
       "strtof", "strtold", "wcstol", "wcstoll", "wcstoul", "wcstoull", "wcstod", "wcstof",
       "wcstold":
      pending = not zeroed
      zeroed = false
    of "fgets", "fgetws":
      if argName(0).len > 0:
        fgetsBufs.incl(argName(0))
    of "aligned_alloc":
      discard
    of "realloc":
      var fromAligned = false
      for (at, who, isAligned) in stores:
        if at < k and who == argName(0):
          fromAligned = isAligned
      if fromAligned:
        findings.add(path, tokens[k].line, "MEM36-C",
          "realloc of '" & argName(0) & "' from aligned_alloc", true)
    of "thrd_join", "thrd_detach", "pthread_join", "pthread_detach":
      let th = argName(0)
      if th.len > 0:
        if th in joined:
          findings.add(path, tokens[k].line, "CON39-C", "thread '" & th & "' is joined or detached twice", true)
        joined.incl(th)
    of "thrd_create", "pthread_create":
      let th = argAddr(0)
      joined.excl(th)
      let argAt = if t == "thrd_create": 2 else: 3
      let shared = argAddr(argAt)
      if shared.len > 0 and shared in localNames and lookup(scope, shared, d) and not d.isStatic:
        var waited = false
        for m in k ..< hi:
          if callAt(tokens, m) and tokens[m].text in ["thrd_join", "pthread_join"]:
            let ja = callArgs(tokens, m + 1)
            if ja.len > 0 and nameArg(tokens, ja[0][0], ja[0][1]) == th:
              waited = true
        if not waited:
          findings.add(path, tokens[k].line, "CON34-C",
            "automatic '" & shared & "' is shared with a thread that is not joined", true)
    of "mtx_lock", "pthread_mutex_lock":
      var m = argAddr(0)
      if m.len == 0:
        m = argName(0)
      if m.len > 0:
        for held in lockOrder:
          if held != m:
            pairs.add (held, m, tokens[k].line)
        locked.incl(m)
        lockOrder.add(m)
    of "mtx_unlock", "pthread_mutex_unlock":
      var m = argAddr(0)
      if m.len == 0:
        m = argName(0)
      locked.excl(m)
      let at = lockOrder.find(m)
      if at >= 0:
        lockOrder.delete(at)
    of "mtx_destroy", "pthread_mutex_destroy":
      var m = argAddr(0)
      if m.len == 0:
        m = argName(0)
      if m in locked:
        findings.add(path, tokens[k].line, "CON31-C", "mutex '" & m & "' is destroyed while locked", true)
    of "va_start", "va_end":
      passedAp.excl(argName(0))
    of "va_copy":
      passedAp.excl(argName(0))
      if argName(1) in passedAp:
        findings.add(path, tokens[k].line, "MSC39-C", "va_list '" & argName(1) & "' is indeterminate", true)
    of "va_arg":
      if argName(0) in passedAp:
        findings.add(path, tokens[k].line, "MSC39-C", "va_list '" & argName(0) & "' is indeterminate", true)
    of "fgetpos":
      gotPos.incl(argAddr(1))
    of "fsetpos":
      let pos = argAddr(1)
      if pos.len > 0 and pos in localNames and pos notin gotPos and lookup(scope, pos, d) and
          d.base == "fpos_t" and d.stars == 0:
        findings.add(path, tokens[k].line, "FIO44-C", "'" & pos & "' was not set by fgetpos", true)
    else:
      discard
    # Arguments that pass a va_list, or that take an fpos_t's address.
    if t notin ["va_start", "va_end", "va_copy", "va_arg"]:
      for n in 0 ..< args.len:
        let a = argName(n)
        if a.len > 0 and lookup(scope, a, d) and d.base == "va_list" and d.stars == 0:
          if a in passedAp:
            findings.add(path, tokens[k].line, "MSC39-C", "va_list '" & a & "' is indeterminate", true)
          passedAp.incl(a)
        let p = argAddr(n)
        if p.len > 0 and t notin ["fsetpos", "memset"]:
          gotPos.incl(p)
    # FIO39-C a read and a write on one stream with no positioning between.
    var slot = -1
    var kind = ""
    case t
    of "fgetc", "getc", "fscanf", "fgetwc", "getwc", "vfscanf": (slot, kind) = (0, "in")
    of "ungetc": (slot, kind) = (1, "in")
    of "fgets", "fgetws": (slot, kind) = (2, "in")
    of "fread": (slot, kind) = (3, "in")
    of "fputc", "putc", "fputs", "fputwc", "putwc", "fputws": (slot, kind) = (1, "out")
    of "fprintf", "vfprintf", "fwprintf": (slot, kind) = (0, "out")
    of "fwrite": (slot, kind) = (3, "out")
    of "fseek", "fsetpos", "rewind": (slot, kind) = (0, "seek")
    of "fflush": (slot, kind) = (0, "flush")
    else: discard
    if slot >= 0:
      let s = argName(slot)
      if s.len > 0:
        let was = streams.getOrDefault(s)
        if kind == "seek":
          streams.del(s)
        elif kind == "flush":
          if was == "out":
            streams.del(s)
        else:
          if was.len > 0 and was != kind:
            findings.add(path, tokens[k].line, "FIO39-C",
              "stream '" & s & "' switches between input and output with no positioning", true)
          streams[s] = kind
    # FIO45-C a name checked and then opened.
    var key = ""
    if args.len > 0:
      let (a, b) = stripParens(tokens, args[0][0], args[0][1])
      if b - a == 1 and plainIdent(tokens, a):
        key = tokens[a].text
      elif b - a == 1 and tokens[a].kind == tkStr:
        key = "\"" & tokens[a].span
    if key.len > 0:
      if t in ["access", "stat", "lstat"]:
        checked[key] = k
      elif t in ["fopen", "freopen", "open", "remove", "rename", "unlink", "chmod", "chown"] and
          key in checked:
        findings.add(path, tokens[k].line, "FIO45-C", "file is checked and then used by '" & t & "'", true)
    # STR37-C, STR32-C, ARR38-C, and STR30-C on arguments.
    if t in ["isalnum", "isalpha", "isblank", "iscntrl", "isdigit", "isgraph", "islower", "isprint",
             "ispunct", "isspace", "isupper", "isxdigit", "tolower", "toupper"] and args.len == 1 and
        charExpr(tokens, args[0][0], args[0][1], scope):
      findings.add(path, tokens[k].line, "STR37-C", "argument of '" & t & "' may be negative", true)
    var strArgs: seq[int] = @[]
    case t
    of "strlen", "strdup", "puts", "atoi", "atol", "atof", "strtol", "strtoul", "strtod": strArgs = @[0]
    of "strcmp", "strcoll", "strstr", "strspn", "strcspn", "strpbrk": strArgs = @[0, 1]
    of "strchr", "strrchr", "fputs": strArgs = @[0]
    of "strcpy", "strcat": strArgs = @[1]
    else: discard
    for n in strArgs:
      if argName(n) in noTerm:
        findings.add(path, tokens[k].line, "STR32-C",
          "'" & argName(n) & "' has no null terminator", true)
    var sized: seq[(int, int)] = @[]
    case t
    of "memset", "strncpy": sized = @[(0, 2)]
    of "memcpy", "memmove": sized = @[(0, 2), (1, 2)]
    of "fgets", "snprintf": sized = @[(0, 1)]
    else: discard
    for (objAt, sizeAt) in sized:
      let a = argName(objAt)
      if a.len > 0 and args.len > sizeAt and lookup(scope, a, d) and isCharDecl(d) and
          d.stars == 0 and d.dims.len == 1 and d.dims[0] > 0:
        let n = intOperand(tokens, args[sizeAt][0], args[sizeAt][1])
        if n.ok and not n.neg and n.mag > uint64(d.dims[0]):
          findings.add(path, tokens[k].line, "ARR38-C", "size is larger than '" & a & "'", true)
    if t in ["strcpy", "strcat", "strncpy", "strncat", "memset", "memcpy", "memmove", "strtok",
             "sprintf", "snprintf", "fgets"] and argName(0) in lit:
      findings.add(path, tokens[k].line, "STR30-C",
        "string literal is modified through '" & argName(0) & "'", true)
    # EXP42-C a struct compared by memcmp, and FLP37-C a floating object.
    if t == "memcmp":
      for n in 0 .. 1:
        let adr = argAddr(n)
        let plain = argName(n)
        if adr.len > 0 and lookup(scope, adr, d) and d.stars == 0:
          if d.base.startsWith("struct ") and d.dims.len == 0:
            findings.add(path, tokens[k].line, "EXP42-C", "memcmp compares the padding of '" & adr & "'", true)
            break
          if d.base in ["float", "double", "long double"]:
            findings.add(path, tokens[k].line, "FLP37-C", "memcmp compares floating '" & adr & "'", true)
            break
        if plain.len > 0 and lookup(scope, plain, d):
          if d.base.startsWith("struct ") and d.stars == 1:
            findings.add(path, tokens[k].line, "EXP42-C", "memcmp compares the padding of '" & plain & "'", true)
            break
          if d.base in ["float", "double", "long double"] and (d.stars == 1 or d.dims.len > 0):
            findings.add(path, tokens[k].line, "FLP37-C", "memcmp compares floating '" & plain & "'", true)
            break

  # Assignments from aligned_alloc, and MEM35-C sizeof of the pointer itself.
  for k in lo ..< hi:
    if not (callAt(tokens, k) and tokens[k].text in ["malloc", "calloc", "realloc", "aligned_alloc"]):
      continue
    var back = prevSig(tokens, k - 1)
    if tx(tokens, back) == ")":
      var depth = 0
      var m = back
      while m > lo:
        if tokens[m].text == ")":
          inc depth
        elif tokens[m].text == "(":
          dec depth
          if depth == 0:
            break
        dec m
      back = prevSig(tokens, m - 1)
    if tx(tokens, back) != "=" or not simpleAssign(tokens, back):
      continue
    let dest = prevSig(tokens, back - 1)
    if not plainIdent(tokens, dest) or memberBefore(tokens, dest):
      continue
    let name = tokens[dest].text
    let args = callArgs(tokens, k + 1)
    let sizeAt = if tokens[k].text == "malloc": 0 else: 1
    if args.len > sizeAt and lookup(scope, name, d) and d.stars == 1 and d.base != "void":
      var m = args[sizeAt][0]
      while m < args[sizeAt][1]:
        if tokens[m].text == "sizeof":
          let n = m + 1
          if (tx(tokens, n) == "(" and tx(tokens, n + 1) == name and tx(tokens, n + 2) == ")") or
              (tx(tokens, n) == name and tx(tokens, n + 1) notin ["[", ".", "-", "("]):
            findings.add(path, tokens[k].line, "MEM35-C",
              "size is the size of the pointer '" & name & "'", true)
            break
        inc m

  # STR34-C, INT31-C, FLP34-C, and FLP36-C on a store of a constant or a char.
  for tg in targetsIn(tokens, lo, hi, scope, body):
    citeStore(findings, path, tokens, tg, scope)

  # MEM31-C and FIO42-C: a local that holds an allocation or a stream, is
  # never released, and never leaves the function.
  for b in body:
    if b.isStatic or b.stars == 0 or b.dims.len != 0:
      continue
    var releaseFn, rule = ""
    var opened = -1
    var released = false
    var escaped = false
    var live = false
    for k in lo ..< hi:
      if not (plainIdent(tokens, k) and tokens[k].text == b.name) or memberBefore(tokens, k):
        continue
      var storeAt = -1
      if k == b.at and b.initLo >= 0:
        storeAt = b.initLo
      elif k != b.at and simpleAssign(tokens, k + 1) and
          tx(tokens, prevSig(tokens, k - 1)) in [";", "{", "}", ")", "else"]:
        storeAt = k + 2
      if storeAt >= 0:
        var selfRef = false
        for q in storeAt ..< rhsEnd(tokens, storeAt, hi):
          if tokens[q].text == b.name:
            selfRef = true
        if live and not released and not escaped and not selfRef:
          findings.add(path, tokens[opened].line, rule, "'" & b.name & "' is overwritten before it is released", true)
        let got = allocAt(tokens, storeAt, hi)
        live = got.rule.len > 0
        if live:
          rule = got.rule
          releaseFn = got.release
          opened = k
          released = false
          escaped = false
        continue
      if not live:
        continue
      # A use. Find the call it is an argument of, if any.
      var depth = 0
      var m = k - 1
      var inCall = ""
      while m >= lo:
        let s = tokens[m].text
        if s in [")", "]"]:
          inc depth
        elif s in ["(", "["]:
          if depth == 0:
            if s == "(" and callAt(tokens, m - 1):
              inCall = tokens[m - 1].text
              break
          else:
            dec depth
        elif depth == 0 and s in [";", "{", "}"]:
          break
        dec m
      let first = tx(tokens, prevSig(tokens, k - 1))
      if inCall == releaseFn or inCall == "realloc":
        released = true
      elif inCall.len > 0:
        const quietUse = ["memcpy", "memmove", "memset", "strcpy", "strncpy", "strcat", "strncat",
          "strlen", "strcmp", "strncmp", "memcmp", "sprintf", "snprintf", "printf", "fprintf",
          "puts", "fputs", "fgets", "fread", "fwrite", "sscanf", "fputc", "putc", "fgetc", "getc",
          "fscanf", "fseek", "ftell", "rewind", "fflush", "feof", "ferror", "clearerr", "setvbuf",
          "setbuf", "fgetpos", "fsetpos", "ungetc", "vfprintf"]
        if inCall notin quietUse:
          escaped = true
      if first in ["=", "return", "&", ",", "{"] and inCall.len == 0:
        if first == "=" and not simpleAssign(tokens, prevSig(tokens, k - 1)):
          discard
        else:
          escaped = true
      if first == ")" and inCall.len == 0:
        escaped = true
      for q in countdown(k - 1, lo):
        if tokens[q].text in [";", "{", "}"]:
          break
        if tokens[q].text == "return":
          escaped = true
          break
    if live and not released and not escaped:
      findings.add(path, tokens[opened].line, rule, "'" & b.name & "' is never released", true)

proc mirrorCert(findings: var seq[Finding]) =
  ## DCL30-C on every 18.6 site, and EXP32-C on every 11.8 cast that removes volatile.
  var extra: seq[Finding] = @[]
  for f in findings:
    if f.rule == "18.6":
      extra.add Finding(path: f.path, line: f.line, rule: "DCL30-C", text: f.text, required: true)
    elif f.rule == "11.8" and "volatile" in f.text:
      extra.add Finding(path: f.path, line: f.line, rule: "EXP32-C", text: f.text, required: true)
  for f in extra:
    findings.add f

proc citeCert(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  let scan = fileScan(tokens)
  var fileTab: Scope = initTable[string, CDecl]()
  var fileStatic = initHashSet[string]()
  for d in scan.decls:
    if d.name.len > 0:
      fileTab[d.name] = d
      if d.isStatic and not d.isTypedef:
        fileStatic.incl(d.name)
  certVaArg(findings, path, tokens)
  citeIntLiterals(findings, path, tokens)
  citeFormatCount(findings, path, tokens)
  citeBitwiseBool(findings, path, tokens)
  citeOverlap(findings, path, tokens)
  citeStreamArg(findings, path, tokens)
  citeSeedDomain(findings, path, tokens)
  citeFlexObject(findings, path, tokens)
  citeMacroIdent(findings, path, tokens, scan.decls, scan.fns)
  citeUcnPaste(findings, path, tokens)
  citeLinkage(findings, path, tokens, scan.decls)
  certHandlers(findings, path, tokens, scan.fns, fileTab)
  var pairs: seq[(string, string, int)] = @[]
  citeTemporary(findings, path, tokens)
  for fn in scan.fns:
    certBody(findings, path, tokens, fn, fileTab, fileStatic, pairs)
    citeAsctime(findings, path, tokens, fn)
    citeFgetsFail(findings, path, tokens, fn)
  for d in scan.decls:
    if d.initLo >= 0:
      citeStore(findings, path, tokens, Target(decl: d, lo: d.initLo, hi: d.initHi,
        line: tokens[d.at].line), fileTab)
  ## CON35-C. Two locks taken in both orders in this file.
  for (a, b, line) in pairs:
    for (c, e, other) in pairs:
      if c == b and e == a:
        findings.add(path, line, "CON35-C", "'" & a & "' and '" & b & "' are locked in both orders", true)
        break
