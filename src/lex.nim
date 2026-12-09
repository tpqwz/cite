import std/strutils

## C tokens with line numbers. Comments and character constants are not
## tokens. A string literal is a token whose text is `"`. The characters
## between the quotes are `span`, for a rule that asks for them. A directive
## is one token, including a backslash-newline continuation.

type
  TokKind* = enum
    tkIdent, tkNum, tkPunct, tkPp, tkStr
  Tok* = object
    kind*: TokKind
    text*: string
    line*: int
    span*: string

proc isIdentStart(c: char): bool =
  c in {'a' .. 'z', 'A' .. 'Z', '_'}

proc isIdentCont(c: char): bool =
  isIdentStart(c) or c in {'0' .. '9'}

const spacedHeaders = ["else", "do", "struct", "union", "enum"]

proc spacedTokens(line: string, inComment: var bool): tuple[indent: int, toks: seq[string], pp: bool] =
  ## Code tokens on one line. Strings, comments, and a leading `#` are skipped.
  ## A `/*` comment stays open onto the next line.
  result = (indent: 0, toks: @[], pp: false)
  var i = 0
  var col = 0
  var started = false
  if inComment:
    while i + 1 < line.len and not (line[i] == '*' and line[i + 1] == '/'):
      inc i
    if i + 1 < line.len:
      inComment = false
      i += 2
    else:
      return
  while i < line.len:
    let c = line[i]
    if not started and (c == ' ' or c == '\t'):
      if c == '\t':
        col = (col div 8 + 1) * 8
      else:
        inc col
      inc i
      continue
    if not started and c == '#':
      result.indent = col
      result.pp = true
      return
    started = true
    if c == ' ' or c == '\t':
      inc i
      continue
    if c == '/' and i + 1 < line.len and line[i + 1] == '/':
      break
    if c == '/' and i + 1 < line.len and line[i + 1] == '*':
      i += 2
      while i + 1 < line.len and not (line[i] == '*' and line[i + 1] == '/'):
        inc i
      if i + 1 < line.len:
        i += 2
      else:
        inComment = true
        break
      continue
    if c == '"' or c == '\'':
      let quote = c
      inc i
      while i < line.len and line[i] != quote:
        if line[i] == '\\' and i + 1 < line.len:
          i += 2
        else:
          inc i
      if i < line.len:
        inc i
      if quote == '"':
        result.toks.add("\"")
      else:
        result.toks.add("'")
      continue
    if isIdentStart(c):
      var j = i + 1
      while j < line.len and isIdentCont(line[j]):
        inc j
      result.toks.add(line[i ..< j])
      i = j
      continue
    if c in {'0' .. '9'}:
      var j = i + 1
      while j < line.len and line[j] in {'0' .. '9', 'x', 'X', 'a' .. 'f', 'A' .. 'F', '.', 'u', 'U', 'l', 'L'}:
        inc j
      result.toks.add(line[i ..< j])
      i = j
      continue
    result.toks.add($c)
    inc i
  result.indent = col

proc opensSpaced(toks: seq[string]): bool =
  ## A trailing colon that offside turns into `{`. A label, `case`, and
  ## `default` stay colons.
  let n = toks.len
  if n == 0 or toks[n - 1] != ":":
    return false
  if toks[0] in ["case", "default"]:
    return false
  if n == 2 and toks[0] notin spacedHeaders:
    return false
  if n >= 2 and toks[n - 2] == ")":
    return true
  for tok in toks:
    if tok in spacedHeaders:
      return true
  false

proc replaceLastColon(line: string): string =
  var quote = '\0'
  var last = -1
  var i = 0
  while i < line.len:
    let c = line[i]
    if quote != '\0':
      if c == '\\' and i + 1 < line.len:
        i += 2
        continue
      if c == quote:
        quote = '\0'
      inc i
      continue
    if c == '"' or c == '\'':
      quote = c
    elif c == '/' and i + 1 < line.len and (line[i + 1] == '/' or line[i + 1] == '*'):
      break
    elif c == ':':
      last = i
    inc i
  if last < 0:
    return line
  result = line
  result[last] = '{'

proc blankLastColon(line: string): string =
  ## A `while` that closes a `do` keeps the colon off the block opener.
  var quote = '\0'
  var last = -1
  var i = 0
  while i < line.len:
    let c = line[i]
    if quote != '\0':
      if c == '\\' and i + 1 < line.len:
        i += 2
        continue
      if c == quote:
        quote = '\0'
      inc i
      continue
    if c == '"' or c == '\'':
      quote = c
    elif c == '/' and i + 1 < line.len and (line[i + 1] == '/' or line[i + 1] == '*'):
      break
    elif c == ':':
      last = i
    inc i
  if last < 0:
    return line
  result = line
  result[last] = ' '

type Dead = object
  if0: bool
  here: bool

proc deadDirective(line: string): tuple[word: string, zero: bool] =
  ## `#if 0` and `#elif 0` mark a branch offside leaves unchanged.
  result = (word: "", zero: false)
  var i = 0
  while i < line.len and line[i] in {' ', '\t'}:
    inc i
  if i >= line.len or line[i] != '#':
    return
  inc i
  while i < line.len and line[i] in {' ', '\t'}:
    inc i
  var start = i
  while i < line.len and line[i] in {'a' .. 'z', 'A' .. 'Z', '_'}:
    inc i
  result.word = line[start ..< i]
  while i < line.len and line[i] in {' ', '\t'}:
    inc i
  result.zero = i < line.len and line[i] == '0' and
    (i + 1 >= line.len or line[i + 1] notin {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_'})

proc noteDead(line: string, deadStack: var seq[Dead]) =
  ## Same arms offside leaves verbatim: a `#if 0` body, and a `#elif 0`
  ## that continues one. `#else` and `#elifdef` of that arm are live.
  let dead = deadDirective(line)
  let word = dead.word
  if word in ["if", "ifdef", "ifndef"]:
    let if0 = word == "if" and dead.zero
    var parent = false
    for frame in deadStack:
      if frame.here:
        parent = true
        break
    deadStack.add(Dead(if0: if0, here: parent or if0))
  elif word in ["else", "elif", "elifdef", "elifndef"] and deadStack.len > 0:
    var outer = false
    for i in 0 ..< deadStack.len - 1:
      if deadStack[i].here:
        outer = true
        break
    if deadStack[^1].if0 and not outer:
      deadStack[^1].here = word == "elif" and dead.zero
  elif word == "endif" and deadStack.len > 0:
    deadStack.setLen(deadStack.len - 1)

proc continuesDirective(line: string): bool =
  ## A `#` line ending in `\` owns the next physical line.
  line.len > 0 and line[^1] == '\\'

proc looksSpaced*(src: string): bool =
  ## A block colon with a deeper line under it. Host C keeps its braces.
  ## A colon inside `#if 0` does not count: that arm is left unchanged.
  var lines = src.splitLines()
  var saw = false
  var openAt = -1
  var openIndent = 0
  var inComment = false
  var deadStack: seq[Dead] = @[]
  var directiveCont = false
  var prevToks: seq[string] = @[]
  for i, line in lines:
    if directiveCont:
      directiveCont = continuesDirective(line)
      continue
    let row = spacedTokens(line, inComment)
    if row.pp:
      noteDead(line, deadStack)
      directiveCont = continuesDirective(line)
      continue
    if row.toks.len == 0 or (deadStack.len > 0 and deadStack[^1].here):
      continue
    let loneColon = row.toks.len == 1 and row.toks[0] == ":"
    let label = prevToks.len == 1 or
      (prevToks.len > 0 and prevToks[0] in ["case", "default"])
    if opensSpaced(row.toks) or (loneColon and not label):
      saw = true
      openAt = i
      openIndent = row.indent
    elif saw and i > openAt and row.indent > openIndent:
      return true
    prevToks = row.toks
  false

proc declaratorTail(toks: seq[string]): bool =
  ## `*items` or `Name` continues the aggregate that just closed.
  ## `int main` is the next declaration.
  if toks.len == 0:
    return false
  const declStart = ["if", "else", "for", "while", "do", "switch", "return",
    "goto", "break", "continue", "case", "default", "sizeof", "typedef",
    "struct", "union", "enum", "int", "void", "char", "long", "short", "float",
    "double", "signed", "unsigned", "const", "static", "extern", "volatile",
    "inline", "auto", "register", "restrict", "_Bool"]
  if toks[0] in declStart:
    return false
  for tok in toks:
    if tok.len == 0:
      return false
    let word = isIdentStart(tok[0]) or tok[0] in {'0' .. '9'}
    if not word and tok notin ["*", ",", "[", "]", "+", "-", "const", "volatile", "restrict"]:
      return false
  true

const typePrefix = ["auto", "char", "const", "double", "enum", "extern", "float",
  "inline", "int", "long", "register", "restrict", "short", "signed", "static",
  "struct", "typedef", "union", "unsigned", "void", "volatile", "_Bool",
  "_Complex", "_Imaginary", "bool", "constexpr", "thread_local",
  "_Thread_local", "__thread", "typeof", "typeof_unqual", "__typeof__",
  "__typeof_unqual__", "__auto_type", "_Atomic", "_BitInt", "__int128",
  "__complex__", "__signed__", "__unsigned__", "alignas", "_Alignas",
  "_Noreturn", "noreturn", "__inline__", "__restrict__"]

proc typePrefixLine(toks: seq[string]): bool =
  ## `static inline int` or `struct Node *`, with no declarator name yet.
  if toks.len == 0:
    return false
  var saw = false
  var tag = false
  for tok in toks:
    if tok == "*":
      tag = false
      saw = true
    elif tok in typePrefix:
      tag = tok in ["struct", "union", "enum"]
      saw = true
    elif tag and tok.len > 0 and isIdentStart(tok[0]):
      tag = false
    else:
      return false
  saw

proc finishedAggregate(toks: seq[string]): bool =
  toks.len >= 2 and toks[^2] in ["struct", "union", "enum"] and
    toks[^1].len > 0 and isIdentStart(toks[^1][0])

proc isAttributeLine(toks: seq[string]): bool =
  ## A line that is only `[[...]]` or `__attribute__((...))`.
  if toks.len == 0:
    return false
  var i = 0
  var saw = false
  while i < toks.len:
    if toks[i] == "[":
      var depth = 0
      var j = i
      while j < toks.len:
        if toks[j] == "[":
          inc depth
        elif toks[j] == "]":
          dec depth
          if depth == 0:
            i = j + 1
            saw = true
            break
        inc j
      if depth != 0:
        return false
    elif toks[i] in ["__attribute__", "__attribute", "__declspec", "alignas", "_Alignas"]:
      if i + 1 >= toks.len or toks[i + 1] != "(":
        return false
      var depth = 0
      var j = i + 1
      while j < toks.len:
        if toks[j] == "(":
          inc depth
        elif toks[j] == ")":
          dec depth
          if depth == 0:
            i = j + 1
            saw = true
            break
        inc j
      if depth != 0:
        return false
    else:
      return false
  saw

proc restoreSpaced*(src: string): string =
  ## Put back `{`, `}`, `;`, and an enum comma. Line breaks stay, so a
  ## citation keeps the spaced line.
  const
    frStmt = 0
    frAgg = 1
    frEnum = 2
  type Frame = object
    indent: int
    kind: int
    doLoop: bool
  var frames: seq[Frame] = @[]
  var deadStack: seq[Dead] = @[]
  var initDepth = 0
  var carryParen = 0
  var stmtIndent = 0
  var lines = src.splitLines()
  var rows: seq[tuple[indent: int, toks: seq[string], pp: bool]] = @[]
  var inComment = false
  var scanCont = false
  for line in lines:
    if scanCont:
      rows.add((indent: 0, toks: @[], pp: true))
      scanCont = continuesDirective(line)
      continue
    let row = spacedTokens(line, inComment)
    rows.add(row)
    scanCont = row.pp and continuesDirective(line)
  var built: seq[string] = @[]
  var directiveCont = false
  for idx, line in lines:
    let row = rows[idx]
    var text = line
    if directiveCont:
      directiveCont = continuesDirective(line)
      built.add(line)
      continue
    if row.pp:
      var closed = ""
      while frames.len > 0 and row.indent <= frames[^1].indent:
        let top = frames[^1]
        frames.setLen(frames.len - 1)
        if top.kind == frStmt:
          closed.add(" }")
        else:
          closed.add(" };")
      if closed.len > 0 and built.len > 0:
        built[^1].add(closed)
      noteDead(line, deadStack)
      directiveCont = continuesDirective(line)
      built.add(line)
      continue
    if deadStack.len > 0 and deadStack[^1].here:
      built.add(line)
      continue
    if row.toks.len > 0:
      let starts = carryParen > 0 or row.toks[0] in ["|", "&", "^", ".", "?", "/", "%", "=", "<", ">"]
      if not starts:
        stmtIndent = row.indent
      var paren = carryParen
      for tok in row.toks:
        if tok == "(" or tok == "[":
          inc paren
        elif (tok == ")" or tok == "]") and paren > 0:
          dec paren
      carryParen = paren
      var closed = ""
      if not starts:
        var closedDo = false
        while frames.len > 0 and row.indent <= frames[^1].indent:
          let top = frames[^1]
          frames.setLen(frames.len - 1)
          if top.doLoop and row.toks.len > 0 and row.toks[0] == "while":
            closedDo = true
          if top.kind == frStmt or declaratorTail(row.toks) or isAttributeLine(row.toks):
            closed.add("} ")
          else:
            closed.add("}; ")
        if closedDo:
          text = blankLastColon(text)
      if closed.len > 0:
        var pad = 0
        while pad < text.len and text[pad] in {' ', '\t'}:
          inc pad
        text = text[0 ..< pad] & closed & text[pad .. ^1]
      if not starts and row.toks.len == 1 and row.toks[0] == ":":
        var prev = idx - 1
        while prev >= 0 and (rows[prev].pp or rows[prev].toks.len == 0):
          dec prev
        let label = prev >= 0 and (rows[prev].toks.len == 1 or
          (rows[prev].toks.len > 0 and rows[prev].toks[0] in ["case", "default"]))
        if not label:
          text = replaceLastColon(text)
          frames.add(Frame(indent: stmtIndent, kind: frStmt, doLoop: false))
          built.add(text)
          continue
      var freshComment = false
      let fresh = spacedTokens(text, freshComment)
      if opensSpaced(fresh.toks):
        text = replaceLastColon(text)
        var kind = frStmt
        if fresh.toks.len < 2 or fresh.toks[^2] != ")":
          for tok in fresh.toks:
            if tok == "enum":
              kind = frEnum
            elif tok in ["struct", "union"] and kind != frEnum:
              kind = frAgg
        let doLoop = fresh.toks.len > 0 and fresh.toks[0] == "do"
        frames.add(Frame(indent: stmtIndent, kind: kind, doLoop: doLoop))
      elif fresh.toks.len > 0:
        let last = fresh.toks[^1]
        var depth = 0
        for tok in fresh.toks:
          if tok == "(" or tok == "[":
            inc depth
          elif (tok == ")" or tok == "]") and depth > 0:
            dec depth
        let doubled = fresh.toks.len >= 2 and last == fresh.toks[^2] and last in ["+", "-"]
        let hang = not doubled and last in ["+", "-", "*", "/", "%", "=", "&", "|", "^", "!", "~",
            "?", "<", ">", ",", ".", "\\"]
        var join = false
        if last == "\"":
          var nxt = idx + 1
          while nxt < rows.len and (rows[nxt].pp or rows[nxt].toks.len == 0):
            inc nxt
          if nxt < rows.len and rows[nxt].toks.len > 0 and rows[nxt].toks[0] == "\"":
            join = true
        let depthBefore = initDepth
        var prevTok = ""
        for tok in row.toks:
          if tok == "{":
            if initDepth > 0 or prevTok in ["=", ",", "{"]:
              inc initDepth
          elif tok == "}" and initDepth > 0:
            dec initDepth
          prevTok = tok
        let closedInit = depthBefore > 0 and initDepth == 0
        let onlyClose = row.toks.len == 1 and row.toks[0] == "}"
        if not join:
          var nxt = idx + 1
          var sawDirective = false
          while nxt < rows.len and (rows[nxt].pp or rows[nxt].toks.len == 0):
            if rows[nxt].pp:
              sawDirective = true
            inc nxt
          if sawDirective and nxt < rows.len and row.toks.len > 0 and
              row.toks[0] in ["if", "for", "while", "switch"] and row.toks[^1] == ")":
            # The body is the next code line. The directive is not the end of the if.
            join = true
          if nxt < rows.len and rows[nxt].toks.len > 0:
            let head = rows[nxt].toks[0]
            const notAttrHead = ["case", "default", "if", "for", "while", "switch",
              "return", "goto", "break", "continue", "do", "else"]
            if head == "," or (head == ";" and rows[nxt].toks.len == 1):
              join = true
            elif head in ["|", "&", "^", ".", "?", "/", "%", "=", "<", ">"]:
              # A `.name` designator inside `{ }` is the next element, so it
              # keeps the comma. `obj` then `.field` outside one stays joined.
              if not (head == "." and initDepth > 0):
                join = true
            elif head == ":":
              # `?:` split after the `?`, or a label whose colon is its own line.
              # A lone `:` after a declaration is a K&R body and keeps the semicolon.
              if rows[nxt].toks.len > 1 or row.toks.len == 1 or
                  (row.toks.len > 0 and row.toks[0] in ["case", "default"]):
                join = true
            elif head in typePrefix and rows[nxt].indent > row.indent and
                row.toks.len > 0 and row.toks[^1] == ")" and "(" in row.toks:
              join = true
            elif typePrefixLine(row.toks):
              let plain = head.len > 0 and isIdentStart(head[0]) and
                head notin typePrefix and head notin ["if", "else", "for", "while",
                "do", "switch", "return", "goto", "break", "continue", "case", "default"]
              if head == "*" or head == "(" or plain:
                join = true
              elif head in typePrefix and not finishedAggregate(row.toks):
                join = true
            elif isAttributeLine(rows[nxt].toks):
              var after = nxt + 1
              while after < rows.len and (rows[after].pp or rows[after].toks.len == 0):
                inc after
              let ahead = if after < rows.len and rows[after].toks.len > 0: rows[after].toks[0] else: ""
              if rows[nxt].toks[^1] == ":" or ahead notin notAttrHead:
                join = true
        if not join and closed.len == 0 and isAttributeLine(row.toks):
          var nxt = idx + 1
          while nxt < rows.len and (rows[nxt].pp or rows[nxt].toks.len == 0):
            inc nxt
          const notAttrHead = ["case", "default", "if", "for", "while", "switch",
            "return", "goto", "break", "continue", "do", "else"]
          if nxt < rows.len and rows[nxt].toks.len > 0 and rows[nxt].toks[0] notin notAttrHead:
            join = true
        if depth == 0 and not hang and not join and last notin [";", ",", "{", ":"] and
            not (onlyClose and not closedInit):
          if initDepth > 0 or (closedInit and last != "}"):
            text.add(",")
          elif frames.len > 0 and frames[^1].kind == frEnum:
            text.add(",")
          else:
            text.add(";")
    built.add(text)
  while frames.len > 0:
    let top = frames[^1]
    frames.setLen(frames.len - 1)
    let tail = if top.kind == frStmt: " }" else: " };"
    if built.len == 0:
      built.add(tail)
    else:
      built[^1].add(tail)
  result = built.join("\n")
  if src.len > 0 and src[^1] == '\n':
    result.add('\n')

proc lex*(src: string): seq[Tok] =
  var text = src
  if looksSpaced(text):
    text = restoreSpaced(text)
  result = @[]
  var i = 0
  var line = 1
  var bol = true
  let n = text.len
  while i < n:
    let c = text[i]
    if c in {' ', '\t', '\r', '\v', '\f'}:
      inc i
      continue
    if c == '\n':
      inc line
      bol = true
      inc i
      continue
    if c == '/' and i + 1 < n and text[i + 1] == '/':
      while i < n and text[i] != '\n':
        inc i
      continue
    if c == '/' and i + 1 < n and text[i + 1] == '*':
      i += 2
      while i + 1 < n and not (text[i] == '*' and text[i + 1] == '/'):
        if text[i] == '\n':
          inc line
          bol = true
        inc i
      if i + 1 < n:
        i += 2
      else:
        i = n
      continue
    if bol and c == '#':
      let start = line
      var buf = "#"
      inc i
      while i < n and text[i] != '\n':
        if text[i] == '\\' and i + 1 < n and text[i + 1] == '\n':
          inc line
          i += 2
          buf.add ' '
          continue
        buf.add text[i]
        inc i
      result.add Tok(kind: tkPp, text: buf.strip(), line: start)
      bol = false
      continue
    bol = false
    if c == '"' or c == '\'':
      let quote = c
      let startLine = line
      inc i
      var span = ""
      while i < n and text[i] != quote:
        if text[i] == '\n':
          inc line
        if text[i] == '\\' and i + 1 < n:
          if text[i + 1] == '\n':
            inc line
            i += 2
            continue
          span.add(text[i])
          span.add(text[i + 1])
          i += 2
          continue
        span.add(text[i])
        inc i
      if i < n:
        inc i
      if quote == '"':
        result.add Tok(kind: tkStr, text: "\"", line: startLine, span: span)
      continue
    if c in {'0' .. '9'} or (c == '.' and i + 1 < n and text[i + 1] in {'0' .. '9'}):
      let startLine = line
      var j = i
      if j + 1 < n and text[j] == '0' and text[j + 1] in {'x', 'X'}:
        j += 2
        while j < n and text[j] in {'0' .. '9', 'a' .. 'f', 'A' .. 'F'}:
          inc j
      else:
        while j < n and (text[j] in {'0' .. '9'} or text[j] == '.'):
          inc j
        if j < n and text[j] in {'e', 'E'}:
          inc j
          if j < n and text[j] in {'+', '-'}:
            inc j
          while j < n and text[j] in {'0' .. '9'}:
            inc j
      while j < n and text[j] in {'u', 'U', 'l', 'L', 'f', 'F'}:
        inc j
      result.add Tok(kind: tkNum, text: text[i ..< j], line: startLine)
      i = j
      continue
    if isIdentStart(c):
      var j = i + 1
      while j < n and isIdentCont(text[j]):
        inc j
      result.add Tok(kind: tkIdent, text: text[i ..< j], line: line)
      i = j
      continue
    result.add Tok(kind: tkPunct, text: $c, line: line)
    inc i
