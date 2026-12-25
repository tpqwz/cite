## MISRA C:2012 rows written after the CERT queue. Included by check.nim
## after certrows, so the token and declaration helpers of both are in scope.
## Each row reads the slice a token parse can prove. The rest stays on
## `cite --matrix`.

type
  MacroDef* = object
    path*: string
    line*: int
    name*: string
    later*: seq[string]   ## headers included after the definition; `<` marks a system one

const
  stdHeaders = ["assert.h", "complex.h", "ctype.h", "errno.h", "fenv.h", "float.h",
    "inttypes.h", "iso646.h", "limits.h", "locale.h", "math.h", "setjmp.h", "signal.h",
    "stdalign.h", "stdarg.h", "stdatomic.h", "stdbit.h", "stdbool.h", "stdckdint.h",
    "stddef.h", "stdint.h", "stdio.h", "stdlib.h", "stdnoreturn.h", "string.h",
    "tgmath.h", "threads.h", "time.h", "uchar.h", "wchar.h", "wctype.h"]
  c11Words = ["_Generic", "_Noreturn", "_Atomic", "_Thread_local", "_Alignas", "_Alignof"]
  c11Headers = ["stdnoreturn.h", "stdatomic.h", "threads.h", "stdalign.h"]
  annexK = ["memcpy_s", "memmove_s", "memset_s", "strcpy_s", "strncpy_s", "strcat_s",
    "strncat_s", "strtok_s", "strerror_s", "strerrorlen_s", "strnlen_s", "sprintf_s",
    "snprintf_s", "vsprintf_s", "vsnprintf_s", "printf_s", "fprintf_s", "scanf_s",
    "fscanf_s", "sscanf_s", "vprintf_s", "vfprintf_s", "vscanf_s", "vfscanf_s",
    "vsscanf_s", "gets_s", "fopen_s", "freopen_s", "tmpfile_s", "tmpnam_s", "getenv_s",
    "qsort_s", "bsearch_s", "asctime_s", "ctime_s", "gmtime_s", "localtime_s",
    "wcscpy_s", "wcsncpy_s", "wcscat_s", "wcsncat_s", "wmemcpy_s", "wmemmove_s",
    "wcstok_s", "wcsnlen_s", "wcrtomb_s", "mbsrtowcs_s", "wcsrtombs_s", "mbstowcs_s",
    "wcstombs_s", "wctomb_s", "swprintf_s", "snwprintf_s", "swscanf_s", "wprintf_s",
    "wscanf_s", "fwprintf_s", "fwscanf_s", "set_constraint_handler_s",
    "abort_handler_s", "ignore_handler_s"]
  ctrlParenWords = ["if", "while", "switch", "for"]
  numericBases = ["short", "int", "long", "long long", "float", "double", "long double"]
  gnuWords = ["__int128", "__int128_t", "__uint128_t", "__attribute__", "__attribute",
    "__restrict", "__restrict__", "__inline", "__inline__", "__extension__", "__asm__",
    "__asm", "__volatile__", "__const", "__signed__", "__typeof__", "__typeof",
    "__builtin_va_list", "__label__", "__thread", "__auto_type", "__complex__",
    "__real__", "__imag__", "_Float128", "_Float64", "_Float32", "_Float16",
    "_Decimal32", "_Decimal64", "_Decimal128", "__declspec", "__cdecl", "__stdcall"]

proc ppIdentsOf(text: string): seq[string]

var stdFnHeader = initTable[string, string]()

proc addStd(header, names: string, variants = false) =
  for name in names.splitWhitespace():
    stdFnHeader[name] = header
    if variants:
      stdFnHeader[name & "f"] = header
      stdFnHeader[name & "l"] = header

addStd("stdio.h", "remove rename tmpfile tmpnam fclose fflush fopen freopen setbuf " &
  "setvbuf fprintf fscanf printf scanf snprintf sprintf sscanf vfprintf vfscanf vprintf " &
  "vscanf vsnprintf vsprintf vsscanf fgetc fgets fputc fputs getc getchar gets putc " &
  "putchar puts ungetc fread fwrite fgetpos fseek fsetpos ftell rewind clearerr feof " &
  "ferror perror")
addStd("stdlib.h", "atof atoi atol atoll strtod strtof strtold strtol strtoll strtoul " &
  "strtoull rand srand aligned_alloc calloc free malloc realloc abort atexit " &
  "at_quick_exit exit _Exit getenv quick_exit system bsearch qsort abs labs llabs div " &
  "ldiv lldiv mblen mbtowc wctomb mbstowcs wcstombs")
addStd("string.h", "memcpy memmove strcpy strncpy strcat strncat memcmp strcmp strcoll " &
  "strncmp strxfrm memchr strchr strcspn strpbrk strrchr strspn strstr strtok memset " &
  "strerror strlen")
addStd("ctype.h", "isalnum isalpha isblank iscntrl isdigit isgraph islower isprint " &
  "ispunct isspace isupper isxdigit tolower toupper")
addStd("math.h", "acos asin atan atan2 cos sin tan acosh asinh atanh cosh sinh tanh exp " &
  "exp2 expm1 frexp ilogb ldexp log log10 log1p log2 logb modf scalbn scalbln cbrt fabs " &
  "hypot pow sqrt erf erfc lgamma tgamma ceil floor nearbyint rint lrint llrint round " &
  "lround llround trunc fmod remainder remquo copysign nan nextafter nexttoward fdim " &
  "fmax fmin fma", variants = true)
addStd("time.h", "clock difftime mktime time timespec_get asctime ctime gmtime " &
  "localtime strftime")
addStd("signal.h", "signal raise")
addStd("locale.h", "setlocale localeconv")
addStd("setjmp.h", "longjmp")
addStd("wchar.h", "fwprintf fwscanf swprintf swscanf vfwprintf vfwscanf vswprintf " &
  "vswscanf vwprintf vwscanf wprintf wscanf fgetwc fgetws fputwc fputws fwide getwc " &
  "getwchar putwc putwchar ungetwc wcstod wcstof wcstold wcstol wcstoll wcstoul " &
  "wcstoull wcscpy wcsncpy wmemcpy wmemmove wcscat wcsncat wcscmp wcscoll wcsncmp " &
  "wcsxfrm wmemcmp wcschr wcscspn wcspbrk wcsrchr wcsspn wcsstr wcstok wmemchr wcslen " &
  "wmemset wcsftime btowc wctob mbsinit mbrlen mbrtowc wcrtomb mbsrtowcs wcsrtombs")
addStd("wctype.h", "iswalnum iswalpha iswblank iswcntrl iswdigit iswgraph iswlower " &
  "iswprint iswpunct iswspace iswupper iswxdigit iswctype wctype towlower towupper " &
  "towctrans wctrans")
addStd("fenv.h", "feclearexcept fegetexceptflag feraiseexcept fesetexceptflag " &
  "fetestexcept fegetround fesetround fegetenv feholdexcept fesetenv feupdateenv")
addStd("inttypes.h", "imaxabs imaxdiv strtoimax strtoumax wcstoimax wcstoumax")
addStd("uchar.h", "mbrtoc16 c16rtomb mbrtoc32 c32rtomb")
addStd("threads.h", "call_once cnd_broadcast cnd_destroy cnd_init cnd_signal " &
  "cnd_timedwait cnd_wait mtx_destroy mtx_init mtx_lock mtx_timedlock mtx_trylock " &
  "mtx_unlock thrd_create thrd_current thrd_detach thrd_equal thrd_exit thrd_join " &
  "thrd_sleep thrd_yield tss_create tss_delete tss_get tss_set")
addStd("stdatomic.h", "atomic_thread_fence atomic_signal_fence")
addStd("complex.h", "cabs carg cimag creal conj cproj cexp clog cpow csqrt csin ccos " &
  "ctan casin cacos catan csinh ccosh ctanh casinh cacosh catanh", variants = true)

proc assignAt(tokens: seq[Tok], k: int): bool =
  ## The `=` at k ends a plain or compound assignment operator.
  if tx(tokens, k) != "=" or tx(tokens, k + 1) == "=":
    return false
  let p = tx(tokens, k - 1)
  if p in ["=", "!"]:
    return false
  if p in ["<", ">"]:
    return tx(tokens, k - 2) == p
  true

proc operandStart(tokens: seq[Tok], k: int): bool =
  k >= 0 and k < tokens.len and
    (plainIdent(tokens, k) or tokens[k].kind in {tkNum, tkStr} or tokens[k].text == "(")

proc incAt(tokens: seq[Tok], k: int): bool =
  ## `++` or `--` starts at k. `a - -b` between two operands is two signs.
  let t = tx(tokens, k)
  if t notin ["+", "-"] or tx(tokens, k + 1) != t:
    return false
  if operandEnd(tokens, prevSig(tokens, k - 1)):
    return not operandStart(tokens, k + 2)
  true

proc incSites(tokens: seq[Tok], lo, hi: int): seq[int] =
  var k = lo
  while k < hi:
    if tokens[k].kind != tkPp and incAt(tokens, k):
      result.add k
      k += 2
      continue
    inc k

proc openOf(tokens: seq[Tok], closeAt: int): int =
  let closer = tokens[closeAt].text
  let opener = if closer == ")": "(" elif closer == "]": "[" else: "{"
  var depth = 0
  var k = closeAt
  while k >= 0:
    if tokens[k].text == closer:
      inc depth
    elif tokens[k].text == opener:
      dec depth
      if depth == 0:
        return k
    dec k
  -1

proc ctrlOpen(tokens: seq[Tok], openAt: int): bool =
  openAt >= 0 and tx(tokens, openAt) == "(" and
    tx(tokens, prevSig(tokens, openAt - 1)) in ctrlParenWords

proc labelColon(tokens: seq[Tok], at: int): bool =
  ## The `:` at `at` ends a `case`, `default`, or goto label.
  var k = prevSig(tokens, at - 1)
  var n = 0
  while k >= 0 and tokens[k].text notin [";", "{", "}"]:
    if tokens[k].text in ["case", "default"]:
      return true
    if tokens[k].text == "?":
      return false
    inc n
    k = prevSig(tokens, k - 1)
  n == 1 and plainIdent(tokens, prevSig(tokens, at - 1))

proc unevaluated(tokens: seq[Tok], lo, hi: int): HashSet[int] =
  ## Token indexes inside `sizeof (...)`, `_Alignof (...)`, `typeof (...)`,
  ## and `_Generic (...)`.
  for k in lo ..< hi:
    if tokens[k].text in ["sizeof", "_Alignof", "alignof", "typeof", "__typeof__",
        "__typeof", "_Generic"] and tx(tokens, k + 1) == "(":
      let close = matchDelim(tokens, k + 1, "(", ")")
      if close > k:
        for m in k + 1 .. close:
          result.incl m

proc exprBounds(tokens: seq[Tok], k, lo, hi: int): (int, int) =
  ## The statement-level expression around k: from the start of the
  ## statement, a control parenthesis, or a label, to the `;` or the
  ## control parenthesis that closes it.
  var m = k - 1
  var depth = 0
  while m >= lo:
    let t = tokens[m].text
    if tokens[m].kind == tkPp:
      dec m
      continue
    if t in [")", "]"]:
      if depth == 0 and t == ")" and ctrlOpen(tokens, openOf(tokens, m)):
        break
      inc depth
    elif t in ["(", "["]:
      if depth > 0:
        dec depth
      elif ctrlOpen(tokens, m):
        break
    elif depth == 0 and t in [";", "{", "}", "else", "do", "return"]:
      break
    elif depth == 0 and t == ":" and labelColon(tokens, m):
      break
    dec m
  let s = m + 1
  m = k
  depth = 0
  while m < hi:
    let t = tokens[m].text
    if tokens[m].kind != tkPp:
      if t in ["(", "["]:
        inc depth
      elif t in [")", "]"]:
        if depth > 0:
          dec depth
        elif t == ")" and ctrlOpen(tokens, openOf(tokens, m)):
          break
      elif depth == 0 and t in [";", "{", "}"]:
        break
    inc m
  (s, m)

proc commaPart(tokens: seq[Tok], k, s, e: int): (int, int) =
  ## The operand of a top-level comma operator in [s, e) that holds k.
  var a = s
  var depth = 0
  for m in s ..< e:
    let t = tokens[m].text
    if t in ["(", "[", "{"]:
      inc depth
    elif t in [")", "]", "}"]:
      dec depth
    elif depth == 0 and t == ",":
      if m > k:
        return (a, m)
      a = m + 1
  (a, e)

proc citeIncMix(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## MISRA C:2012 13.3. A full expression with `++` or `--` and another side
  ## effect: an assignment, a call, or a second increment. A declaration
  ## initializer is its own full expression. `return x++` is quiet, and so is
  ## anything inside `sizeof`.
  let incs = incSites(tokens, lo, hi)
  if incs.len == 0:
    return
  let skip = unevaluated(tokens, lo, hi)
  var incSet = initHashSet[int]()
  for k in incs:
    incSet.incl k
  let decls = declsIn(tokens, lo, hi)
  var done = initHashSet[int]()
  for k in incs:
    if k in skip:
      continue
    var a = -1
    var b = -1
    var inDecl = false
    for d in decls:
      if d.initLo >= 0 and k >= d.initLo and k < d.initHi:
        inDecl = true
        if tx(tokens, d.initLo) != "{":
          a = d.initLo
          b = d.initHi
    if inDecl and a < 0:
      continue
    if a < 0:
      let (s, e) = exprBounds(tokens, k, lo, hi)
      (a, b) = commaPart(tokens, k, s, e)
    if a in done:
      continue
    var other = false
    for m in a ..< b:
      if m in skip or m == k or m == k + 1:
        continue
      if (tokens[m].text == "=" and assignAt(tokens, m)) or
          (plainIdent(tokens, m) and tx(tokens, m + 1) == "("):
        other = true
        break
    discard incSet
    if other:
      done.incl a
      findings.add(path, tokens[k].line, "13.3",
        "increment or decrement with another side effect", false)

proc nameModified(tokens: seq[Tok], m: int): bool =
  ## The name at m is assigned, compound-assigned, or incremented. `*p = x`
  ## writes through p and does not modify it.
  if not plainIdent(tokens, m) or memberBefore(tokens, m):
    return false
  if incAt(tokens, m + 1):
    return true
  if m >= 2 and incAt(tokens, m - 2) and not operandEnd(tokens, prevSig(tokens, m - 3)):
    return true
  let deref = tx(tokens, m - 1) == "*" and not operandEnd(tokens, prevSig(tokens, m - 2))
  if deref:
    return false
  if assignAt(tokens, m + 1):
    return true
  if tx(tokens, m + 1) in ["+", "-", "*", "/", "%", "&", "|", "^"] and assignAt(tokens, m + 2):
    return true
  tx(tokens, m + 1) in ["<", ">"] and tx(tokens, m + 2) == tx(tokens, m + 1) and
    assignAt(tokens, m + 3)

proc hasEffect(tokens: seq[Tok], lo, hi: int): bool =
  for m in lo ..< hi:
    if incAt(tokens, m) or (tokens[m].text == "=" and assignAt(tokens, m)):
      return true

proc hasCall(tokens: seq[Tok], lo, hi: int): bool =
  for m in lo ..< hi:
    if plainIdent(tokens, m) and tx(tokens, m + 1) == "(":
      return true

proc namesIn(tokens: seq[Tok], lo, hi: int, name: string): bool =
  for m in lo ..< hi:
    if plainIdent(tokens, m) and tokens[m].text == name and not memberBefore(tokens, m):
      return true

proc topCommas(tokens: seq[Tok], lo, hi: int): seq[(int, int)] =
  var a = lo
  var depth = 0
  for m in lo ..< hi:
    let t = tokens[m].text
    if t in ["(", "[", "{"]:
      inc depth
    elif t in [")", "]", "}"]:
      dec depth
    elif depth == 0 and t == ",":
      result.add (a, m)
      a = m + 1
  result.add (a, hi)

proc counterOf(tokens: seq[Tok], lo, hi: int): string =
  ## The object the third clause of a `for` steps: `i++`, `++i`, `i--`,
  ## `--i`, `i += e`, `i -= e`, or `i = e`.
  let (a, b) = stripParens(tokens, lo, hi)
  if b - a == 3 and plainIdent(tokens, a) and incAt(tokens, a + 1):
    return tokens[a].text
  if b - a == 3 and incAt(tokens, a) and plainIdent(tokens, a + 2):
    return tokens[a + 2].text
  if b - a >= 3 and plainIdent(tokens, a) and tx(tokens, a - 1) notin [".", ">"]:
    if assignAt(tokens, a + 1):
      return tokens[a].text
    if tx(tokens, a + 1) in ["+", "-"] and assignAt(tokens, a + 2):
      return tokens[a].text
  ""

proc citeForShape(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## MISRA C:2012 14.2, the slice a parse can see once the third clause names
  ## the counter. A second clause with a side effect, or one that does not
  ## name the counter. A first clause that sets another object. A third
  ## clause that changes two objects. A body that changes the counter. An
  ## empty second clause, and a call in a clause, stay not decided.
  for i in lo ..< hi:
    if tokens[i].text != "for" or tx(tokens, i + 1) != "(":
      continue
    let close = matchDelim(tokens, i + 1, "(", ")")
    if close < 0 or close >= hi:
      continue
    var semis: seq[int] = @[]
    var depth = 0
    for m in i + 2 ..< close:
      let t = tokens[m].text
      if t in ["(", "[", "{"]:
        inc depth
      elif t in [")", "]", "}"]:
        dec depth
      elif depth == 0 and t == ";":
        semis.add m
    if semis.len != 2:
      continue
    let c1 = (i + 2, semis[0])
    let c2 = (semis[0] + 1, semis[1])
    let c3 = (semis[1] + 1, close)
    if c1[0] == c1[1] and c2[0] == c2[1] and c3[0] == c3[1]:
      continue
    if hasCall(tokens, c3[0], c3[1]) or hasCall(tokens, c2[0], c2[1]):
      continue
    let line = tokens[i].line
    let parts = topCommas(tokens, c3[0], c3[1])
    if parts.len > 1:
      var changed = 0
      for p in parts:
        if hasEffect(tokens, p[0], p[1]):
          inc changed
      if changed > 1:
        findings.add(path, line, "14.2", "third clause of for changes more than the counter", true)
        continue
    let counter = counterOf(tokens, c3[0], c3[1])
    if counter.len == 0 or c2[0] == c2[1]:
      continue
    if hasEffect(tokens, c2[0], c2[1]):
      findings.add(path, line, "14.2", "second clause of for has a side effect", true)
      continue
    if not namesIn(tokens, c2[0], c2[1], counter):
      findings.add(path, line, "14.2", "second clause of for does not use '" & counter & "'", true)
      continue
    if c1[0] < c1[1] and not hasCall(tokens, c1[0], c1[1]):
      var other = ""
      let got = parseDecl(tokens, c1[0], c1[1])
      if got.decls.len > 0:
        for d in got.decls:
          if d.name != counter and other.len == 0:
            other = d.name
      else:
        for p in topCommas(tokens, c1[0], c1[1]):
          let (a, b) = stripParens(tokens, p[0], p[1])
          if b - a >= 2 and plainIdent(tokens, a) and tokens[a].text != counter and
              (assignAt(tokens, a + 1) or (tx(tokens, a + 1) in ["+", "-"] and assignAt(tokens, a + 2))):
            other = tokens[a].text
      if other.len > 0:
        findings.add(path, line, "14.2", "first clause of for sets '" & other & "'", true)
        continue
    let bodyAt = sig(tokens, close + 1, hi)
    if bodyAt >= hi:
      continue
    let bodyEnd = skipStmt(tokens, bodyAt, hi)
    var shadow = false
    for d in declsIn(tokens, bodyAt, bodyEnd):
      if d.name == counter:
        shadow = true
    if shadow:
      continue
    for m in bodyAt ..< bodyEnd:
      if tokens[m].text == counter and nameModified(tokens, m):
        findings.add(path, line, "14.2", "loop body changes the counter '" & counter & "'", true)
        break

proc citeSwitchShape(findings: var seq[Finding], path: string, tokens: seq[Tok], lo, hi: int) =
  ## MISRA C:2012 16.1, the shape 16.2 to 16.7 do not cover: the body of a
  ## switch is a compound statement, and its first statement is a label.
  for i in lo ..< hi:
    if tokens[i].text != "switch" or tx(tokens, i + 1) != "(":
      continue
    let close = matchDelim(tokens, i + 1, "(", ")")
    if close < 0 or close >= hi:
      continue
    let body = sig(tokens, close + 1, hi)
    if body >= hi:
      continue
    if tokens[body].text != "{":
      findings.add(path, tokens[i].line, "16.1", "switch body is not a compound statement", true)
      continue
    let first = sig(tokens, body + 1, hi)
    if first < hi and tokens[first].text notin ["case", "default", "}"]:
      findings.add(path, tokens[first].line, "16.1", "code before the first switch label", true)

proc citeAsmMix(findings: var seq[Finding], path: string, tokens: seq[Tok], fn: FnDef) =
  ## MISRA C:2012 Dir 4.3. An assembly statement in a function that also
  ## holds a C statement other than a declaration or a `return`.
  var asmLine = -1
  var other = false
  var m = fn.bodyOpen + 1
  while m < fn.bodyClose:
    let t = tokens[m]
    if t.kind == tkPp or t.text in ["{", "}", ";"]:
      inc m
      continue
    if t.text in ["asm", "__asm__", "__asm"]:
      if asmLine < 0:
        asmLine = t.line
      var j = m + 1
      while tx(tokens, j) in ["volatile", "__volatile__", "__volatile", "goto", "inline"]:
        inc j
      if tx(tokens, j) == "(" or tx(tokens, j) == "{":
        let closer = if tx(tokens, j) == "(": ")" else: "}"
        let close = matchDelim(tokens, j, tx(tokens, j), closer)
        m = if close > j: close + 1 else: j + 1
      else:
        while m < fn.bodyClose and tokens[m].line == t.line:
          inc m
      continue
    if t.text != "return":
      let got = parseDecl(tokens, m, fn.bodyClose)
      if got.decls.len > 0 and tx(tokens, got.stop) == ";":
        m = got.stop + 1
        continue
      if got.decls.len == 0:
        other = true
    var depth = 0
    var j = m
    while j < fn.bodyClose:
      let w = tokens[j].text
      if w in ["(", "["]:
        inc depth
      elif w in [")", "]"]:
        dec depth
      elif depth == 0 and w in [";", "{", "}"]:
        break
      inc j
    m = j + 1
  if asmLine >= 0 and other:
    findings.add(path, asmLine, "Dir 4.3", "assembly mixed with C statements", true)

proc stdIncludes(tokens: seq[Tok]): tuple[std: HashSet[string], onlyStd: bool] =
  result.onlyStd = true
  for tok in tokens:
    if tok.kind != tkPp or directiveWord(tok.text) notin ["include", "include_next", "import"]:
      continue
    let rest = afterDirective(tok.text)
    let header = headerOf(tok.text)
    if not rest.startsWith("<") or header notin stdHeaders:
      result.onlyStd = false
      continue
    result.std.incl header
    if header == "tgmath.h":
      result.std.incl "math.h"
      result.std.incl "complex.h"

proc blockDeclared(tokens: seq[Tok], lo, hi: int, name: string, before: int): bool =
  var i = lo
  while i < hi:
    let prev = prevSig(tokens, i - 1)
    let start = i == lo or tx(tokens, prev) in [";", "{", "}"] or
      (tx(tokens, prev) == "(" and tx(tokens, prevSig(tokens, prev - 1)) == "for")
    if start and tokens[i].kind != tkPp and tokens[i].text notin ctrlWords:
      let got = parseDecl(tokens, i, hi)
      if got.decls.len > 0:
        for d in got.decls:
          if d.name == name and d.at <= before:
            return true
        i = max(got.stop, i + 1)
        continue
    inc i

proc citeImplicitCall(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 17.3, in a file that includes only standard headers. A call
  ## to a function this file declares later, before any declaration, or to a
  ## standard function whose header is not included. A name that appears at
  ## file scope or in a directive before the call stays not decided, because
  ## a macro may declare it.
  let inc = stdIncludes(tokens)
  if not inc.onlyStd:
    return
  var macros = initHashSet[string]()
  for tok in tokens:
    if tok.kind == tkPp:
      let name = defineName(tok.text)
      if name.len > 0:
        macros.incl name
  let scan = fileScan(tokens)
  var inBody = newSeq[bool](tokens.len)
  for fn in scan.fns:
    for m in fn.bodyOpen .. fn.bodyClose:
      inBody[m] = true
  var cited = initHashSet[string]()
  for fn in scan.fns:
    let params = paramDecls(tokens, fn.paramOpen, fn.paramClose)
    for m in fn.bodyOpen + 1 ..< fn.bodyClose:
      if not callAt(tokens, m):
        continue
      let name = tokens[m].text
      if name in cited or name in macros or reservedName(name) or isKeyword(name):
        continue
      var declared = false
      var later = false
      for d in scan.decls:
        if d.name == name:
          if d.at <= m: declared = true else: later = true
      for p in params:
        if p.name == name:
          declared = true
      if declared or blockDeclared(tokens, fn.bodyOpen + 1, fn.bodyClose, name, m):
        continue
      var seen = false
      for k in 0 ..< m:
        if tokens[k].kind == tkPp:
          if name in ppIdentsOf(tokens[k].text):
            seen = true
            break
        elif not inBody[k] and tokens[k].text == name:
          seen = true
          break
      if seen:
        continue
      if name in stdFnHeader:
        let header = stdFnHeader[name]
        if header notin inc.std:
          cited.incl name
          findings.add(path, tokens[m].line, "17.3",
            "call to '" & name & "' with <" & header & "> not included", true)
      elif later:
        cited.incl name
        findings.add(path, tokens[m].line, "17.3",
          "call to '" & name & "' before its declaration", true)

proc citeStaticAgain(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 8.8. A file-scope function or object declared `static`, then
  ## declared again in this file with no storage class or with `extern`. A
  ## block-scope redeclaration stays not decided.
  let scan = fileScan(tokens)
  var statics = initHashSet[string]()
  for d in scan.decls:
    if d.isTypedef or d.name.len == 0 or plainIdent(tokens, d.at + 1):
      continue
    if d.isStatic:
      statics.incl d.name
    elif d.name in statics:
      findings.add(path, tokens[d.at].line, "8.8",
        "'" & d.name & "' was declared static earlier; this declaration is not", true)

proc braceItems(tokens: seq[Tok], openAt, closeAt: int): seq[(int, int)] =
  var a = openAt + 1
  var depth = 0
  for m in openAt + 1 .. closeAt:
    let t = tokens[m].text
    if m == closeAt or (depth == 0 and t == ","):
      if m > a:
        result.add (a, m)
      a = m + 1
    elif t in ["(", "[", "{"]:
      inc depth
    elif t in [")", "]", "}"]:
      dec depth

proc partialAt(tokens: seq[Tok], openAt, closeAt: int, dims: seq[int], level: int, isChar: bool): bool =
  let items = braceItems(tokens, openAt, closeAt)
  if items.len == 0:
    return false
  for it in items:
    if tokens[it[0]].text in [".", "["]:
      return false
  if level == 0 and items.len == 1 and items[0][1] - items[0][0] == 1 and tokens[items[0][0]].text == "0":
    return false
  if isChar and level == dims.len - 1 and items.len == 1 and tokens[items[0][0]].kind == tkStr:
    return false
  if dims[level] > 0 and items.len < dims[level]:
    return true
  if level + 1 < dims.len:
    for it in items:
      if tokens[it[0]].text == "{":
        let inner = matchDelim(tokens, it[0], "{", "}")
        if inner > it[0] and partialAt(tokens, it[0], inner, dims, level + 1, isChar):
          return true
  false

proc citePartialInit(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 9.3. An array with a literal bound whose positional brace
  ## initializer has fewer elements than that bound, at any level. `{ 0 }`,
  ## a list with a designator, and a string for a char array are quiet. A
  ## bound that is not a literal, and a flat list for a nested array, stay
  ## not decided.
  let scan = fileScan(tokens)
  var all = scan.decls
  for fn in scan.fns:
    all.add declsIn(tokens, fn.bodyOpen + 1, fn.bodyClose)
  for d in all:
    if d.isTypedef or d.isFunc or d.dims.len == 0 or d.initLo < 0 or tx(tokens, d.initLo) != "{":
      continue
    let close = matchDelim(tokens, d.initLo, "{", "}")
    if close < 0:
      continue
    if partialAt(tokens, d.initLo, close, d.dims, 0, d.base == "char" and d.stars == 0):
      findings.add(path, tokens[d.at].line, "9.3", "array '" & d.name & "' is partly initialized", true)

proc citeReservedDecl(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 21.2. A declared name that is always reserved (`__x`, `_X`),
  ## a file-scope name or tag that starts with `_`, an enumerator of those
  ## shapes, and a file-scope definition of a standard library function
  ## name. A macro is 21.1. A member stays not decided.
  let scan = fileScan(tokens)
  let inc = stdIncludes(tokens)
  var defs = initHashSet[string]()
  for fn in scan.fns:
    defs.incl fn.name
  proc always(n: string): bool =
    n.len >= 2 and n[0] == '_' and (n[1] == '_' or n[1] in {'A' .. 'Z'})
  proc judge(findings: var seq[Finding], d: CDecl, fileScope: bool) =
    let n = d.name
    if n.len == 0 or n in gnuWords or plainIdent(tokens, d.at + 1):
      return
    if always(n) or (fileScope and n[0] == '_'):
      findings.add(path, tokens[d.at].line, "21.2", "reserved identifier '" & n & "' declared", true)
    elif fileScope and n in stdFnHeader:
      let fnDef = d.isFunc and n in defs and not d.isStatic
      let headerHere = stdFnHeader[n] in inc.std and (n in defs or (not d.isFunc and not d.isExtern))
      if fnDef or headerHere:
        findings.add(path, tokens[d.at].line, "21.2", "library name '" & n & "' defined", true)
  var seen = initHashSet[int]()
  for d in scan.decls:
    if d.at notin seen:
      seen.incl d.at
      judge(findings, d, true)
  for fn in scan.fns:
    for d in paramDecls(tokens, fn.paramOpen, fn.paramClose):
      judge(findings, d, false)
    for d in declsIn(tokens, fn.bodyOpen + 1, fn.bodyClose):
      judge(findings, d, false)
  var depth = 0
  var i = 0
  while i < tokens.len:
    let t = tokens[i].text
    if tokens[i].kind == tkPp:
      inc i
      continue
    if t == "{":
      inc depth
    elif t == "}":
      dec depth
    elif t in ["struct", "union", "enum"] and plainIdent(tokens, i + 1) and
        tx(tokens, i + 2) in ["{", ";"]:
      let n = tokens[i + 1].text
      if n notin gnuWords and (always(n) or (depth == 0 and n[0] == '_')):
        findings.add(path, tokens[i + 1].line, "21.2", "reserved tag '" & n & "' declared", true)
    if t == "enum":
      var open = i + 1
      if plainIdent(tokens, open):
        inc open
      if tx(tokens, open) == "{":
        let close = matchDelim(tokens, open, "{", "}")
        if close > open:
          for item in braceItems(tokens, open, close):
            let n = tokens[item[0]].text
            if plainIdent(tokens, item[0]) and (always(n) or (depth == 0 and n[0] == '_')):
              findings.add(path, tokens[item[0]].line, "21.2",
                "reserved enumerator '" & n & "' declared", true)
    inc i

proc citeEmergent(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 1.4, as Amendment 2 lists it: the C11 keywords for generic
  ## selection, no-return, atomics, thread storage, and alignment, their
  ## headers, a call of an Annex K bounds-checked function, and
  ## `__STDC_WANT_LIB_EXT1__` defined to anything but 0.
  for i, tok in tokens:
    if tok.kind == tkPp:
      let header = baseHeader(headerOf(tok.text))
      if header in c11Headers:
        findings.add(path, tok.line, "1.4", "emergent feature header <" & header & ">", true)
      if defineName(tok.text) == "__STDC_WANT_LIB_EXT1__":
        var body = afterDirective(tok.text)
        body = body["__STDC_WANT_LIB_EXT1__".len .. ^1].strip()
        if body != "0" and body != "0L" and body != "0U":
          findings.add(path, tok.line, "1.4", "Annex K requested by __STDC_WANT_LIB_EXT1__", true)
      continue
    if tok.kind == tkIdent and tok.text in c11Words:
      findings.add(path, tok.line, "1.4", "emergent feature '" & tok.text & "'", true)
    elif tok.kind == tkIdent and tok.text in annexK and tx(tokens, i + 1) == "(" and
        not memberBefore(tokens, i):
      findings.add(path, tok.line, "1.4", "Annex K function '" & tok.text & "'", true)

proc ifNames(text: string): seq[string] =
  ## Identifiers in a `#if` or `#elif` condition, outside `defined` and the
  ## `__has_` tests.
  let words = ppIdentsOf(text)
  var i = 1
  while i < words.len:
    let w = words[i]
    if w == "defined":
      i += 2
      continue
    if w.startsWith("__has_"):
      inc i
      continue
    result.add w
    inc i

proc citeUndefIf(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 20.9. A name in `#if` or `#elif` that this file `#undef`'d
  ## on every path to it, with no `#define` and no `#include` since. A name
  ## that is defined on some path, and a name never named here, stay not
  ## decided.
  ## Names are kept in seqs. HashSet intersection grew without bound here:
  ## each `#endif` copied a set whose table then doubled.
  type Frame = object
    entry: seq[string]
    arms: seq[seq[string]]
    hasElse: bool
  proc hasName(names: seq[string], name: string): bool =
    name in names
  proc addName(names: var seq[string], name: string) =
    if name.len > 0 and name notin names:
      names.add name
  proc dropName(names: var seq[string], name: string) =
    var kept: seq[string] = @[]
    for n in names:
      if n != name:
        kept.add n
    names = kept
  proc meet(a, b: seq[string]): seq[string] =
    for n in a:
      if n in b:
        result.add n
  var cur: seq[string] = @[]
  var stack: seq[Frame] = @[]
  for tok in tokens:
    if tok.kind != tkPp:
      continue
    let word = directiveWord(tok.text)
    case word
    of "if", "ifdef", "ifndef":
      if word == "if":
        for n in ifNames(cutDirectiveComment(tok.text)):
          if hasName(cur, n):
            findings.add(path, tok.line, "20.9", "'" & n & "' is not defined here", true)
      stack.add Frame(entry: cur)
    of "elif", "else", "elifdef", "elifndef":
      if stack.len > 0:
        stack[^1].arms.add cur
        cur = stack[^1].entry
        if word == "else":
          stack[^1].hasElse = true
        if word == "elif":
          for n in ifNames(cutDirectiveComment(tok.text)):
            if hasName(cur, n):
              findings.add(path, tok.line, "20.9", "'" & n & "' is not defined here", true)
    of "endif":
      if stack.len > 0:
        var f = stack.pop()
        f.arms.add cur
        if not f.hasElse:
          f.arms.add f.entry
        cur = f.arms[0]
        for arm in f.arms[1 .. ^1]:
          cur = meet(cur, arm)
    of "undef":
      addName(cur, undefName(tok.text))
    of "define":
      dropName(cur, defineName(tok.text))
    of "include", "include_next", "import":
      cur.setLen(0)
    else:
      discard

proc citeCodeComments(findings: var seq[Finding], path, src: string) =
  ## MISRA C:2012 Dir 4.4. A comment line shaped like code: a directive, a
  ## statement that ends in `;` after a call or an assignment, a control
  ## header that opens a brace, or a lone closing brace. A `@code` or `\code`
  ## block and a fenced block are documentation.
  proc codeLike(raw: string): bool =
    var s = raw.strip()
    while s.len > 0 and s[0] in {'*', '/', '!', '<'}:
      s = s[1 .. ^1].strip()
    if s.endsWith("*/"):
      s = s[0 ..< s.len - 2].strip()
    if s.len == 0:
      return false
    for d in ["#include", "#define", "#if", "#endif", "#else", "#undef", "#elif"]:
      if s.startsWith(d) and (s.len == d.len or s[d.len] in {' ', '\t', '<', '"', 'd', 'n'}):
        return true
    if s in ["}", "};", "} else {", "break;", "continue;", "return;"]:
      return true
    var wordEnd = 0
    while wordEnd < s.len and s[wordEnd] in {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_'}:
      inc wordEnd
    let first = s[0 ..< wordEnd]
    if s[^1] == ';':
      if s.len >= 2 and s[^2] == ')' and '(' in s and ' ' notin s[0 ..< s.find('(')]:
        return true
      if first in ["return", "goto"] and s.len > first.len and s[first.len] == ' ':
        return s.count(' ') <= 3
      if first.len > 0 and first.len < s.len:
        var j = first.len
        while j < s.len and s[j] in {'.', '-', '>', '[', ']', '_', 'a' .. 'z', 'A' .. 'Z', '0' .. '9'}:
          inc j
        while j < s.len and s[j] == ' ':
          inc j
        if j + 1 < s.len and s[j] == '=' and s[j + 1] != '=':
          return true
        if j + 2 < s.len and s[j] in {'+', '-', '*', '/', '|', '&'} and s[j + 1] == '=':
          return true
      return false
    if s[^1] == '{':
      if first in ["if", "for", "while", "switch", "else", "do"]:
        return true
      return s.endsWith(") {") or s.endsWith("){")
    false
  var i = 0
  var line = 1
  while i < src.len:
    let c = src[i]
    if c == '\n':
      inc line
      inc i
      continue
    if c == '"' or c == '\'':
      var j = i + 1
      while j < src.len and src[j] != c and src[j] != '\n':
        if src[j] == '\\':
          inc j
        inc j
      i = j + 1
      continue
    if c == '/' and i + 1 < src.len and src[i + 1] in {'/', '*'}:
      let isBlock = src[i + 1] == '*'
      var j = i + 2
      var text = ""
      while j < src.len:
        if isBlock and src[j] == '*' and j + 1 < src.len and src[j + 1] == '/':
          j += 2
          break
        if not isBlock and src[j] == '\n':
          break
        text.add src[j]
        inc j
      var fenced = false
      var hit = -1
      var at = line
      for row in text.split('\n'):
        let r = row.strip()
        if "@code" in r or "\\code" in r or r.startsWith("```"):
          fenced = true
        elif "@endcode" in r or "\\endcode" in r:
          fenced = false
        elif not fenced and hit < 0 and codeLike(row):
          hit = at
        inc at
      if hit > 0:
        findings.add(path, hit, "Dir 4.4", "comment holds code", false)
      line += text.count('\n')
      i = j
      continue
    inc i

proc normName(s: string): string =
  var t = s.replace("rn", "m")
  for c in t:
    case c
    of 'I': result.add 'l'
    of '_': discard
    else:
      let low = toLowerAscii(c)
      case low
      of '1': result.add 'l'
      of '0': result.add 'o'
      of '5': result.add 's'
      of '2': result.add 'z'
      of '8': result.add 'b'
      of 'h': result.add 'n'
      else: result.add low

proc citeLookAlike(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 Dir 4.5. Two ordinary names that differ only by case, by
  ## `_`, or by a character that reads alike (`l` `1` `I`, `O` `0`, `S` `5`,
  ## `Z` `2`, `B` `8`, `n` `h`, `rn` `m`), with overlapping scope in this
  ## file: file scope, a function's parameters, and its outermost block. A
  ## name in an inner block is compared with those. Two inner blocks, a
  ## member, a tag, and a macro stay not decided.
  let scan = fileScan(tokens)
  var cited = initHashSet[string]()
  proc usable(d: CDecl): bool =
    d.name.len > 0 and d.name notin gnuWords and not plainIdent(tokens, d.at + 1)
  proc pair(findings: var seq[Finding], a, b: CDecl) =
    if a.name == b.name or normName(a.name) != normName(b.name):
      return
    let key = min(a.name, b.name) & "\t" & max(a.name, b.name)
    if key in cited:
      return
    cited.incl key
    let later = if a.at > b.at: a else: b
    let earlier = if a.at > b.at: b else: a
    findings.add(path, tokens[later.at].line, "Dir 4.5",
      "'" & later.name & "' looks like '" & earlier.name & "'", false)
  var top: seq[CDecl] = @[]
  var names = initHashSet[string]()
  for d in scan.decls:
    if usable(d) and d.name notin names:
      names.incl d.name
      top.add d
  for i in 0 ..< top.len:
    for j in i + 1 ..< top.len:
      pair(findings, top[i], top[j])
  for fn in scan.fns:
    var outer: seq[CDecl] = @[]
    for d in paramDecls(tokens, fn.paramOpen, fn.paramClose):
      if usable(d):
        outer.add d
    var inner: seq[CDecl] = @[]
    for d in declsIn(tokens, fn.bodyOpen + 1, fn.bodyClose):
      if not usable(d):
        continue
      var depth = 0
      var paren = 0
      for m in fn.bodyOpen + 1 ..< d.at:
        case tokens[m].text
        of "{": inc depth
        of "}": dec depth
        of "(": inc paren
        of ")": dec paren
        else: discard
      if depth == 0 and paren == 0: outer.add d else: inner.add d
    for i in 0 ..< outer.len:
      for t in top:
        pair(findings, outer[i], t)
      for j in i + 1 ..< outer.len:
        pair(findings, outer[i], outer[j])
    for d in inner:
      for t in top:
        pair(findings, d, t)
      for o in outer:
        pair(findings, d, o)

proc citeBasicTypes(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 Dir 4.6. An object, a parameter, or a function return
  ## written with a basic numerical type: `short`, `int`, `long`, `float`,
  ## `double`, or a signed or unsigned `char`. Plain `char`, `_Bool`, a
  ## typedef definition, and `main` are quiet. A member, a cast, and a
  ## prototype's parameters stay not decided.
  proc numeric(d: CDecl): bool =
    d.base in numericBases or (d.base == "char" and d.sign.len > 0)
  proc judge(findings: var seq[Finding], d: CDecl) =
    if d.name.len == 0 or d.isTypedef or d.name in gnuWords or plainIdent(tokens, d.at + 1):
      return
    if numeric(d):
      let shown = if d.sign.len > 0 and d.base != "char": d.sign & " " & d.base
                  elif d.sign.len > 0: d.sign & " char" else: d.base
      findings.add(path, tokens[d.at].line, "Dir 4.6",
        "'" & d.name & "' uses the basic type '" & shown & "'", false)
  let scan = fileScan(tokens)
  for d in scan.decls:
    if d.name != "main":
      judge(findings, d)
  for fn in scan.fns:
    if fn.name != "main":
      for d in paramDecls(tokens, fn.paramOpen, fn.paramClose):
        judge(findings, d)
    for d in declsIn(tokens, fn.bodyOpen + 1, fn.bodyClose):
      judge(findings, d)

proc citeMacroAsFunction(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 Dir 4.9. A function-like macro whose body is one expression
  ## over its parameters and which this file calls only inside function
  ## bodies, as a value. A body with `#`, `##`, a statement, a type word,
  ## `sizeof`, `__FILE__`, `__LINE__`, or a write to a parameter is not
  ## interchangeable with a function. A use in `#if`, after `case`, in a
  ## bound, at file scope, or as an lvalue keeps the macro quiet.
  type Mac = object
    name: string
    line: int
    params: seq[string]
    body: seq[Tok]
  const blocked = ["do", "while", "for", "if", "else", "switch", "return", "break",
    "continue", "goto", "case", "default", "sizeof", "_Generic", "typeof", "__typeof__",
    "__typeof", "_Alignof", "alignof", "offsetof", "__builtin_offsetof", "va_arg",
    "va_start", "va_end", "va_copy", "__VA_ARGS__", "__FILE__", "__LINE__", "__func__",
    "__FUNCTION__", "asm", "__asm__", "typedef", "static", "extern"]
  var macs: seq[Mac] = @[]
  var names = initHashSet[string]()
  for tok in tokens:
    if tok.kind != tkPp:
      continue
    let mac = macroParams(tok.text)
    if mac.name.len == 0:
      continue
    names.incl mac.name
    if '#' in mac.body or "..." in tok.text:
      continue
    let body = lex(mac.body)
    if body.len == 0:
      continue
    var ok = true
    for k, b in body:
      if b.kind == tkPp or b.text in [";", "{", "}"] or b.text in blocked or
          b.text in cBase or b.text in cQual or b.text in ["struct", "union", "enum"] or
          b.text.startsWith("__builtin"):
        ok = false
        break
      if b.kind == tkIdent and b.text in mac.params:
        if nameModified(body, k) or memberBefore(body, k):
          ok = false
          break
        if tx(body, k - 1) == "(" and tx(body, k + 1) == ")" and operandStart(body, k + 2):
          ok = false
          break
        if tx(body, k + 1) == "*" and tx(body, k + 2) == ")":
          ok = false
          break
    if ok:
      macs.add Mac(name: mac.name, line: tok.line, params: mac.params, body: body)
  if macs.len == 0:
    return
  let scan = fileScan(tokens)
  var inBody = newSeq[bool](tokens.len)
  for fn in scan.fns:
    for m in fn.bodyOpen + 1 ..< fn.bodyClose:
      inBody[m] = true
  var bad = initHashSet[string]()
  var used = initHashSet[string]()
  for name in names:
    var keep = false
    for mac in macs:
      if mac.name == name:
        keep = true
    if not keep:
      bad.incl name
  for tok in tokens:
    if tok.kind == tkPp and directiveWord(tok.text) in ["if", "elif"]:
      for w in ppIdentsOf(tok.text):
        bad.incl w
  for k in 0 ..< tokens.len:
    let name = tokens[k].text
    if tokens[k].kind != tkIdent or name notin names or tx(tokens, k + 1) != "(":
      continue
    if not inBody[k]:
      bad.incl name
      continue
    let close = matchDelim(tokens, k + 1, "(", ")")
    let before = prevSig(tokens, k - 1)
    if close < 0 or tx(tokens, before) in ["case", "&"] or incAt(tokens, close + 1) or
        assignAt(tokens, close + 1) or
        (tx(tokens, close + 1) in ["+", "-", "*", "/", "%", "&", "|", "^"] and assignAt(tokens, close + 2)) or
        tx(tokens, close + 1) in [".", "["] or (tx(tokens, close + 1) == "-" and tx(tokens, close + 2) == ">"):
      bad.incl name
      continue
    var m = before
    var depth = 0
    while m >= 0 and tokens[m].text notin [";", "{", "}"]:
      if tokens[m].text in ["]", ")"]:
        inc depth
      elif tokens[m].text == "[":
        if depth == 0:
          bad.incl name
        else:
          dec depth
      elif tokens[m].text == "(":
        dec depth
      elif tokens[m].text == "static":
        bad.incl name
      dec m
    for a in k + 2 ..< close:
      if tokens[a].text in cBase or tokens[a].text in ["struct", "union", "enum"]:
        bad.incl name
    used.incl name
  var changed = true
  while changed:
    changed = false
    for mac in macs:
      if mac.name in bad:
        continue
      for b in mac.body:
        if b.kind == tkIdent and b.text in bad and b.text in names:
          bad.incl mac.name
          changed = true
          break
  for mac in macs:
    if mac.name in used and mac.name notin bad:
      findings.add(path, mac.line, "Dir 4.9", "function-like macro '" & mac.name & "' could be a function", false)

proc precOf(tokens: seq[Tok], k: int): tuple[prec: int, width: int] =
  ## The binary operator that starts at k, and how many tokens it spans.
  ## `->` is `-` `>` and is not an operator. `?:` is 2 and the `?` is 0.
  let t = tx(tokens, k)
  let n = tx(tokens, k + 1)
  if t == "-" and n == ">":
    return (0, 1)
  if t in ["*", "/", "%"]:
    return (12, 1)
  if t in ["+", "-"]:
    return (11, 1)
  if (t == "<" or t == ">") and n == t and tx(tokens, k + 2) != "=":
    return (10, 2)
  if t in ["<", ">"]:
    return (9, if n == "=": 2 else: 1)
  if (t == "=" or t == "!") and n == "=":
    return (8, 2)
  if t == "&" and n != "&" and n != "=":
    return (7, 1)
  if t == "^" and n != "=":
    return (6, 1)
  if t == "|" and n != "|" and n != "=":
    return (5, 1)
  if t == "&" and n == "&":
    return (4, 2)
  if t == "|" and n == "|":
    return (3, 2)
  (0, 1)

proc binaryHere(tokens: seq[Tok], k: int): bool =
  ## The sign at k is binary: the token before it ends an operand, or closes
  ## a cast.
  let prev = prevSig(tokens, k - 1)
  if prev >= 0 and tokens[prev].text == ")":
    if castBefore(tokens, k):
      return false
    if ctrlOpen(tokens, openOf(tokens, prev)):
      return false
  operandEnd(tokens, prev)

proc citePrecedence(findings: var seq[Finding], path: string, tokens: seq[Tok]) =
  ## MISRA C:2012 12.1. Two binary operators of different precedence in one
  ## expression, with no parenthesis between them. Parentheses, brackets,
  ## `;`, `,`, a label colon, `=`, and the controlling expression of `if`,
  ## `while`, `switch`, and `for` each start a new expression. `sizeof` with
  ## an operand that is not parenthesized is cited on the operator after it.
  var region: seq[int] = @[]
  var cited = false
  var ques = 0
  var i = 0

  template note(prec, line: int) =
    for p in region:
      if p != prec and not cited:
        cited = true
        findings.add(path, line, "12.1",
          "operators of different precedence are not parenthesized", false)
    region.add prec

  template flush() =
    region.setLen(0)
    cited = false

  while i < tokens.len:
    let t = tokens[i]
    if t.kind == tkPp:
      inc i
      continue
    if t.text in ["(", "[", "{", ")", "]", "}", ";", ","] or
        (t.text == ":" and ques == 0):
      flush()
      inc i
      continue
    if t.text == "=" and assignAt(tokens, i):
      flush()
      inc i
      continue
    if t.text in ["+", "-", "*", "/", "%", "&", "|", "^"] and tx(tokens, i + 1) == "=" and
        assignAt(tokens, i + 1):
      flush()
      i += 2
      continue
    if (t.text == "<" or t.text == ">") and tx(tokens, i + 1) == t.text and
        tx(tokens, i + 2) == "=":
      flush()
      i += 3
      continue
    if t.text == "?":
      note(2, t.line)
      inc ques
      inc i
      continue
    if t.text == ":" and ques > 0:
      dec ques
      inc i
      continue
    if t.text == "sizeof" and tx(tokens, sig(tokens, i + 1, tokens.len)) != "(":
      var m = sig(tokens, i + 1, tokens.len)
      if plainIdent(tokens, m) or (m < tokens.len and tokens[m].kind in {tkNum, tkStr}):
        inc m
      while m < tokens.len and (tokens[m].text == "[" or tokens[m].text == "." or
          (tokens[m].text == "-" and tx(tokens, m + 1) == ">")):
        if tokens[m].text == "[":
          let close = matchDelim(tokens, m, "[", "]")
          if close < 0:
            break
          m = close + 1
        else:
          m += (if tokens[m].text == ".": 2 else: 3)
      let after = sig(tokens, m, tokens.len)
      if after < tokens.len:
        let nxt = precOf(tokens, after)
        if nxt.prec >= 2 and binaryHere(tokens, after):
          findings.add(path, t.line, "12.1", "sizeof operand is not parenthesized", false)
      inc i
      continue
    if incAt(tokens, i):
      i += 2
      continue
    let got = precOf(tokens, i)
    if got.prec > 0 and binaryHere(tokens, i):
      note(got.prec, t.line)
      i += got.width
      continue
    inc i
  flush()

proc ppIdentsOf(text: string): seq[string] =
  ## Identifiers in directive text, outside strings, character constants,
  ## comments, and numbers. The directive word comes first.
  var i = 0
  while i < text.len:
    let c = text[i]
    if c == '"' or c == '\'':
      var j = i + 1
      while j < text.len and text[j] != c:
        if text[j] == '\\':
          inc j
        inc j
      i = j + 1
    elif c == '/' and i + 1 < text.len and text[i + 1] == '*':
      let e = text.find("*/", i + 2)
      i = if e < 0: text.len else: e + 2
    elif c == '/' and i + 1 < text.len and text[i + 1] == '/':
      let e = text.find('\n', i)
      i = if e < 0: text.len else: e
    elif c in {'0' .. '9'}:
      while i < text.len and text[i] in {'0' .. '9', 'a' .. 'z', 'A' .. 'Z', '_', '.'}:
        inc i
    elif c in {'a' .. 'z', 'A' .. 'Z', '_'}:
      var j = i
      while j < text.len and text[j] in {'a' .. 'z', 'A' .. 'Z', '0' .. '9', '_'}:
        inc j
      result.add text[i ..< j]
      i = j
    else:
      inc i

proc nameWords(path: string, tokens: seq[Tok]): seq[NameUse] =
  ## Ordinary names: a token that is not a tag or a member, and a name in
  ## directive text other than the macro a `#define` names and a header.
  for i, tok in tokens:
    if tok.kind == tkIdent:
      if isKeyword(tok.text) or memberBefore(tokens, i) or
          tx(tokens, prevSig(tokens, i - 1)) in ["struct", "union", "enum"]:
        continue
      result.add NameUse(path: path, name: tok.text)
    elif tok.kind == tkPp:
      let word = directiveWord(tok.text)
      var words = ppIdentsOf(tok.text)
      if words.len > 0:
        words = words[1 .. ^1]
      case word
      of "include", "include_next", "import":
        let rest = afterDirective(tok.text)
        if rest.startsWith("<") or rest.startsWith("\""):
          words = @[]
      of "define":
        if words.len > 0:
          words = words[1 .. ^1]
      of "if", "ifdef", "ifndef", "elif", "elifdef", "elifndef", "undef":
        discard
      else:
        words = @[]
      for w in words:
        result.add NameUse(path: path, name: w)

proc macroDefs(path: string, tokens: seq[Tok]): seq[MacroDef] =
  var defs: seq[(int, MacroDef)] = @[]
  var incs: seq[(int, string)] = @[]
  for i, tok in tokens:
    if tok.kind != tkPp:
      continue
    let name = defineName(tok.text)
    if name.len > 0:
      defs.add (i, MacroDef(path: path, line: tok.line, name: name))
    if directiveWord(tok.text) in ["include", "include_next", "import"]:
      let rest = afterDirective(tok.text)
      let header = baseHeader(headerOf(tok.text))
      incs.add (i, if rest.startsWith("\"") and header.len > 0: header else: "<")
  for (at, def) in defs:
    var d = def
    for (pos, header) in incs:
      if pos > at:
        d.later.add header
    result.add d

proc unusedTypedefs*(typedefs: seq[TypedefRef], words: seq[NameUse]): seq[Finding] =
  ## MISRA C:2012 2.3. A typedef name that no passed file names again. Each
  ## declarator is one sighting of the name, so a use is one more. A file
  ## that was not passed is not seen.
  var seen = initCountTable[string]()
  for w in words:
    seen.inc w.name
  var decls = initCountTable[string]()
  for t in typedefs:
    decls.inc t.name
  for t in typedefs:
    if seen[t.name] <= decls[t.name]:
      result.add Finding(path: t.path, line: t.line, rule: "2.3",
        text: "unused typedef '" & t.name & "'", required: false)

proc unusedMacros*(defs: seq[MacroDef], words: seq[NameUse]): seq[Finding] =
  ## MISRA C:2012 2.5. A macro that no passed file names again, in code or in
  ## a directive. `#undef` and `#ifdef` are uses. A macro followed by an
  ## `#include` of a header that was not passed stays not decided, because
  ## that header may read it, and so does a reserved name.
  var seen = initCountTable[string]()
  var files = initHashSet[string]()
  for w in words:
    seen.inc w.name
    files.incl baseHeader(w.path)
  for d in defs:
    files.incl baseHeader(d.path)
  for d in defs:
    if seen[d.name] > 0 or reservedName(d.name) and d.name.len > 1 and
        (d.name[1] == '_' or d.name[1] in {'A' .. 'Z'}):
      continue
    var open = false
    for header in d.later:
      if header == "<" or header notin files:
        open = true
    if not open:
      result.add Finding(path: d.path, line: d.line, rule: "2.5",
        text: "unused macro '" & d.name & "'", required: false)

proc citeMisra(findings: var seq[Finding], path, src: string, tokens: seq[Tok]) =
  citeEmergent(findings, path, tokens)
  citeStaticAgain(findings, path, tokens)
  citePartialInit(findings, path, tokens)
  citeImplicitCall(findings, path, tokens)
  citeReservedDecl(findings, path, tokens)
  citeUndefIf(findings, path, tokens)
  citeCodeComments(findings, path, src)
  citeLookAlike(findings, path, tokens)
  citeBasicTypes(findings, path, tokens)
  citeMacroAsFunction(findings, path, tokens)
  citeSwitchShape(findings, path, tokens, 0, tokens.len)
  citePrecedence(findings, path, tokens)
  for fn in fileScan(tokens).fns:
    citeIncMix(findings, path, tokens, fn.bodyOpen + 1, fn.bodyClose)
    citeForShape(findings, path, tokens, fn.bodyOpen + 1, fn.bodyClose)
    citeAsmMix(findings, path, tokens, fn)
