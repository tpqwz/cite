## cite: report guideline numbers a parse can see.
##
## A finding means the source matched a checked row. A guideline that needs
## values is listed by --matrix as not decided. Silence is not a proof.
## MISRA wording is not included. CERT details are short paraphrases.

import std/algorithm
import std/os
import std/osproc
import std/sets
import std/strutils
import std/tables
import check
import lex
import rules

const citeVersion = "0.2.0-alpha.4"

proc hasBuildPart(path: string): bool =
  for part in path.replace('\\', '/').split('/'):
    if part == "build":
      return true
  false

proc filesOf(root: string): seq[string] =
  if fileExists(root):
    let ext = root.splitFile.ext
    if ext in [".c", ".h", ".sc"] and not hasBuildPart(root):
      return @[root]
    return
  if not dirExists(root):
    stderr.writeLine(root & ": not a file or directory")
    return
  for path in walkDirRec(root):
    let ext = path.splitFile.ext
    if ext in [".c", ".h", ".sc"] and not hasBuildPart(path):
      result.add(path)
  result.sort()

proc isMisraId(id: string): bool =
  ## A rule number, or a directive written "Dir N.N".
  id.len > 0 and (id[0] in {'0' .. '9'} or id.startsWith("Dir "))

proc cmpRule(a, b: string): int =
  let aNum = isMisraId(a)
  let bNum = isMisraId(b)
  if aNum and bNum:
    proc key(name: string): seq[int] =
      ## Rules sort before directives.
      let dir = name.startsWith("Dir ")
      result.add(if dir: 1 else: 0)
      for part in (if dir: name[4 .. ^1] else: name).split('.'):
        try:
          result.add(parseInt(part))
        except ValueError:
          result.add(0)
    let ka = key(a)
    let kb = key(b)
    for i in 0 ..< max(ka.len, kb.len):
      let x = if i < ka.len: ka[i] else: 0
      let y = if i < kb.len: kb[i] else: 0
      if x != y: return cmp(x, y)
    return 0
  if aNum != bNum:
    return if aNum: -1 else: 1
  cmp(a, b)

proc matrixAgrees() =
  var checked = initHashSet[string]()
  for id in checkedIds:
    if id in checked:
      quit("duplicate checked id " & id, 1)
    checked.incl(id)
  for id in ruledIds():
    if id notin checked:
      quit("rule table id " & id & " is missing from checkedIds", 1)
  var undec = initHashSet[string]()
  for row in undecided():
    if row[0] in undec:
      quit("duplicate undecided id " & row[0], 1)
    undec.incl(row[0])
  var partial = initHashSet[string]()
  for id in partialIds:
    if id in partial:
      quit("duplicate partial id " & id, 1)
    partial.incl(id)
    if id notin checked or id notin undec:
      quit(id & " must stay in checkedIds and undecidedRows", 1)
  for id in checked:
    if id in undec and id notin partial:
      quit(id & " is checked and still not decided", 1)

proc printMatrix() =
  var misra: seq[string] = @[]
  var cert: seq[string] = @[]
  for id in checkedIds:
    if isMisraId(id):
      misra.add(id)
    else:
      cert.add(id)
  misra.sort(cmpRule)
  cert.sort(cmpRule)
  echo "checked"
  echo "  MISRA " & misra.join(" ")
  echo "  CERT " & cert.join(" ")
  echo "not decided"
  var rows = undecided()
  rows.sort(proc (a, b: (string, string)): int = cmpRule(a[0], b[0]))
  for row in rows:
    let family = if isMisraId(row[0]): "MISRA" else: "CERT"
    echo "  " & family & " " & row[0] & "  " & row[1]

proc witnessOf(src: string, line: int): string =
  ## The smallest brace-bounded fragment that covers the line.
  let lines = src.splitLines()
  if line < 1 or line > lines.len:
    return ""
  var depth = 0
  var starts: seq[int] = @[]
  var bestL = line - 1
  var bestR = line - 1
  var best = high(int)
  var found = false
  for i, row in lines:
    for ch in row:
      if ch == '{':
        inc depth
        starts.add(i)
      elif ch == '}' and depth > 0 and starts.len > 0:
        let opened = starts[^1]
        starts.setLen(starts.len - 1)
        dec depth
        if opened <= line - 1 and line - 1 <= i and i - opened < best:
          best = i - opened
          bestL = opened
          bestR = i
          found = true
  if not found:
    return lines[line - 1]
  lines[bestL .. bestR].join("\n")

proc stripLineDir(src: string): string =
  var kept: seq[string] = @[]
  for line in src.splitLines():
    let trimmed = line.strip()
    if trimmed.startsWith("#line") or trimmed.startsWith("# line"):
      continue
    kept.add(line)
  kept.join("\n")

proc tokensOf(src: string): seq[Tok] =
  let body = if looksSpaced(src): restoreSpaced(src) else: src
  lex(body)

proc diffTexts*(spacedSrc, emitted: string): seq[string] =
  ## Token differences between cite's restored spaced C and an offside emit.
  ## This is not a guideline.
  let host = stripLineDir(emitted)
  let a = tokensOf(spacedSrc)
  let b = tokensOf(host)
  let n = min(a.len, b.len)
  var i = 0
  while i < n:
    if a[i].text != b[i].text:
      result.add($a[i].line & ": cite '" & a[i].text & "' offside '" & b[i].text & "'")
      if result.len >= 20:
        return
    inc i
  if a.len != b.len and result.len < 20:
    result.add("cite has " & $a.len & " tokens, offside has " & $b.len)

proc offsideBin(): string =
  ## Prefer the offside built beside this checkout. A PATH binary can be
  ## something else.
  let env = getEnv("OFFSIDE")
  if env.len > 0 and fileExists(env):
    return env
  var dir = getCurrentDir()
  for _ in 0 .. 4:
    for cand in [dir / "c" / "build" / "offside", dir / ".." / "c" / "build" / "offside"]:
      if fileExists(cand):
        return cand
    let parent = dir.parentDir()
    if parent == dir:
      break
    dir = parent
  let found = findExe("offside")
  if found.len > 0:
    return found
  ""

proc loadMap(path: string): Table[int, int] =
  ## offside `--map` lines are `host-line spaced-line`.
  result = initTable[int, int]()
  if path.len == 0 or not fileExists(path):
    return
  for line in readFile(path).splitLines():
    let parts = line.splitWhitespace()
    if parts.len >= 2:
      try:
        result[parseInt(parts[0])] = parseInt(parts[1])
      except ValueError:
        discard

proc selfTest() =
  let src = """
#include <stdio.h>
#include <stdarg.h>
#include <setjmp.h>
#include <signal.h>
#include <time.h>
#include <tgmath.h>
#include <fenv.h>
#include <bad'name.h>
#include MACRO
#define if 1
long lit = 1l;
int zero = 0;
int hex = 0x10;
int oct = 012;
int * restrict rp;
int oldStyle();
int twice(int n) {
    if (n) return twice(n - 1);
    return n;
}
void show(void) {
    printf("%d\\n", twice(1));
    printf("a" "b\\n");
    printf(buf);
    fprintf(stderr, fmt);
    snprintf(dst, 4, "%s", name);
    exit(0);
    system("ls");
    atoi("1");
    rand();
    gets(buf);
    FILE *kept = fopen("a", "r");
    fopen("b", "r");
    malloc(4);
    qsort(0, 0, 0, 0);
    goto done;
    done: ;
}
#define _FOO 1
#undef plain
#undef _FOO
int _Bar(void) { return 1; }
void bodies(int x) {
  if (x) return;
  if (x) { return; }
  while (x) x = 0;
  do { x = 0; } while (x);
}
int missing(void) { int y; }
void declInSwitch(int x) {
  switch (x) {
    int z;
    case 1: break;
  }
}
void elseIf(int x) {
  if (x) {
    x = 1;
  } else if (x) {
    x = 2;
  }
  if (x) {
    x = 3;
  } else if (x) {
    x = 4;
  } else {
    x = 5;
  }
  if (x) {
    if (x) {
      x = 6;
    } else if (x) {
      x = 7;
    }
  } else {
    x = 8;
  }
}
void switches(int x) {
  switch (x) {
    case 1:
      x = 1;
    case 2:
      break;
    default:
      x = 2;
  }
  switch (x) {
    case 3:
      x = 3;
      /* fall through */
    case 4:
      break;
    default:
      break;
  }
  switch (x) {
    case 1:
      break;
    default:
      break;
    case 2:
      break;
  }
  switch (x) {
    default:
      break;
    case 1:
      break;
  }
  switch (x) {
    case 9:
      return;
    default:
      break;
  }
  switch (x) {
    case 10: {
      x = 10;
      break;
    }
    case 11:
      if (x) {
        continue;
      } else {
        break;
      }
    case 12:
      if (x) {
        break;
      }
    default:
      break;
  }
}
int oldDef() {
  return 1;
}
int knr(a)
  int a;
{
  return a;
}
int knrDup(a, a)
  int a;
{
  return a;
}
int knrDecl(a, b, c)
  int a;
  int a;
  int *b;
  int *b;
  int (c);
  int (c);
{
  return a;
}
void unusedParam(int used, int ignored) {
  used = 1;
}
void unusedParen(int (unusedParenName)) {
}
void unusedWrap(int ((unusedWrapName))) {
}
void unusedStar(int (*unusedStarName)) {
}
void unusedOut(int *(unusedOutName)) {
}
void unusedArr(int (unusedArrName)[2]) {
}
void unusedFn(int (unusedFnName)(void)) {
}
void modParen(int (modParenName)) {
  modParenName = 1;
}
void modWrap(int ((modWrapName))) {
  modWrapName = 1;
}
void modStar(int (*modStarName)) {
  modStarName = 1;
}
void modOut(int *(modOutName)) {
  modOutName = 1;
}
void modArr(int (modArrName)[2]) {
  modArrName = 1;
}
void modCmp(int (modCmpName)) {
  if (modCmpName == 1) {
  }
}
void modThru(int *(modThruName)) {
  *modThruName = 1;
}
void modFn(int (modFnName)(void)) {
  modFnName = 1;
}
void jumps(void) {
  early:
  goto early;
  goto missing;
  goto later;
  {
    inner:
    ;
  }
  goto inner;
  goto into;
  {
    into:
    ;
  }
  later:
  ;
  unused:
  ;
}
void loops(int x) {
  while (x) {
    if (x) {
      break;
    }
    break;
  }
  while (x) {
    while (x) {
      break;
    }
    break;
  }
  for (;;) {
    break;
  }
  do {
    switch (x) {
      case 1:
        break;
      default:
        break;
    }
  } while (x);
}
void touch(int n) {
  n = n + 1;
  if (n == 1) {
    n++;
  }
}
void commas(void) {
  int i;
  int j;
  int pair = (1, 2);
  for (int a = 0, b = 0; a < 1; a++) {
    b = a;
  }
  for (i = 0, j = 1; i < 1; i++) {
    j = i;
  }
}
union Hold {
  int n;
  char raw[4];
  int holdDup;
  int holdDup;
};
struct Flex {
  int n;
  char data[];
};
struct Fixed {
  int n;
  char data[4];
};
struct BadOrder {
  char early[];
  int n;
};
struct OnlyFlex {
  char alone[];
};
struct BadOrder badOrder;
struct OnlyFlex onlyFlex;
typedef enum Color {
  RED = 1,
  BLUE = 2
} Color;
enum { RED_D, BLUE_D, GREEN_D = 1 };
enum { NEG_A = -1, NEG_B, NEG_C = 0 };
enum { SAME_A = 2, SAME_B = 2 };
struct KeptTag { int n; };
struct KeptTag keptObj;
extern int openEnded[];
extern int sizedExt[4];
extern int fnExt(int a[]);
int ***deep;
int ****deeper;
int **two;
int *const *const *deepC;
int (***deepParen);
int ((***deepWrap));
int (* const * const *deepQual);
int (*(**deepGap));
int (*(*(*deepEach)));
int (*(*twoGap));
int const ***deepConst;
int const (***deepConstParen);
int volatile ((***deepVol));
int const volatile (***deepBoth);
int const * const * const *deepConstBetween;
struct KeptTag const (***tagDeep);
int (**twoParen);
int (*fpParen)(void);
int const **twoConst;
int const (*fpConst)(void);
void takesDeep(int ***p) {
  (void)p;
}
void takesDeepParen(int (***p)) {
  (void)p;
}
void takesDeepConst(int const (***p)) {
  (void)p;
}
typedef int *OneStar;
OneStar **deepFromOne;
OneStar *twoFromOne;
typedef int **TwoStar;
TwoStar *deepFromTwo;
typedef int ***ThreeStar;
ThreeStar deepFromThree;
typedef int PlainTd;
PlainTd ***deepFromPlain;
typedef OneStar **FromTypedef;
FromTypedef deepFromChain;
typedef int *(*TdFn)(void);
TdFn *deepFromFn;
#if 0
typedef int *IfSame;
#else
typedef int *IfSame;
#endif
IfSame **deepFromIf;
#if 0
typedef int **IfDeep;
#else
typedef int *IfDeep;
#endif
IfDeep **quietIf;
void tdLeak(void) {
  typedef int *BlockOne;
  BlockOne **deepInside;
}
BlockOne **quietLeak;
void tdNestTd(void) {
  {
    typedef int *NestOne;
    NestOne **deepNestTd;
  }
  NestOne **quietNestTd;
}
void tdBlockChain(void) {
  typedef OneStar **BlockChain;
  BlockChain deepFromBlock;
}
void tdUse(void) {
  OneStar **deepInFn;
  OneStar *twoInFn;
  {
    OneStar **deepNest;
  }
}
void tdParam(OneStar **deepParam) {
  (void)deepParam;
}
void tdParamQuiet(OneStar *twoParam) {
  (void)twoParam;
}
void tdFor(void) {
  for (OneStar **deepFor;;) {
    break;
  }
}
void tdForQuiet(void) {
  for (OneStar *twoFor;;) {
    break;
  }
}
void tdCall(void) {
  tdParam(OneStar **deepParam);
}
void tdFp(int (*tdFpName)(OneStar **deepFp)) {
  (void)tdFpName;
}
void tdFpQuiet(int (*tdFpQuietName)(OneStar *twoFp)) {
  (void)tdFpQuietName;
}
int (*tdFpObj)(OneStar **deepFpObj);
int (*tdFpObjQuiet)(OneStar *twoFpObj);
void tdFnParam(int (tdFnName)(OneStar **deepFn)) {
  (void)tdFnName;
}
void tdFpCall(void) {
  tdParam(int (*tdFpCallName)(OneStar **deepFpCall));
}
int sideCall(void) {
  return 1;
}
void sideUses(int ready) {
  if (ready && sideCall()) {
  }
  if (ready || sideCall()) {
  }
  if (ready && (sideCall())) {
  }
  if (sideCall() && ready) {
  }
  if (ready && sideCall) {
  }
  if (ready && (*sideFp)()) {
  }
  if (ready || (*sideFp)()) {
  }
  if ((*sideFp)() && ready) {
  }
  if (ready && (*sideFp)) {
  }
  if (ready && (**sideFp)()) {
  }
  if (ready || (**sideFp)()) {
  }
  if ((**sideFp)() && ready) {
  }
  if (ready && (***sideFp)()) {
  }
  if (ready || (***sideFp)()) {
  }
  if ((***sideFp)() && ready) {
  }
  if (ready && (****sideFp)()) {
  }
  if (ready || (****sideFp)()) {
  }
  if ((****sideFp)() && ready) {
  }
  if (ready && (*****sideFp)()) {
  }
  if (ready && (* const *sideFp)()) {
  }
  if (ready || (* const *sideFp)()) {
  }
  if (ready && (* volatile *sideFp)()) {
  }
  if (ready && (* const *sideFp)) {
  }
  if (ready && (*(*sideFp))()) {
  }
  if (ready || (*(*sideFp))()) {
  }
  if ((*(*sideFp))() && ready) {
  }
  if (ready && ((*sideFp))()) {
  }
  if (ready && (sideCall)()) {
  }
  if (ready || (sideCall)()) {
  }
  if ((sideCall)() && ready) {
  }
  if (ready && (sideFp)()) {
  }
}
void arrSize(int sizedA[4], int openA[], int *ptr) {
  int localA[4];
  (void)sizeof(sizedA);
  (void)sizeof openA;
  (void)sizeof(ptr);
  (void)sizeof(localA);
  (void)sizeof(sizedA[0]);
}
void arrParen(int (sizedParen)[4]) {
  (void)sizeof(sizedParen);
}
void arrWrap(int ((sizedWrap))[4]) {
  (void)sizeof(sizedWrap);
}
void arrInside(int (sizedInside[4])) {
  (void)sizeof(sizedInside);
}
void arrStarInside(int (*sizedStars[4])) {
  (void)sizeof(sizedStars);
}
void arrPtr(int (*sizedPtr)[4]) {
  (void)sizeof(sizedPtr);
}
void vlaUse(int n) {
  int buf[n];
  int grid[n][4];
}
void vlaStar(int a[*]);
int answer(void) { return 1; }
void nothing(void) {}
void ignoreAnswer(void) {
  int kept;
  kept = answer();
  answer();
  (void)answer();
  nothing();
}
void boolCtrl(int a, int b) {
  int n;
  if (a + b) {
    n = 1;
  }
  if (a == b) {
    n = 2;
  }
  while (a & 1) {
    n = 0;
  }
  (void)n;
  for (n = 1; n-- > 0;) {
  }
}
void ptrInt(int n, int *p) {
  int x;
  int *q;
  int m;
  m = (int)p;
  q = (int *)n;
  q = (int *)&x;
  q = (int *)0;
  q = (int *)1;
  m = (int)&x;
  (void)m;
  (void)q;
}
void voidArith(int n, void *vp) {
  int m;
  void *q;
  q = (void *)n;
  q = (void *)1;
  m = (int)vp;
  (void)m;
  (void)q;
}
void fromVoid(void *vp, int *p) {
  int *q;
  q = (int *)vp;
  q = (int *)p;
  (void)q;
}
void objPtr(int *ip, char *cp) {
  char *a;
  int *b;
  a = (char *)ip;
  b = (int *)ip;
  (void)a;
  (void)b;
  (void)cp;
}
void floatPtr(int *ip, float f) {
  float g;
  int *q;
  g = (float)ip;
  q = (int *)f;
  g = (float)&g;
  (void)g;
  (void)q;
}
void ptrArith(int *p, int n) {
  int *q;
  int m;
  q = p + 1;
  q = p - n;
  q += 1;
  m = n + 1;
  q++;
  q = &n + 1;
  q = (&n) + 1;
  q = &(n) + 1;
  q = ((&n)) + 1;
  q = (p) + 1;
  q = ((p)) + 1;
  q = 1 + (p);
  (q) += 1;
  q = (p + 1) + 1;
  q = (1 + p) + 1;
  q = ((p + 1)) + 1;
  q = 1 + (p + 1);
  m = (m + 1) + 1;
  q = (p + 1 + 1) + 1;
  q = p + 1 + 1 + 1;
  q = p + 1 + 1 + 1 + 1;
  q = p + 1 + 1 + 1 + 1 + 1;
  q = p + 1 + 1 + 1 + 1 + 1 + 1;
  q = (p + 1 + 1 + 1) + 1;
  q = (p + 1 + 1 + 1 + 1) + 1;
  q = (p + 1 + 1 + 1 + 1 + 1) + 1;
  q = (p + 1 + 1 + 1 + 1 + 1 + 1) + 1;
  q = (1 + 1 + 1 + p) + 1;
  q = (1 + 1 + 1 + 1 + p) + 1;
  q = (1 + 1 + 1 + 1 + 1 + p) + 1;
  q = (1 + 1 + 1 + 1 + 1 - p) + 1;
  q = (1 + (p)) + 1;
  q = (1 + ((p))) + 1;
  m = (1 + (m)) + 1;
  m = (1 + ((m))) + 1;
  q = (1 + 1 + (p)) + 1;
  m = (1 + 1 + (m)) + 1;
  q = p - 1 - 1;
  q = p + 1 - 1;
  q = p - 1 + 1;
  q = 1 + p - 1;
  q = 1 - p + 1;
  m = m + 1 - 1;
  q = p - 1 - 1 - 1;
  q = p - 1 - 1 - 1 - 1;
  q = p - 1 - 1 - 1 - 1 - 1;
  m = m + 1 + 1 + 1;
  m = m + 1 + 1 + 1 + 1;
  m = m + 1 + 1 + 1 + 1 + 1;
  m = m + 1 + 1 + 1 + 1 + 1 + 1;
  q = (1 - p) + 1;
  m = (m) + 1;
  q = (int *)m + 1;
  q = (int *)m + 1 + 1;
  q = (int *)m + 1 + 1 + 1 + 1 + 1;
  q = (int *)m + 1 + 1 + 1 + 1 + 1 + 1;
  q = (int *)(m) + 1;
  q = (int *)(m) + 1 + 1;
  m = (int)m + 1;
  m = (int)m + 1 + 1;
  m = (int)(m) + 1;
  q = 1 + (int *)m;
  q = 1 + (int *)(m);
  m = 1 + (int)m;
  m = 1 + (int)(m);
  q = (1 + (int *)m) + 1;
  m = (1 + (int)m) + 1;
  q = (int * const)m + 1;
  q = (int * volatile)m + 1;
  q = (int * restrict)m + 1;
  q = (int * const volatile)m + 1;
  q = (int * const)m + 1 + 1;
  m = (int const)m + 1;
  q = ((int *)m) + 1;
  q = ((int *)(m)) + 1;
  q = (((int *)m)) + 1;
  m = ((int)m) + 1;
  m = ((*p)) + 1;
  q = ((int *)m) + 1 + 1;
  q = (1 + ((int *)m)) + 1;
  m = (1 + ((int)m)) + 1;
  q = (int *)1 + 1;
  q = (int *)0 + 1;
  q = (int *)1 + 1 + 1;
  q = (int *)(1) + 1;
  q = ((int *)1) + 1;
  q = ((int *)0) + 1;
  q = (((int *)1)) + 1;
  q = ((int *)(1)) + 1;
  q = 1 + (int *)1;
  q = 1 + ((int *)1);
  q = (1 + (int *)1) + 1;
  q = (int (*)[4])m + 1;
  q = (int (*)[4])m + 1 + 1;
  q = (int (* const)[4])m + 1;
  q = (int (*)[4][2])m + 1;
  q = (int (*)[])m + 1;
  q = 1 + (int (*)[4])m;
  q = ((int (*)[4])m) + 1;
  m = (int (*)(void))m + 1;
  q = (int (*)[citeNope + 1])m + 1;
  q = (int (*)[4 + 1])m + 1;
  q = (int (*)[sizeof(int)])m + 1;
  m = (int)1 + 1;
  m = ((int)1) + 1;
  m = ((int)(1)) + 1;
  m = 1 + (int)1;
  m = (1 + (int)1) + 1;
  m = m * 10 + (*p - '0');
  m = *(p) + 1;
  m = id(p) - 1;
  m = sizeof(p) - 1;
  (void)q;
  (void)m;
}
void ptrDiff(int *ip, char *cp, int *iq) {
  int n;
  n = ip - iq;
  n = ip - cp;
  n = (ip) - (cp);
  n = (ip) - (iq);
  n = ip - iq - 1;
  n = ip - iq - 1 - 1;
  n = ip - iq - 1 - 1 - 1;
  n = ip - iq - 1 - 1 - 1 - 1;
  (void)n;
}
void ptrLevel(int **citePp, int *citeP, int n) {
  int *q;
  int m;
  int *citeArr[4];
  int citeInts[4];
  q = citePp[0] + 1;
  q = *citePp + 1;
  q = citePp[n] + 1;
  q = 1 + *citePp;
  q = 1 + *(citePp);
  q = 1 + *((citePp));
  q = *(citePp) + 1 + 1;
  m = *(citeP) + 1 + 1;
  m = **(citePp) + 1 + 1;
  q = 1 + (*citePp);
  q = 1 + (*(citePp));
  q = 1 + (*((citePp)));
  q = 1 + ((*citePp));
  q = (*citePp) + 1;
  q = (*(citePp)) + 1;
  q = (*citePp) + 1 + 1;
  m = 1 + *(citeP);
  m = 1 + **(citePp);
  m = 1 + (*citeP);
  m = 1 + (**citePp);
  m = (*citeP) + 1;
  m = (**citePp) + 1;
  m = 1 + (*citePp)[0];
  m = (*citePp)[0] + 1;
  m = *(citePp)[0] + 1;
  m = 1 + *(citePp)[0];
  m = *citePp[0] + 1;
  m = 1 + *citePp[0];
  m = n * (citePp)[0] + 1;
  m = *(*citePp)[0] + 1;
  m = 1 + *(*citePp)[0];
  q = 1 + (citePp[0]);
  q = 1 + ((citePp)[0]);
  q = 1 + (((citePp)[0]));
  m = 1 + (citeP[0]);
  m = 1 + ((citeP)[0]);
  m = 1 + (citePp[0][0]);
  m = 1 + ((*citePp)[0]);
  m = (*citePp)[0] + 1 + 1;
  m = 1 + (*citePp)[0] + 1;
  m = *citePp[0] + 1 + 1;
  m = 1 + *citePp[0] + 1;
  q = 1 + citePp[0];
  q = 1 + citePp[0] + 1;
  citePp[0] += 1;
  *(citePp)[0] += 1;
  *(*citePp)[0] += 1;
  (*citePp[0]) += 1;
  ((*citePp[0])) += 1;
  m = (*citePp[0] + 1 - 1) + 1;
  m = (*citePp[0] + 1 - 1 + 1 - 1) + 1;
  m = (*citePp[0] + 1 - 1 + 1 - 1 + 1) - 1;
  m = (*citePp[0] + 1 - 1 + 1 - 1 + 1 - 1) + 1;
  citePp[0] -= 1;
  q = citePp[0] - 1;
  q = 1 - citePp[0];
  q = citePp[0] - 1 - 1;
  q = citePp[0] + 1 - 1;
  q = citePp[0] - 1 + 1;
  q = 1 + citePp[0] - 1;
  q = 1 - citePp[0] + 1;
  m = citeP[0] + 1 - 1;
  m = citePp[0][0] + 1 - 1;
  m = (*citePp)[0] + 1 - 1;
  q = 1 - citePp[0] - 1;
  m = citeP[0] - 1 - 1;
  m = 1 - citeP[0] - 1;
  m = citePp[0][0] - 1 - 1;
  m = (*citePp)[0] - 1 - 1;
  m = citeP[0] - 1;
  m = 1 - citeP[0];
  m = citePp[0][0] - 1;
  m = *citePp[0] - 1;
  m = *citePp[0] + 1 - 1;
  m = 1 - *citePp[0] + 1;
  m = *(citePp)[0] + 1 - 1;
  m = 1 - *(citePp)[0] + 1;
  m = *(*citePp)[0] + 1 - 1;
  m = 1 - *(*citePp)[0] + 1;
  m = 1 - (*citePp)[0];
  citeP[0] += 1;
  citePp[0][0] += 1;
  (*citePp)[0] += 1;
  m = 1 + citeP[0] + 1;
  m = 1 + citePp[0][0] + 1;
  m = 1 + citeP[0];
  m = 1 + citePp[0][0];
  q = (1 + citePp[0]) + 1;
  m = (1 + citeP[0]) + 1;
  m = (1 + citePp[0][0]) + 1;
  q = *(citePp) + 1;
  q = (citePp[0]) + 1;
  q = (citePp[0] + 1) + 1;
  q = ((citePp[0] + 1)) + 1;
  m = (citeP[0] + 1) + 1;
  m = (citePp[0][0] + 1) + 1;
  q = ((citePp[0])) + 1;
  q = (((citePp[0]))) + 1;
  q = (citePp)[0] + 1;
  q = ((citePp)[0]) + 1;
  m = (citeP)[0] + 1;
  m = (citeP[0]) + 1;
  m = ((citeP[0])) + 1;
  m = (citePp[0][0]) + 1;
  m = ((citePp[0][0])) + 1;
  m = *(citeP) + 1;
  m = **(citePp) + 1;
  m = citeP[0] + 1;
  m = *citeP + 1;
  m = citePp[0][0] + 1;
  m = **citePp + 1;
  q = citeArr[0] + 1;
  q = citePp[n - 1] + 1;
  m = citeP[n - 1] + 1;
  m = citePp[n - 1][0] + 1;
  q = 1 + citePp[n - 1];
  m = 1 + citeP[n - 1];
  q = (1 + 1 + 1 + citePp[0]) + 1;
  m = (1 + 1 + 1 + citeP[0]) + 1;
  q = (1 + 1 + (citePp[0])) + 1;
  q = (1 + 1 + ((citePp[0]))) + 1;
  m = (1 + 1 + (citeP[0])) + 1;
  m = (1 + 1 + ((citeP[0]))) + 1;
  q = citeArr[n - 1] + 1;
  m = citeInts[n - 1] + 1;
  m = citeArr[0][0] + 1;
  m = citeInts[0] + 1;
  q = &citeInts[0] + 1;
  m = &citeInts[0] - 1;
  q = &citeInts[0] + 1 + 1;
  m = 1 - &citeInts[0] - 1;
  m = &&citeInts[0] + 1;
  m = m & citeInts[0] + 1;
  q = &(citeInts[0]) + 1;
  m = 1 - &(citeInts[0]) - 1;
  m = &&(citeInts[0]) + 1;
  m = m & (citeInts[0]) + 1;
  m = n * citePp + 1;
  m = !*citePp + 1;
  m = (*citePp[0] + 1) - 1;
  m = (*(*citePp)[0] + 1) - 1;
  m = (*citePp[0] + 1 + 1) - 1;
  m = ((*citePp[0] + 1)) - 1;
  m = (1 + *citePp[0] + 1) - 1;
  m = (1 + 1 + *citePp[0] + 1) - 1;
  m = (1 + 1 + 1 + *citePp[0] + 1) - 1;
  m = (1 + 1 + 1 + 1 + *citePp[0] + 1) - 1;
  m = (1 + 1 + 1 + 1 + 1 + *citePp[0] + 1) - 1;
  m = (*citePp[0] + 1 + 1 + 1 + 1 + 1) - 1;
  m = (*citePp[0] + 1 + 1 + 1 + 1 + 1 + 1) - 1;
  (void)q;
  (void)m;
}
void ptrTwo(void) {
  int *q;
  int m;
  q = deep[0][0] + 1;
  q = deep[0][0][0] + 1;
  q = (*deep)[0] + 1;
  q = 1 + (*deep)[0];
  m = (*deep)[0][0] + 1;
  m = 1 + (*deep)[0][0];
  m = (**deep)[0] + 1;
  m = 1 + (**deep)[0];
  q = *(deep)[0] + 1;
  q = 1 + *(deep)[0];
  q = *deep[0] + 1;
  q = 1 + *deep[0];
  m = *(deep)[0][0] + 1;
  m = 1 + *(deep)[0][0];
  m = *deep[0][0] + 1;
  m = 1 + *deep[0][0];
  m = **(deep)[0] + 1;
  m = 1 + **(deep)[0];
  m = **deep[0] + 1;
  m = 1 + **deep[0];
  q = *(*deeper)[0] + 1;
  q = 1 + *(*deeper)[0];
  m = *(*deep)[0] + 1;
  m = 1 + *(*deep)[0];
  m = *(*deeper)[0][0] + 1;
  m = 1 + *(*deeper)[0][0];
  q = ((*deep)[0]) + 1;
  q = 1 + ((*deep)[0]);
  m = 1 + ((*deep)[0][0]);
  q = (*deep)[0] + 1 + 1;
  (*deep)[0] += 1;
  *deep[0] += 1;
  *(deep)[0] += 1;
  *(deep)[0] -= 1;
  *(*deeper)[0] += 1;
  *(*deeper)[0] -= 1;
  *(*deep)[0] += 1;
  *(deep)[0][0] += 1;
  (*deep[0]) += 1;
  (*deep[0]) -= 1;
  (*(deep)[0]) += 1;
  (*(*deeper)[0]) += 1;
  (*deep[0][0]) += 1;
  (*(*deep)[0]) += 1;
  ((*deep[0])) += 1;
  ((*(deep)[0])) += 1;
  ((*(*deeper)[0])) += 1;
  ((*deep[0][0])) += 1;
  q = (*deep[0] + 1 - 1) + 1;
  q = (*deep[0] - 1 + 1) - 1;
  q = (*(deep)[0] + 1 - 1) + 1;
  q = (*(*deeper)[0] + 1 - 1) + 1;
  q = (1 - *deep[0] - 1) + 1;
  m = (*deep[0][0] + 1 - 1) + 1;
  q = (*deep[0] + 1 - 1 + 1 - 1) + 1;
  q = (*(deep)[0] + 1 - 1 + 1 - 1) + 1;
  q = (*(*deeper)[0] + 1 - 1 + 1 - 1) + 1;
  q = (1 - *deep[0] + 1 - 1) + 1;
  m = (*deep[0][0] + 1 - 1 + 1 - 1) + 1;
  q = (*deep[0] + 1 - 1 + 1 - 1 + 1) - 1;
  q = (*(deep)[0] + 1 - 1 + 1 - 1 + 1) - 1;
  q = (*(*deeper)[0] + 1 - 1 + 1 - 1 + 1) - 1;
  q = (1 - *deep[0] + 1 - 1 + 1) - 1;
  m = (*deep[0][0] + 1 - 1 + 1 - 1 + 1) - 1;
  q = (*deep[0] + 1 - 1 + 1 - 1 + 1 - 1) + 1;
  q = (*(deep)[0] + 1 - 1 + 1 - 1 + 1 - 1) + 1;
  q = (*(*deeper)[0] + 1 - 1 + 1 - 1 + 1 - 1) + 1;
  q = (1 - *deep[0] + 1 - 1 + 1 - 1) + 1;
  m = (*deep[0][0] + 1 - 1 + 1 - 1 + 1 - 1) + 1;
  q = (*deep)[0] - 1;
  q = 1 - (*deep)[0];
  q = (*deep)[0] - 1 - 1;
  q = (*deep)[0] + 1 - 1;
  q = (*deep)[0] - 1 + 1;
  m = (*deep)[0][0] + 1 - 1;
  q = 1 - (*deep)[0] - 1;
  q = *deep[0] - 1;
  q = *deep[0] + 1 - 1;
  q = *deep[0] - 1 + 1;
  q = 1 + *deep[0] - 1;
  q = 1 - *deep[0] + 1;
  q = *deep[0] - 1 - 1;
  q = 1 - *deep[0] - 1;
  q = *(deep)[0] + 1 - 1;
  q = *(deep)[0] - 1 + 1;
  q = 1 + *(deep)[0] - 1;
  q = 1 - *(deep)[0] + 1;
  q = *(deep)[0] - 1 - 1;
  q = 1 - *(deep)[0] - 1;
  m = *deep[0][0] + 1 - 1;
  m = **deep[0] + 1 - 1;
  m = *(deep)[0][0] + 1 - 1;
  m = **(deep)[0] + 1 - 1;
  q = *(*deeper)[0] + 1 - 1;
  q = *(*deeper)[0] - 1 + 1;
  q = 1 + *(*deeper)[0] - 1;
  q = 1 - *(*deeper)[0] + 1;
  q = *(*deeper)[0] - 1 - 1;
  q = 1 - *(*deeper)[0] - 1;
  m = *(*deep)[0] + 1 - 1;
  m = *(*deeper)[0][0] + 1 - 1;
  (*deep)[0][0] += 1;
  q = 1 + (*deep)[0] + 1;
  q = *deep[0] + 1 + 1;
  q = 1 + *deep[0] + 1;
  m = (*deep)[0][0] + 1 + 1;
  q = (*deep[0] + 1) - 1;
  q = (*deep[0] - 1) + 1;
  q = (1 + *deep[0]) - 1;
  q = (1 - *deep[0]) + 1;
  q = (*(deep)[0] + 1) - 1;
  q = (1 - *(deep)[0]) + 1;
  q = (*(*deeper)[0] + 1) - 1;
  q = (1 - *(*deeper)[0]) + 1;
  m = (*deep[0][0] + 1) - 1;
  m = (*(*deep)[0] + 1) - 1;
  q = (*deep[0] + 1 + 1) - 1;
  q = (*deep[0] + 1 + 1) + 1;
  q = (*(deep)[0] + 1 + 1) - 1;
  q = (*(*deeper)[0] + 1 + 1) - 1;
  q = (1 - *deep[0] + 1) - 1;
  q = ((*deep[0] + 1)) - 1;
  m = (*deep[0][0] + 1 + 1) - 1;
  q = (1 + *deep[0] + 1) - 1;
  q = (1 + *deep[0] - 1) + 1;
  q = (1 + *(deep)[0] + 1) - 1;
  q = (1 + *(*deeper)[0] + 1) - 1;
  m = (1 + *deep[0][0] + 1) - 1;
  m = (1 + *(*deep)[0] + 1) - 1;
  q = (1 + 1 + *deep[0] + 1) - 1;
  q = (1 + 1 + *(deep)[0] + 1) - 1;
  q = (1 + 1 + *(*deeper)[0] + 1) - 1;
  m = (1 + 1 + *deep[0][0] + 1) - 1;
  q = (1 + 1 + 1 + *deep[0] + 1) - 1;
  q = (1 + 1 + 1 + *(deep)[0] + 1) - 1;
  q = (1 + 1 + 1 + *(*deeper)[0] + 1) - 1;
  m = (1 + 1 + 1 + *deep[0][0] + 1) - 1;
  q = (1 + 1 + 1 + 1 + *deep[0] + 1) - 1;
  q = (1 + 1 + 1 + 1 + *(deep)[0] + 1) - 1;
  q = (1 + 1 + 1 + 1 + *(*deeper)[0] + 1) - 1;
  m = (1 + 1 + 1 + 1 + *deep[0][0] + 1) - 1;
  q = (1 + 1 + 1 + 1 + 1 + *deep[0] + 1) - 1;
  q = (1 + 1 + 1 + 1 + 1 + *(deep)[0] + 1) - 1;
  q = (1 + 1 + 1 + 1 + 1 + *(*deeper)[0] + 1) - 1;
  m = (1 + 1 + 1 + 1 + 1 + *deep[0][0] + 1) - 1;
  q = (*deep[0] + 1 + 1 + 1 + 1 + 1) - 1;
  q = (*(deep)[0] + 1 + 1 + 1 + 1 + 1) - 1;
  q = (*(*deeper)[0] + 1 + 1 + 1 + 1 + 1) - 1;
  m = (*deep[0][0] + 1 + 1 + 1 + 1 + 1) - 1;
  q = (*deep[0] + 1 + 1 + 1 + 1 + 1 + 1) - 1;
  q = (*(deep)[0] + 1 + 1 + 1 + 1 + 1 + 1) - 1;
  q = (*(*deeper)[0] + 1 + 1 + 1 + 1 + 1 + 1) - 1;
  m = (*deep[0][0] + 1 + 1 + 1 + 1 + 1 + 1) - 1;
  (void)q;
  (void)m;
}
void ptrToArr(void) {
  int (*citePa)[4];
  int citeAa[2][4];
  int (*citePa2)[3][4];
  int cite3[2][3][4];
  int (*citePa3)[2][3][4];
  int cite4[2][3][4][5];
  int (*citePa4)[2][3][4][5];
  int cite5[2][3][4][5][6];
  int (*citePa5)[2][3][4][5][6];
  int cite6[2][3][4][5][6][7];
  int *q;
  int m;
  q = citePa[0] + 1;
  m = citePa[0][0] + 1;
  q = citeAa[0] + 1;
  m = citeAa[0][0] + 1;
  q = citePa2[0][0] + 1;
  q = cite3[0][0] + 1;
  m = citePa2[0][0][0] + 1;
  m = cite3[0][0][0] + 1;
  q = citePa3[0][0][0] + 1;
  q = cite4[0][0][0] + 1;
  m = citePa3[0][0][0][0] + 1;
  m = cite4[0][0][0][0] + 1;
  q = citePa4[0][0][0][0] + 1;
  q = cite5[0][0][0][0] + 1;
  m = citePa4[0][0][0][0][0] + 1;
  m = cite5[0][0][0][0][0] + 1;
  q = citePa5[0][0][0][0][0] + 1;
  q = cite6[0][0][0][0][0] + 1;
  q = 1 + citePa5[0][0][0][0][0];
  q = 1 + cite6[0][0][0][0][0];
  m = citePa5[0][0][0][0][0][0] + 1;
  m = cite6[0][0][0][0][0][0] + 1;
  m = 1 + citePa5[0][0][0][0][0][0];
  m = 1 + cite6[0][0][0][0][0][0];
  (void)q;
  (void)m;
}
struct CiteIn {
  int citeInN;
};
struct CiteBox {
  int *citeMp;
  int citeMn;
  int citeMb[4];
  struct CiteIn citeIn;
  struct CiteIn citeIns[2];
  int *citeMa[4];
  int **citeMpp;
};
void memberPtr(struct CiteBox *citeBox, struct CiteBox citeObj) {
  int *q;
  int m;
  q = citeBox->citeMp + 1;
  q = citeObj.citeMp + 1;
  q = 1 + citeBox->citeMp;
  q = 1 + citeObj.citeMp;
  m = citeBox->citeMn + 1;
  m = citeObj.citeMn + 1;
  m = 1 + citeBox->citeMn;
  m = 1 + citeObj.citeMn;
  q = citeBox->citeMa[0] + 1;
  q = citeObj.citeMa[0] + 1;
  m = citeBox->citeMa[0][0] + 1;
  q = 1 + citeBox->citeMa[0];
  m = 1 + citeBox->citeMa[0][0];
  q = citeBox->citeMpp[0] + 1;
  m = citeBox->citeMpp[0][0] + 1;
  m = citeBox->citeMp[0] + 1;
  struct CiteBox citeRow[2];
  struct CiteBox *citeRowP;
  citeRowP = citeBox;
  q = &citeRow[0] + 1;
  m = citeRow[0] + 1;
  q = 1 + citeRow[0].citeMp;
  q = citeRow[0].citeMp + 1;
  m = 1 + citeRow[0].citeMn;
  m = citeRow[0].citeMn + 1;
  q = 1 + citeRowP[0].citeMp;
  q = citeRowP[0].citeMp + 1;
  m = 1 + citeRowP[0].citeMn;
  m = citeRowP[0].citeMn + 1;
  q = 1 + citeRow[0].citeMa[0];
  m = 1 + citeRow[0].citeMa[0][0];
  q = (citeBox->citeMp) + 1;
  q = (citeObj.citeMp) + 1;
  q = 1 + (citeBox->citeMp);
  q = 1 + (citeObj.citeMp);
  q = (citeRow[0].citeMp) + 1;
  q = 1 + (citeRow[0].citeMp);
  q = ((citeBox->citeMp)) + 1;
  q = (citeBox->citeMa[0]) + 1;
  m = (citeBox->citeMn) + 1;
  m = (citeObj.citeMn) + 1;
  m = 1 + (citeBox->citeMn);
  m = 1 + (citeObj.citeMn);
  m = (citeRow[0].citeMn) + 1;
  m = 1 + (citeRow[0].citeMn);
  m = ((citeBox->citeMn)) + 1;
  m = (citeBox->citeMa[0][0]) + 1;
  q = (citeBox->citeMp + 1) + 1;
  q = (1 + citeBox->citeMp) + 1;
  q = (citeObj.citeMp + 1) + 1;
  q = (citeBox->citeMp + 1 + 1) + 1;
  q = citeBox->citeMp + 1 + 1 + 1;
  m = (citeBox->citeMn + 1) + 1;
  m = (1 + citeBox->citeMn) + 1;
  m = (citeObj.citeMn + 1) + 1;
  m = (citeBox->citeMn + 1 + 1) + 1;
  m = citeBox->citeMn + 1 + 1 + 1;
  citeBox->citeMp += 1;
  citeObj.citeMp += 1;
  citeBox->citeMn += 1;
  citeObj.citeMn += 1;
  citeBox->citeMa[0] += 1;
  citeBox->citeMa[0][0] += 1;
  citeBox->citeMp -= 1;
  citeBox->citeMn -= 1;
  int citeAn;
  int *citeAp;
  citeAp = q;
  q = 1 + &citeAn;
  q = 1 + &citeAp;
  q = 1 + &citeObj.citeMn + 1;
  q = 1 + &citeBox->citeMn + 1;
  q = 1 + &citeObj.citeMa[0];
  citeAp += &citeAn;
  m = 1 - &citeAn;
  m = 1 + &&citeAn;
  q = &citeObj.citeMn + 1;
  q = &citeBox->citeMn + 1;
  m = m & citeObj.citeMn + 1;
  q = &citeRow[0].citeMn + 1;
  q = &citeRowP[0].citeMn + 1;
  struct CiteBox citeGrid[2][2];
  q = &citeGrid[0][0] + 1;
  m = citeGrid[0][0] + 1;
  q = &citeGrid[0][0].citeMn + 1;
  m = citeGrid[0][0].citeMn + 1;
  m = m & citeGrid[0][0].citeMn + 1;
  m = m & citeRow[0].citeMn + 1;
  q = &(citeAn) + 1;
  q = 1 + &(citeAn);
  q = &(citeObj.citeMn) + 1;
  q = 1 + &(citeObj.citeMn) + 1;
  q = &(citeBox->citeMn) + 1;
  q = 1 + &(citeBox->citeMn) + 1;
  q = &(citeRow[0].citeMn) + 1;
  q = &((citeObj.citeMn)) + 1;
  m = m & (citeObj.citeMn) + 1;
  m = 1 - &(citeAn);
  m = 1 - &citeObj.citeMn;
  m = 1 - &citeBox->citeMn;
  m = 1 - &(citeObj.citeMn);
  m = &citeObj.citeMn - 1;
  m = &citeBox->citeMn - 1;
  m = &(citeObj.citeMn) - 1;
  m = (&(citeObj.citeMn)) - 1;
  m = &citeRow[0].citeMn - 1;
  m = m - &citeAn;
  m -= &citeAn;
  m -= &citeObj.citeMn;
  m -= &citeBox->citeMn;
  m -= &citeRow[0].citeMn;
  m -= &citeGrid[0][0].citeMn;
  m -= &(citeAn);
  m -= &(citeObj.citeMn);
  m -= &(citeBox->citeMn);
  m -= (&citeAn);
  m -= (&citeObj.citeMn);
  m -= (&(citeAn));
  m -= &&citeAn;
  m -= (citeAn);
  m = 1 - &citeAn - 1;
  m = &citeAn - 1 - 1;
  m = 1 - &(citeAn) - 1 - 1;
  m = m & (citeAn) + 1;
  m = 1 - &citeObj.citeMn - 1;
  m = &citeObj.citeMn - 1 - 1;
  m = 1 - &(citeObj.citeMn) - 1 - 1;
  m = citeObj.citeMb[0] + 1;
  m = citeBox->citeMb[0] + 1;
  q = &citeObj.citeMb[0] + 1;
  q = &(citeObj.citeMb[0]) + 1;
  q = &(citeBox->citeMb[0]) + 1;
  m = 1 - &(citeObj.citeMb[0]) - 1;
  q = 1 + &(citeObj.citeMb[0]) + 1;
  q = &(citeObj.citeMb[0][0][0][0][0]) + 1;
  m = &(citeObj.citeMb[0][0][0][0][0][0]) + 1;
  m = &&(citeObj.citeMb[0]) + 1;
  m = m & (citeObj.citeMb[0]) + 1;
  m = citeObj.citeIn.citeInN + 1;
  m = citeBox->citeIn.citeInN + 1;
  q = &citeObj.citeIn.citeInN + 1;
  q = &citeBox->citeIn.citeInN + 1;
  m = 1 - &citeObj.citeIn.citeInN - 1;
  q = &(citeObj.citeIn.citeInN) + 1;
  q = &(citeBox->citeIn.citeInN) + 1;
  m = 1 - &(citeObj.citeIn.citeInN) - 1;
  m = &citeObj.citeIn.citeInN.citeInN + 1;
  m = &(citeObj.citeIn.citeInN.citeInN) + 1;
  m = &&citeObj.citeIn.citeInN + 1;
  m = m & citeObj.citeIn.citeInN + 1;
  m = m & (citeObj.citeIn.citeInN) + 1;
  m = citeObj.citeIns[0].citeInN + 1;
  q = &citeObj.citeIns[0].citeInN + 1;
  q = &citeBox->citeIns[0].citeInN + 1;
  q = &(citeObj.citeIns[0].citeInN) + 1;
  m = m & citeObj.citeIns[0].citeInN + 1;
  m = 1 - &citeBox->citeMn - 1;
  m = 1 - &&citeAn - 1;
  m = &&citeAn - 1 - 1;
  m = &(citeAn) - 1 - 1;
  m = (&citeAn) - 1 - 1;
  m = (&citeObj.citeMn) - 1 - 1;
  m = &(citeObj.citeMn) - 1 - 1;
  m = (citeAn) - 1 - 1;
  m = &citeAn - 1 - 1 - 1 - 1 - 1;
  m = &citeAn - 1 - 1 - 1 - 1 - 1 - 1;
  m = (&citeAn) - 1 - 1 - 1 - 1 - 1;
  m = (&citeAn) - 1 - 1 - 1 - 1 - 1 - 1;
  m = (&citeObj.citeMn) - 1 - 1 - 1 - 1 - 1;
  m = (&citeObj.citeMn) - 1 - 1 - 1 - 1 - 1 - 1;
  m = &citeObj.citeMn - 1 - 1 - 1 - 1 - 1;
  m = &(citeAn) - 1 - 1 - 1 - 1 - 1;
  m = &(citeObj.citeMn) - 1 - 1 - 1 - 1 - 1;
  m = &&citeAn - 1 - 1 - 1 - 1 - 1;
  m = 1 - &citeAn - 1 - 1 - 1 - 1;
  m = 1 - &citeAn - 1 - 1 - 1 - 1 - 1;
  m = 1 - &citeAn - 1 - 1 - 1 - 1 - 1 - 1;
  m = 1 - &citeObj.citeMn - 1 - 1 - 1 - 1 - 1 - 1;
  m = 1 - &&citeAn - 1 - 1 - 1 - 1 - 1;
  m = 1 - 1 - &citeAn - 1 - 1 - 1 - 1 - 1;
  m = 1 - 1 - &citeAn - 1 - 1 - 1 - 1 - 1 - 1;
  m = 1 - 1 - &citeObj.citeMn - 1 - 1 - 1 - 1 - 1 - 1;
  m = 1 - 1 - &&citeAn - 1 - 1 - 1 - 1 - 1;
  m = 1 - &&citeAn;
  m = &citeAn - q;
  m = m & citeObj.citeMn - 1;
  m = citeAn++ & citeObj.citeMn + 1;
  q = (&citeObj.citeMn) + 1;
  q = 1 + (&citeObj.citeMn);
  q = (&citeBox->citeMn) + 1;
  q = 1 + (&citeBox->citeMn);
  q = ((&citeObj.citeMn)) + 1;
  q = (&citeRow[0].citeMn) + 1;
  q = 1 + (&citeRow[0].citeMn);
  q = (&citeGrid[0][0].citeMn) + 1;
  m = (m & citeObj.citeMn) + 1;
  q = (&(citeObj.citeMn)) + 1;
  q = 1 + (&(citeObj.citeMn));
  q = (&(citeBox->citeMn)) + 1;
  q = (&(citeAn)) + 1;
  q = 1 + (&(citeAn));
  q = (&(citeRow[0].citeMn)) + 1;
  m = (m & (citeObj.citeMn)) + 1;
  m = (&&citeAn) + 1;
  q = &citeAn + 1;
  q = &citeAn + 1 + 1;
  q = &citeAn + 1 - 1;
  q = &citeAn - 1 + 1;
  q = 1 + &citeAn + 1;
  q = 1 + &citeAn - 1;
  q = (&citeAn) + 1 + 1;
  q = &(citeAn) + 1 + 1;
  q = &citeObj.citeMn + 1 + 1;
  q = &&citeAn + 1;
  q = m + &citeAn;
  m += &citeAn;
  m += &citeObj.citeMn;
  m += &citeBox->citeMn;
  m += &citeRow[0].citeMn;
  m += &citeGrid[0][0].citeMn;
  m += &(citeAn);
  m += &(citeObj.citeMn);
  m += &(citeBox->citeMn);
  m += (&citeAn);
  m += (&citeObj.citeMn);
  m += (&(citeAn));
  m += &&citeAn;
  m += (citeAn);
  m += &citeAn + 1;
  m += &citeAn - 1;
  m += &citeObj.citeMn + 1;
  m += &citeObj.citeMn - 1;
  m += &citeBox->citeMn + 1;
  m += &(citeAn) + 1;
  m += (&citeAn) + 1;
  m += 1 + &citeAn;
  m += 1 - &citeAn;
  m += &&citeAn + 1;
  m += (citeAn) + 1;
  m -= &citeAn + 1;
  m -= &citeAn - 1;
  m -= &citeObj.citeMn + 1;
  m -= &citeObj.citeMn - 1;
  m -= &citeBox->citeMn + 1;
  m -= &(citeAn) + 1;
  m -= (&citeAn) + 1;
  m -= 1 + &citeAn;
  m -= 1 - &citeAn;
  m -= &&citeAn + 1;
  m -= (citeAn) + 1;
  q = (1 + &citeAn) + 1;
  q = (1 + &citeAn) - 1;
  q = (&citeAn + 1) + 1;
  q = (&citeAn - 1) + 1;
  q = (1 - &citeAn) + 1;
  q = (1 - &citeAn) - 1;
  q = (&citeObj.citeMn + 1) + 1;
  q = (1 + &citeObj.citeMn) + 1;
  q = (1 - &citeObj.citeMn) + 1;
  q = (&&citeAn + 1) + 1;
  q = (citeAn + 1) + 1;
  m += (1 + &citeAn);
  m += (&citeAn + 1);
  m += (1 - &citeAn);
  m += (&&citeAn + 1);
  q = &citeBox->citeMn + 1 + 1;
  q = &citeRow[0].citeMn + 1 + 1;
  m = &citeObj.citeMn - 1 - 1 - 1 - 1 - 1 - 1;
  m = citeObj.citeMn + 1 + 1;
  (void)q;
  (void)m;
}
void knownZero(void) {
  int z;
  int n;
  int a;
  int big;
  int s;
  z = 0;
  n = 1;
  a = z;
  n = n / z;
  n = n % a;
  big = 64;
  s = 1;
  s = s << big;
  (void)n;
  (void)s;
}
void folded(void) {
  int n;
  int x;
  int s;
  int c;
  n = 1;
  n = n - 1;
  x = 1;
  x = x / n;
  c = 60;
  c = c + 4;
  s = 1;
  s = s << c;
  (void)x;
  (void)s;
}
void knownCtrl(void) {
  int n;
  n = 0;
  if (n) {
    n = 1;
  }
}
void knownAdd(void) {
  int n;
  n = 1;
  if ((n + 1)) {
    n = 0;
  }
}
void knownMul(void) {
  int z;
  int n;
  z = 2;
  z = z * 3;
  if ((z * 1)) {
    z = 0;
  }
  z = 0;
  z = z * 4;
  n = 1 / z;
  n = 8;
  n = n / 2;
  n = n % 3;
  if (n) {
    n = 0;
  }
}
void knownTilde(int m) {
  int n;
  int z;
  int x;
  int a;
  int b;
  n = 1;
  if ((~n)) {
    n = 0;
  }
  if (~m) {
    n = 2;
  }
  z = ~0;
  n = z + 1;
  x = 1 / n;
  z = ~1;
  if (z) {
    z = 0;
  }
  a = 1;
  b = 2;
  n = ~(a + b);
  n = n + 4;
  x = 1 / n;
  a = 0;
  if ((~(a + 0))) {
    n = 0;
  }
  a = 0;
  n = ~~a;
  x = 1 / n;
  a = 1;
  n = ~~a;
  n = n - 1;
  x = 1 / n;
  a = 0;
  if ((~~a)) {
    n = 0;
  }
  (void)x;
}
void knownBang(int m) {
  int z;
  int n;
  int x;
  int a;
  int b;
  z = 0;
  if ((!z)) {
    z = 1;
  }
  z = 0;
  n = !z;
  n = n - 1;
  x = 1 / n;
  z = 0;
  n = !z;
  if (n) {
    n = 0;
  }
  if (!m) {
    n = 2;
  }
  a = 1;
  b = 2;
  n = !(a + b);
  x = 1 / n;
  a = 2;
  b = 2;
  n = !(a - b);
  n = n - 1;
  x = 1 / n;
  a = 3;
  if ((!(a - a))) {
    n = 0;
  }
  z = 0;
  n = !!z;
  x = 1 / n;
  z = 5;
  n = !!z;
  n = n - 1;
  x = 1 / n;
  z = 0;
  if ((!!z)) {
    n = 0;
  }
  (void)x;
}
void knownUpdate(void) {
  int n;
  int z;
  int big;
  n = 1;
  n += 1;
  if (n) {
    n = 0;
  }
  n = 1;
  n += 1 + 1;
  if (n) {
    n = 0;
  }
  n = 1;
  n++;
  if (n) {
    n = 0;
  }
  z = 0;
  n = 4;
  n /= z;
  if (n) {
    n = 0;
  }
  n = 1;
  n <<= 1;
  if (n) {
    n = 0;
  }
  big = 64;
  n = 1;
  n <<= big;
  if (n) {
    n = 0;
  }
}
void knownCompoundZero(int n) {
  int fresh;
  int z;
  n /= 0;
  fresh %= 0;
  z = 0;
  n /= z;
}
void knownIncKeep(void) {
  int b;
  int c;
  int x;
  b = 1;
  c = 0;
  b++ + c;
  x = 1 / c;
  b = 1;
  c = 0;
  b-- - c;
  x = 1 / c;
  (void)x;
}
void knownChain(void) {
  int n;
  int z;
  int x;
  n = 1;
  n = n + 1 + 1;
  if (n) {
    n = 0;
  }
  n = 1;
  if ((n + 1 + 1)) {
    n = 0;
  }
  n = 1;
  n = n + 1 + 1;
  n = n - 1 - 1;
  z = n - 1;
  x = 1 / z;
  n = 1;
  n = n + 1 - 1;
  n = n - 1;
  x = 1 / n;
  n = 2;
  n = n * 3 * 4;
  if (n) {
    n = 0;
  }
  n = 1;
  n = n | 2 | 4;
  if (n) {
    n = 0;
  }
  n = 1;
  n = n ^ 1 ^ 1;
  if (n) {
    n = 0;
  }
  z = 0;
  n = 8;
  x = n / 2 / z;
  if (x) {
    x = 0;
  }
  (void)x;
}
void knownCmpStore(void) {
  int a;
  int b;
  int n;
  int x;
  a = 1;
  b = 2;
  n = a < b;
  n = n - 1;
  x = 1 / n;
  n = a > b;
  x = 1 / n;
  n = a == b;
  x = 1 / n;
  n = a != b;
  n = n - 1;
  x = 1 / n;
  n = a <= b;
  n = n - 1;
  x = 1 / n;
  n = a >= b;
  x = 1 / n;
  if (a == b) {
    n = 0;
  }
  a = 1;
  b = 2;
  n = a < b + 1;
  n = n - 1;
  x = 1 / n;
  (void)x;
}
void knownCmpSum(void) {
  int a;
  int b;
  int c;
  int n;
  int x;
  a = 1;
  b = 2;
  c = 3;
  n = a + b < c;
  x = 1 / n;
  a = 5;
  b = 2;
  c = 1;
  n = a < b + c;
  x = 1 / n;
  a = 2;
  b = 3;
  c = 4;
  n = a * b == c + 2;
  n = n - 1;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 4;
  if (a + b < c) {
    n = 0;
  }
  n = 1;
  a = 1;
  b = 4;
  n = a << 1 < b;
  n = n - 1;
  x = 1 / n;
  if (a << 1 < b) {
    n = 0;
  }
  a = 1;
  b = 2;
  n = a < b & 1;
  n = n - 1;
  x = 1 / n;
  a = 4;
  b = 1;
  c = 2;
  n = a & b < c;
  x = 1 / n;
  a = 2;
  b = 2;
  c = 1;
  n = a == b & c;
  n = n - 1;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 2;
  n = a & b == c;
  n = n - 1;
  x = 1 / n;
  a = 1;
  b = 4;
  n = a << 1 < b & 1;
  n = n - 1;
  x = 1 / n;
  a = 0;
  b = 1;
  c = 2;
  n = a < b | c;
  n = n - 3;
  x = 1 / n;
  a = 1;
  b = 2;
  n = a < b ^ 1;
  x = 1 / n;
  a = 1;
  b = 2;
  if ((a < b & 1)) {
    n = 0;
  }
  a = 4;
  b = 1;
  c = 2;
  if ((a & b < c)) {
    n = 0;
  }
  c = 0;
  a = 4;
  b = 1;
  n = 1;
  n = a / c < b & 1;
  if (n) {
    n = 0;
  }
  a = 1;
  b = 2;
  c = 1;
  n = 1;
  n = a < b && c;
  if (n) {
    n = 0;
  }
  (void)x;
}
void knownAnd(int u) {
  int n;
  int m;
  n = 1;
  m = 0;
  if ((n && m)) {
    n = 0;
  }
  n = 1;
  m = 0;
  if (n || m) {
    n = 0;
  }
  n = 1;
  if (n && u) {
    n = 0;
  }
  n = 1;
  if (n && n++) {
    n = 0;
  }
  n = 1;
  m = 1;
  n = n && m;
  if (n) {
    n = 0;
  }
}
void knownDivChain(void) {
  int n;
  int z;
  int x;
  n = 8;
  n = n / 2 / 2;
  n = n - 1 - 1;
  x = 1 / n;
  n = 8;
  if ((n / 2 / 2)) {
    n = 0;
  }
  n = 7;
  n = n % 4 % 2;
  n = n - 1;
  x = 1 / n;
  z = 0;
  n = 8;
  x = n / 2 / z;
  if (x) {
    x = 0;
  }
  (void)x;
}
void knownAndStore(void) {
  int a;
  int b;
  int n;
  int x;
  a = 1;
  b = 0;
  n = a && b;
  x = 1 / n;
  n = a || b;
  n = n - 1;
  x = 1 / n;
  a = 0;
  b = 0;
  n = a || b || 1;
  n = n - 1;
  x = 1 / n;
  a = 1;
  b = 1;
  n = a && b && 0;
  x = 1 / n;
  n = a && b + 1;
  n = n - 1;
  x = 1 / n;
  a = 1;
  b = 1;
  if ((a && b && a)) {
    n = 0;
  }
  (void)x;
}
void knownShiftChain(void) {
  int n;
  int big;
  int x;
  n = 1;
  n = n << 1 << 2;
  n = n - 8;
  x = 1 / n;
  n = 16;
  n = n >> 1 >> 2;
  n = n - 2;
  x = 1 / n;
  n = 1;
  if ((n << 1 << 1)) {
    n = 0;
  }
  big = 64;
  n = 1;
  x = n << 1 << big;
  if (x) {
    x = 0;
  }
  (void)x;
}
void knownPrec(void) {
  int a;
  int b;
  int c;
  int d;
  int n;
  int x;
  a = 2;
  b = 3;
  c = 4;
  n = a + b * c;
  n = n - 14;
  x = 1 / n;
  n = a * b + c;
  n = n - 10;
  x = 1 / n;
  n = a - b * c;
  n = n + 10;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 3;
  n = a + -b * c;
  n = n + 5;
  x = 1 / n;
  a = 8;
  b = 2;
  c = 3;
  n = a / b + c;
  n = n - 7;
  x = 1 / n;
  a = 7;
  b = 4;
  c = 1;
  n = a % b + c;
  n = n - 4;
  x = 1 / n;
  a = 2;
  b = 3;
  c = 4;
  d = 5;
  n = a + b * c - d;
  n = n - 9;
  x = 1 / n;
  a = 8;
  b = 2;
  c = 3;
  n = a / b * c;
  n = n - 12;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 3;
  if ((a + b * c)) {
    n = 0;
  }
  n = 1;
  n = a + b << 1;
  if (n) {
    n = 0;
  }
  n = 1;
  n = a << 1 + b;
  if (n) {
    n = 0;
  }
  n = 1;
  n = a + b & c;
  if (n) {
    n = 0;
  }
  n = 1;
  n = a & 1 + c;
  if (n) {
    n = 0;
  }
  n = 1;
  n = a * (b + c);
  if (n) {
    n = 0;
  }
  n = 1;
  n += a * b;
  if (n) {
    n = 0;
  }
  c = 0;
  x = a + b / c;
  if (x) {
    x = 0;
  }
  c = 0;
  x = a / c + b;
  if (x) {
    x = 0;
  }
  if (a + b / c == 0) {
    x = 0;
  }
  (void)x;
}
void knownCond(int u) {
  int a;
  int b;
  int c;
  int n;
  int x;
  a = 1;
  b = 2;
  c = 3;
  n = a ? b : c;
  n = n - 2;
  x = 1 / n;
  a = 0;
  n = a ? b : c;
  n = n - 3;
  x = 1 / n;
  a = 1;
  b = 0;
  n = a ? b : c;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 3;
  if ((a ? b : c)) {
    n = 0;
  }
  a = 1;
  b = 2;
  c = 4;
  n = a ? b + 1 : c;
  n = n - 3;
  x = 1 / n;
  a = 0;
  b = 2;
  c = 4;
  n = a ? b : c + 1;
  n = n - 5;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 3;
  n = a + b ? c : 1;
  n = n - 3;
  x = 1 / n;
  a = 1;
  b = 2;
  n = a < b ? 3 : 4;
  n = n - 3;
  x = 1 / n;
  a = 0;
  b = 1;
  n = a && b ? 4 : 5;
  n = n - 5;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 4;
  if ((a ? b + 1 : c)) {
    n = 0;
  }
  c = 0;
  a = 1;
  b = 4;
  n = 1;
  n = a ? b / c : 1;
  if (n) {
    n = 0;
  }
  n = 1;
  n = u ? a : b;
  if (n) {
    n = 0;
  }
  a = 1;
  b = 0;
  c = 1;
  n = a ? b : c ? 2 : 3;
  x = 1 / n;
  a = 1;
  b = 1;
  c = 2;
  n = a ? b ? c : 3 : 4;
  n = n - 2;
  x = 1 / n;
  a = 1;
  b = 0;
  c = 1;
  if ((a ? b : c ? 2 : 3)) {
    n = 0;
  }
  (void)x;
}
void knownShiftSum(void) {
  int a;
  int b;
  int c;
  int n;
  int x;
  int big;
  a = 1;
  b = 2;
  n = a + b << 1;
  n = n - 6;
  x = 1 / n;
  a = 3;
  b = 1;
  n = a << b + 1;
  n = n - 12;
  x = 1 / n;
  a = 8;
  b = 1;
  n = a + b >> 1;
  n = n - 4;
  x = 1 / n;
  a = 1;
  b = 1;
  if ((a + b << 1)) {
    n = 0;
  }
  a = 3;
  b = 1;
  n = a << b & 1;
  x = 1 / n;
  a = 6;
  b = 1;
  n = a & 1 << b;
  n = n - 2;
  x = 1 / n;
  big = 64;
  a = 1;
  b = 0;
  x = a + b << big;
  if (x) {
    x = 0;
  }
  c = 0;
  a = 4;
  b = 1;
  x = a + b / c << 1;
  if (x) {
    x = 0;
  }
  (void)x;
}
void knownBitPrec(void) {
  int a;
  int b;
  int c;
  int n;
  int x;
  a = 1;
  b = 2;
  c = 1;
  n = a | b & c;
  n = n - 1;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 4;
  n = a ^ b & c;
  n = n - 1;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 4;
  n = a | b ^ c;
  n = n - 7;
  x = 1 / n;
  a = 3;
  b = 1;
  c = 4;
  n = a & b | c;
  n = n - 5;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 1;
  if ((a | b & c)) {
    n = 0;
  }
  a = 1;
  b = 2;
  c = 1;
  n = a + b | c;
  n = n - 3;
  x = 1 / n;
  a = 1;
  b = 3;
  n = a & b << 1;
  x = 1 / n;
  a = 1;
  b = 1;
  n = a | b << 1;
  n = n - 3;
  x = 1 / n;
  a = 1;
  b = 1;
  n = a ^ b << 1;
  n = n - 3;
  x = 1 / n;
  a = 3;
  b = 1;
  if ((a & b << 1)) {
    n = 0;
  }
  a = 1;
  b = 3;
  if ((a << 1 & b)) {
    n = 0;
  }
  a = 1;
  b = 2;
  c = 1;
  if ((a + b | c)) {
    n = 0;
  }
  c = 0;
  a = 4;
  b = 1;
  n = 1;
  n = a & b / c;
  if (n) {
    n = 0;
  }
  a = 1;
  b = 1;
  n = 1;
  n = a & 1 << b + 63;
  if (n) {
    n = 0;
  }
  a = 0;
  b = 2;
  c = 4;
  n = a && b | c;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 3;
  n = a < b && c;
  n = n - 1;
  x = 1 / n;
  a = 2;
  b = 1;
  n = a & 1 && b;
  x = 1 / n;
  a = 1;
  b = 1;
  n = a << 1 && b;
  n = n - 1;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 0;
  n = a + b && c;
  x = 1 / n;
  a = 0;
  b = 2;
  c = 4;
  n = a || b | c;
  n = n - 1;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 1;
  if (a < b && c) {
    n = 0;
  }
  a = 0;
  b = 2;
  c = 4;
  if (a && b | c) {
    n = 0;
  }
  c = 0;
  a = 4;
  b = 1;
  n = 1;
  n = a / c && b;
  if (n) {
    n = 0;
  }
  a = 0;
  b = 0;
  c = 1;
  n = a && b || c;
  n = n - 1;
  x = 1 / n;
  a = 1;
  b = 0;
  c = 0;
  n = a || b && c;
  n = n - 1;
  x = 1 / n;
  a = 0;
  b = 0;
  c = 1;
  if (a && b || c) {
    n = 0;
  }
  a = 1;
  b = 0;
  c = 0;
  if (a || b && c) {
    n = 0;
  }
  (void)x;
}
void knownShift(void) {
  int n;
  n = 1;
  n = n << 3;
  if (n) {
    n = 0;
  }
  n = 8;
  n = n >> 1;
  if ((n << 1)) {
    n = 0;
  }
  n = -1;
  n = n << 1;
  if (n) {
    n = 0;
  }
}
void knownBit(int m) {
  int n;
  n = 7;
  if ((n & 1)) {
    n = 0;
  }
  n = 1;
  n = n | 2;
  n = n ^ 1;
  if (n) {
    n = 0;
  }
  n = 1;
  if (n & m) {
    n = 4;
  }
}
void knownParen(void) {
  int n;
  int z;
  n = 1;
  n = (n + 1);
  z = (-n);
  if (z) {
    z = 0;
  }
}
void knownGroup(void) {
  int a;
  int b;
  int c;
  int n;
  int x;
  a = 1;
  b = 2;
  c = 3;
  n = (a + b) * c;
  n = n - 9;
  x = 1 / n;
  a = 2;
  b = 3;
  c = 4;
  n = a * (b + c);
  n = n - 14;
  x = 1 / n;
  a = 1;
  b = 1;
  n = (a << 1) + b;
  n = n - 3;
  x = 1 / n;
  a = 2;
  b = 3;
  c = 2;
  n = (a & b) == c;
  n = n - 1;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 3;
  if (((a + b) * c)) {
    n = 0;
  }
  c = 0;
  a = 1;
  b = 2;
  n = 1;
  n = (a + b) / c;
  if (n) {
    n = 0;
  }
  a = 4;
  b = 5;
  n = (a, b);
  n = n - 5;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 3;
  n = a + (b, c);
  n = n - 4;
  x = 1 / n;
  a = 1;
  b = 2;
  if ((a, b)) {
    n = 0;
  }
  (void)x;
}
void knownAssign(void) {
  int a;
  int b;
  int c;
  int n;
  int x;
  a = 1;
  b = 2;
  n = (a = 4) + b;
  n = n - 6;
  x = 1 / n;
  a = a - 4;
  x = 1 / a;
  a = 1;
  b = 3;
  n = a = b;
  n = n - 3;
  x = 1 / n;
  a = a - 3;
  x = 1 / a;
  a = 0;
  if ((a = 0)) {
    n = 0;
  }
  c = 0;
  a = 5;
  n = 5;
  n = a = 1 / c;
  if (n) {
    x = 0;
  }
  if (a) {
    x = 0;
  }
  a = 1;
  n = 0 ? (a = 0) : 1;
  n = n - 1;
  x = 1 / n;
  n = a - 1;
  x = 1 / n;
  a = 1;
  b = 0;
  c = 7;
  n = a ? b = 4 : c;
  n = n - 4;
  x = 1 / n;
  n = b;
  x = 1 / n;
  a = 0;
  b = 0;
  n = a ? b = 4 : 7;
  n = n - 7;
  x = 1 / n;
  n = b;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 3;
  n = a ? b, c : 0;
  n = n - 3;
  x = 1 / n;
  a = 1;
  b = 0;
  c = 7;
  if ((a ? b = 4 : c)) {
    n = 0;
  }
  (void)x;
}
void knownCompound(void) {
  int a;
  int b;
  int c;
  int n;
  int x;
  a = 2;
  b = 3;
  n = 10;
  n += a + b;
  n = n - 15;
  x = 1 / n;
  n = 10;
  n += a * b;
  n = n - 16;
  x = 1 / n;
  a = 4;
  b = 1;
  n = (a += b + 1);
  n = n - 6;
  x = 1 / n;
  a = a - 6;
  x = 1 / a;
  a = 2;
  n = 10;
  n += a += 1;
  n = n - 13;
  x = 1 / n;
  a = a - 3;
  x = 1 / a;
  n = 1;
  a = 2;
  n <<= a + 1;
  n = n - 8;
  x = 1 / n;
  n = 8;
  c = 0;
  n /= c + 0;
  if (n) {
    x = 0;
  }
  n = 1;
  a = 60;
  b = 4;
  n <<= a + b;
  if (n) {
    x = 0;
  }
  n = 3;
  if ((n += 0)) {
    n = 0;
  }
  (void)x;
}
void knownCmpChain(int u) {
  int a;
  int b;
  int c;
  int n;
  int x;
  a = 1;
  b = 3;
  c = 2;
  n = a < b < c;
  n = n - 1;
  x = 1 / n;
  a = 0;
  b = 0;
  c = 0;
  n = a == b == c;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 1;
  n = a < b == c;
  n = n - 1;
  x = 1 / n;
  a = 2;
  b = 3;
  c = 1;
  n = a == b < c;
  x = 1 / n;
  a = 1;
  b = 3;
  c = 2;
  if ((a < b < c)) {
    x = 0;
  }
  a = 0;
  b = 0;
  c = 0;
  if ((a == b == c)) {
    x = 0;
  }
  a = 1;
  b = 3;
  n = 1;
  n = a < b < u;
  if (n) {
    x = 0;
  }
  (void)x;
}
void knownCmpBit(int u) {
  int a;
  int b;
  int c;
  int d;
  int n;
  int x;
  a = 2;
  b = 1;
  d = 3;
  n = a < b & 1 < d;
  x = 1 / n;
  a = 1;
  b = 3;
  c = 2;
  n = a < b < c & 1;
  n = n - 1;
  x = 1 / n;
  a = 1;
  b = 2;
  d = 0;
  n = a == b & 1 == d;
  x = 1 / n;
  a = 2;
  b = 1;
  d = 3;
  if ((a < b & 1 < d)) {
    x = 0;
  }
  a = 2;
  b = 1;
  n = 1;
  n = a < b & 1 < u;
  if (n) {
    x = 0;
  }
  (void)x;
}
void knownCmpLogic(int u) {
  int a;
  int b;
  int c;
  int d;
  int n;
  int x;
  a = 1;
  b = 3;
  c = 2;
  d = 1;
  n = a < b < c && d;
  n = n - 1;
  x = 1 / n;
  a = 0;
  b = 3;
  c = 1;
  d = 2;
  n = a && b < c < d;
  x = 1 / n;
  a = 1;
  b = 3;
  c = 2;
  d = 0;
  n = a < b < c || d;
  n = n - 1;
  x = 1 / n;
  a = 0;
  b = 1;
  c = 0;
  d = 2;
  n = a || b < c < d;
  n = n - 1;
  x = 1 / n;
  a = 1;
  b = 3;
  c = 2;
  n = a < b < c ? 4 : 5;
  n = n - 4;
  x = 1 / n;
  a = 1;
  b = 3;
  c = 0;
  n = a < b < c ? 4 : 5;
  n = n - 5;
  x = 1 / n;
  a = 1;
  b = 3;
  c = 2;
  d = 1;
  if ((a < b < c && d)) {
    x = 0;
  }
  a = 1;
  b = 3;
  c = 2;
  if ((a < b < c ? 4 : 5)) {
    x = 0;
  }
  a = 1;
  b = 3;
  c = 2;
  n = 1;
  n = a < b < c && u;
  if (n) {
    x = 0;
  }
  (void)x;
}
void knownCmpTerm(int u) {
  int a;
  int b;
  int c;
  int d;
  int e;
  int n;
  int x;
  a = 1;
  b = 1;
  c = 1;
  d = 1;
  e = 2;
  n = a + b < c + d < e;
  n = n - 1;
  x = 1 / n;
  a = 1;
  b = 4;
  c = 0;
  n = a << 1 < b < c;
  x = 1 / n;
  a = 1;
  b = 3;
  c = 2;
  n = !(a < b < c);
  x = 1 / n;
  a = 1;
  b = 1;
  c = 1;
  d = 1;
  e = 2;
  if ((a + b < c + d < e)) {
    x = 0;
  }
  a = 1;
  b = 3;
  c = 2;
  if ((!(a < b < c))) {
    x = 0;
  }
  a = 1;
  b = 1;
  c = 1;
  d = 1;
  n = 1;
  n = a + b < c + d < u;
  if (n) {
    x = 0;
  }
  (void)x;
}
void knownAndAssign(void) {
  int a;
  int b;
  int n;
  int x;
  a = 1;
  b = 0;
  n = a && (b = 1);
  n = n - 1;
  x = 1 / n;
  b = b - 1;
  x = 1 / b;
  a = 0;
  b = 7;
  n = a || (b = 2);
  n = n - 1;
  x = 1 / n;
  b = b - 2;
  x = 1 / b;
  a = 1;
  b = 0;
  if ((a && (b = 3))) {
    x = 0;
  }
  a = 1;
  b = 0;
  n = 5;
  n = a && b = 1;
  if (n) {
    x = 0;
  }
  (void)x;
}
void knownCmpShift(int u) {
  int a;
  int b;
  int c;
  int n;
  int x;
  a = 1;
  b = 2;
  c = 1;
  n = a < b < c << 1;
  n = n - 1;
  x = 1 / n;
  a = 1;
  b = 3;
  c = 2;
  n = (a < b < c) << 1;
  n = n - 2;
  x = 1 / n;
  a = 1;
  b = 3;
  c = 2;
  n = 10;
  n += a < b < c;
  n = n - 11;
  x = 1 / n;
  a = 1;
  b = 2;
  c = 1;
  if ((a < b < c << 1)) {
    x = 0;
  }
  a = 1;
  b = 3;
  c = 2;
  if (((a < b < c) << 1)) {
    x = 0;
  }
  a = 1;
  b = 2;
  n = 1;
  n = a < b < u << 1;
  if (n) {
    x = 0;
  }
  (void)x;
}
void knownParenDiv(void) {
  int a;
  int b;
  int n;
  int x;
  int y;
  n = 0;
  x = 1;
  x = (1 / n);
  if (x) {
    x = 0;
  }
  n = 0;
  x = 1;
  x = 1 / (n);
  if (x) {
    x = 0;
  }
  n = 0;
  x = 1;
  x = 1 / ((n));
  if (x) {
    x = 0;
  }
  n = 0;
  x = 1;
  x = 1 / +n;
  if (x) {
    x = 0;
  }
  a = 1;
  b = -1;
  x = 1;
  x = 1 / (a + b);
  if (x) {
    x = 0;
  }
  n = 0;
  x = 1;
  x = 2 % (n);
  if (x) {
    x = 0;
  }
  n = 2;
  x = (8 / n);
  x = x - 4;
  y = 1 / x;
  a = 1;
  b = 1;
  x = 1 / (a + b);
  if (x) {
    x = 0;
  }
  n = 0;
  x = 1;
  x = sizeof(1 / n);
  if (x) {
    x = 0;
  }
  n = 0;
  if (1 / n) {
    x = 0;
  }
  (void)x;
  (void)y;
}
void knownDivTerm(void) {
  int a;
  int n;
  int x;
  int y;
  a = 0;
  x = 1;
  x = 1 / (a << 2);
  if (x) {
    x = 0;
  }
  a = 1;
  n = 0;
  x = 1;
  x = 1 / (a, n);
  if (x) {
    x = 0;
  }
  a = 1;
  x = 1;
  x = 1 / (a ? 0 : 1);
  if (x) {
    x = 0;
  }
  a = 0;
  x = 1 / (a ? 0 : 1);
  x = x - 1;
  y = 1 / x;
  (void)x;
  (void)y;
}
void knownShiftParen(void) {
  int big;
  int neg;
  int a;
  int n;
  int x;
  big = 64;
  neg = -1;
  n = 1;
  n = n << (big);
  if (n) {
    x = 0;
  }
  big = 64;
  n = 1;
  n = n << ((big));
  if (n) {
    x = 0;
  }
  big = 64;
  n = 1;
  n = n << +big;
  if (n) {
    x = 0;
  }
  big = 64;
  n = 1;
  x = 1;
  x = (n << big);
  if (x) {
    x = 0;
  }
  big = 64;
  n = 1;
  n <<= (big);
  if (n) {
    x = 0;
  }
  neg = -1;
  n = 1;
  n = n << (neg);
  if (n) {
    x = 0;
  }
  big = 64;
  n = 1;
  n = n << big + 0;
  if (n) {
    x = 0;
  }
  big = 64;
  n = 1;
  n = n << (big + 0);
  if (n) {
    x = 0;
  }
  a = 1;
  n = 1;
  n = n << (a);
  n = n - 2;
  x = 1 / n;
  n = 1;
  big = 64;
  if (n << (big)) {
    x = 0;
  }
  n = n << (64);
  n = n << ((64));
  n = n << (1);
  n = n << (64 + 0);
  n = n << (-1);
  n = n << (+64);
  n = n << (-(64));
  n = n << -(64);
  n = n << (+1);
  (void)x;
}
void knownNeg(int m) {
  int n;
  int z;
  n = 2;
  if ((-n)) {
    n = 1;
  }
  n = 2;
  z = -n;
  if (z) {
    z = 0;
  }
  if (-m) {
    n = 3;
  }
}
void nullCopy(void) {
  int *p;
  int *q;
  p = NULL;
  q = p;
  *q = 1;
}
void arrArith(void) {
  int arrBuf[4];
  int *q;
  q = arrBuf + 1;
  q = arrBuf[0] + 1;
  (void)q;
}
int sameDef(void) { return 0; }
int sameDef(void) { return 1; }
int realObj = 1;
int realObj = 2;
static int STATIC_OBJECT_NAMES_ARE_UNIQUE_AAA(void) { return 0; }
static int STATIC_OBJECT_NAMES_ARE_UNIQUE_BBB(void) { return 1; }
static int hiddenObj = 1;
static int hiddenObj = 2;
void wakeBare(void) {
  cnd_wait(0, 0);
}
void wakeLoop(int flag) {
  while (flag) {
    cnd_wait(0, 0);
    cnd_timedwait(0, 0, 0);
  }
}
void nullPlain(void) {
  int *p;
  p = 0;
  *p = 1;
}
void nullKept(void) {
  int *p;
  p = 0;
  p = p;
  *p = 1;
}
void nullIf(void) {
  int *p;
  p = 0;
  if (p) {
    *p = 1;
  }
}
void seqSelf(int a, int b) {
  (void)a;
  (void)b;
  int i = 0;
  i = i++;
}
void seqCall(void) {
  int i;
  seqSelf(i++, i);
}
void seqOk(void) {
  int i;
  seqSelf(i, i);
  i = i + 1;
}
void seqFor(void) {
  int i;
  int n;
  n = 1;
  for (i = 0; i < n; i++) {
    i = i + 1;
  }
}
void readPlain(void) {
  int i;
  int n;
  n = i;
}
void readKept(void) {
  int i;
  i = 1;
  int n;
  n = i;
}
void readIf(void) {
  int i;
  if (i) {
    i = 1;
  }
}
void readAddr(void) {
  int i;
  int *q;
  q = &i;
}
void readCopy(void) {
  int i;
  int n;
  int m;
  n = i;
  m = n;
}
void freePlain(void) {
  int *p;
  p = 0;
  free(p);
  *p = 1;
}
void freeCopy(void) {
  int *p;
  int *q;
  p = 0;
  free(p);
  q = p;
  *q = 1;
}
void freeKept(void) {
  int *p;
  p = 0;
  free(p);
  p = 0;
}
void initSide(void) {
  int i;
  i = 0;
  int bad[] = { i++, 0 };
  int kept[] = { 1, 2 };
}
int *escapes(void) {
  int x;
  return &x;
}
int *keeps(void) {
  static int x;
  return &x;
}
int *leakArg(int x) {
  return &x;
}
int *heldAddr(void) {
  int slot;
  int *slotP;
  int *slotQ;
  slotP = &slot;
  slotQ = slotP;
  return slotQ;
}
int *fieldOk(struct Box *obj) {
  return &obj->n;
}
int *fieldLocal(void) {
  struct Box box;
  return &box.n;
}
int *fieldMemSub(void) {
  struct Box box;
  return &box.n[0];
}
int *fieldMemSub2(void) {
  struct Box box;
  return &box.n.m[0];
}
int *fieldMemSubParen(void) {
  struct Box box;
  return &(box.n[0]);
}
int *fieldMemSub5(void) {
  struct Box box;
  return &box.n[0][1][2][3][4];
}
int *fieldMemSub6(void) {
  struct Box box;
  return &box.n[0][1][2][3][4][5];
}
int *fieldMemSubKept(void) {
  static struct Box box;
  return &box.n[0];
}
int *fieldMemSubArrow(struct Box *box) {
  return &box->n[0];
}
int *fieldMemSub3(void) {
  struct Box box;
  return &box.n.m.m[0];
}
int *fieldParamSub(struct Box box) {
  return &box.n[0];
}
int *heldMemSub(void) {
  struct Box box;
  int *p;
  p = &box.n[0];
  return p;
}
int *fieldSubMem(void) {
  struct Box box;
  return &box.n[0].m;
}
int *fieldSubMem2(void) {
  struct Box box;
  return &box.n.m[0].k;
}
int *fieldSubMemParen(void) {
  struct Box box;
  return &(box.n[0].m);
}
int *heldSubMem(void) {
  struct Box box;
  int *p;
  p = &box.n[0].m;
  return p;
}
int *fieldSubMemMore(void) {
  struct Box box;
  return &box.n[0].m.m;
}
int *fieldSubMemMoreParen(void) {
  struct Box box;
  return &(box.n[0].m.m);
}
int *heldSubMemMore(void) {
  struct Box box;
  int *p;
  p = &box.n[0].m.m;
  return p;
}
int *fieldSubMemMore3(void) {
  struct Box box;
  return &box.n[0].m.m.k;
}
int *fieldSubMemMoreKept(void) {
  static struct Box box;
  return &box.n[0].m.m;
}
int *fieldSubTail(void) {
  struct Box box;
  return &box.n[0].m[0];
}
int *fieldSubTail2(void) {
  struct Box box;
  return &box.n[0].m.m[0];
}
int *fieldSubTailParen(void) {
  struct Box box;
  return &(box.n[0].m[0]);
}
int *fieldSubTail5(void) {
  struct Box box;
  return &box.n[0].m[0][1][2][3][4];
}
int *fieldSubTail6(void) {
  struct Box box;
  return &box.n[0].m[0][1][2][3][4][5];
}
int *fieldSubTailMem(void) {
  struct Box box;
  return &box.n[0].m[0].k;
}
int *fieldSubTailMemParen(void) {
  struct Box box;
  return &(box.n[0].m[0].k);
}
int *heldSubTailMem(void) {
  struct Box box;
  int *p;
  p = &box.n[0].m[0].k;
  return p;
}
int *fieldSubTailMem2(void) {
  struct Box box;
  return &box.n[0].m[0].k.k;
}
int *fieldSubTailMem2Paren(void) {
  struct Box box;
  return &(box.n[0].m[0].k.k);
}
int *heldSubTailMem2(void) {
  struct Box box;
  int *p;
  p = &box.n[0].m[0].k.k;
  return p;
}
int *fieldSubTailMem3(void) {
  struct Box box;
  return &box.n[0].m[0].k.k.z;
}
int *fieldSubTailMem2Kept(void) {
  static struct Box box;
  return &box.n[0].m[0].k.k;
}
int *fieldSubTailMemKept(void) {
  static struct Box box;
  return &box.n[0].m[0].k;
}
int *fieldSubTailKept(void) {
  static struct Box box;
  return &box.n[0].m[0];
}
int *heldSubTail(void) {
  struct Box box;
  int *p;
  p = &box.n[0].m[0];
  return p;
}
int *fieldSubMemKept(void) {
  static struct Box box;
  return &box.n[0].m;
}
int *fieldParam(struct Box box) {
  return &box.n;
}
int *fieldParen(void) {
  struct Box box;
  return &(box.n);
}
int *fieldKept(void) {
  static struct Box box;
  return &box.n;
}
int *fieldElem(void) {
  int a[2];
  return &a[0];
}
int *fieldElemParen(void) {
  int a[2];
  return &(a[0]);
}
int *fieldElemIx(void) {
  int a[2];
  int i;
  i = 0;
  return &a[i];
}
int *fieldRow(void) {
  int row[2][3];
  return &row[0];
}
int *fieldPtrElem(void) {
  int x;
  int *p;
  p = &x;
  return &p[0];
}
int *fieldElemKept(void) {
  static int a[2];
  return &a[0];
}
int *fieldElemParam(int a[2]) {
  return &a[0];
}
int *fieldElemTwo(void) {
  int a[2][3];
  return &a[0][1];
}
int *fieldElem3(void) {
  int a[2][3][4];
  return &a[0][1][2];
}
int *fieldElem5(void) {
  int a[2][3][4][5][6];
  return &a[0][1][2][3][4];
}
int *fieldElem6(void) {
  int a[2][3][4][5][6][7];
  return &a[0][1][2][3][4][5];
}
int *heldElem2(void) {
  int a[2][3];
  int *p;
  p = &a[0][1];
  return p;
}
int *fieldElemMem(void) {
  struct Box a[2];
  return &a[0].n;
}
int *heldElemMem(void) {
  struct Box a[2];
  int *p;
  p = &a[0].n;
  return p;
}
int *fieldElemMem2(void) {
  struct Box a[2];
  return &a[0].n.m;
}
int *fieldElemMem2Paren(void) {
  struct Box a[2];
  return &(a[0].n.m);
}
int *heldElemMem2(void) {
  struct Box a[2];
  int *p;
  p = &a[0].n.m;
  return p;
}
int *fieldElemMem3(void) {
  struct Box a[2];
  return &a[0].n.m.m;
}
int *heldElemMem3(void) {
  struct Box a[2];
  int *p;
  p = &a[0].n.m.m;
  return p;
}
int *fieldElemMemKept(void) {
  static struct Box a[2];
  return &a[0].n.m;
}
int *heldElem(void) {
  int a[2];
  int *p;
  p = &a[0];
  return p;
}
int *heldElemCopy(void) {
  int a[2];
  int *p;
  int *q;
  p = &a[0];
  q = p;
  return q;
}
int *heldPtrElem(void) {
  int x;
  int *p;
  int *q;
  p = &x;
  q = &p[0];
  return q;
}
int *heldParen(void) {
  int x;
  int *p;
  p = &(x);
  return p;
}
int *heldParenWrap(void) {
  int x;
  int *p;
  p = (&x);
  return p;
}
int *heldParenMem(void) {
  struct Box box;
  int *p;
  p = &(box.n);
  return p;
}
int *heldParenElem(void) {
  int a[2];
  int *p;
  p = &(a[0]);
  return p;
}
int *heldParenCopy(void) {
  int x;
  int *p;
  int *q;
  p = &(x);
  q = p;
  return q;
}
int *heldCast(void) {
  int x;
  int *p;
  p = (int *)&x;
  return p;
}
int *heldCastElem(void) {
  int a[2];
  int *p;
  p = (int *)&a[0];
  return p;
}
int *heldCastInt(void) {
  int x;
  int *p;
  x = 0;
  p = (int)x;
  return p;
}
int *retCast(void) {
  int x;
  return (int *)&x;
}
int *retCastElem(void) {
  int a[2];
  return (int *)&a[0];
}
int *retCastMem(void) {
  struct Box box;
  return (int *)&box.n;
}
int *retCastInt(void) {
  int x;
  x = 0;
  return (int)x;
}
int *retCastArrow(struct Box *obj) {
  return (int *)&obj->n;
}
int *parenLocal(void) {
  int (x);
  return &x;
}
int *parenLocalWrap(void) {
  int ((x));
  return &x;
}
int *parenArray(void) {
  int (a)[2];
  return &a[0];
}
int *parenStar(void) {
  int (*p);
  return &p;
}
int *parenStarOut(void) {
  int *(p);
  return &p;
}
int *parenArrObj(void) {
  int (*p)[2];
  return &p;
}
int *parenArrElem(void) {
  int (*p)[2];
  return &p[0];
}
int *parenFunc(void) {
  int (f)(void);
  return &f;
}
int *parenParam(int (x)) {
  return &x;
}
int *parenParamWrap(int ((x))) {
  return &x;
}
int *parenParamStar(int (*p)) {
  return &p;
}
int *parenParamOut(int *(p)) {
  return &p;
}
int *parenParamArr(int (a)[2]) {
  return &a;
}
int *parenParamElem(int (a)[2]) {
  return &a[0];
}
int *parenParamFn(int (f)(void)) {
  return &f;
}
int *fpObj(void) {
  int (*p)(void);
  return &p;
}
int *fpObjWrap(void) {
  int (*(p))(void);
  return &p;
}
int *fpObjInner(void) {
  int (*p)(int x);
  return &x;
}
int *fpParam(int (*p)(void)) {
  return &p;
}
int *fpParamInner(int (*p)(int x)) {
  return &x;
}
int *parenInner(void) {
  int (a[2]);
  return &a[0];
}
int *parenInnerWrap(void) {
  int ((a[2]));
  return &a[0];
}
int *parenInnerStar(void) {
  int (*a[2]);
  return &a[0];
}
int *parenInnerParam(int (a[2])) {
  return &a;
}
int *parenInnerElem(int (a[2])) {
  return &a[0];
}
int *forObj(void) {
  for (int x = 0;;) {
    return &x;
  }
}
int *forParen(void) {
  for (int (x) = 0;;) {
    return &x;
  }
}
int *forArr(void) {
  for (int a[2] = {0};;) {
    return &a[0];
  }
}
int *forKept(void) {
  for (static int x = 0;;) {
    return &x;
  }
}
int *heldParenArrow(struct Box *obj) {
  int *p;
  p = &(obj->n);
  return p;
}
int *fieldTwo(void) {
  struct Box box;
  return &box.n.m;
}
int *fieldThree(void) {
  struct Box box;
  return &box.n.m.m;
}
int *fieldKeptTwo(void) {
  static struct Box box;
  return &box.n.m;
}
int *heldField(void) {
  struct Box box;
  int *p;
  p = &box.n;
  return p;
}
int *heldFieldCopy(void) {
  struct Box box;
  int *p;
  int *q;
  p = &box.n;
  q = p;
  return q;
}
int *heldArrow(struct Box *obj) {
  int *p;
  p = &obj->n;
  return p;
}
int *heldTwo(void) {
  struct Box box;
  int *p;
  p = &box.n.m;
  return p;
}
int *heldThree(void) {
  struct Box box;
  int *p;
  p = &box.n.m.m;
  return p;
}
void freeAddr(void) {
  int x;
  free(&x);
}
void freeHelper(void) {
  int buf;
  buf_free(&buf);
}
int bareReturn(void) {
  return;
}
char atNull(void) {
  return '\0';
}
int engine_exhaust_gas_temperature_raw(void) { return 0; }
int engine_exhaust_gas_temperature_scaled(void) { return 1; }
static int engine_exhaust_gas_temperature_local(void) { return 2; }
int Aa(void) { return 0; }
int aa(void) { return 1; }
void closePlain(void) {
  FILE *fp;
  FILE *q;
  FILE *r;
  int n;
  fp = 0;
  n = fclose(fp);
  q = fp;
  r = q;
}
void closeKept(void) {
  FILE *fp;
  int n;
  fp = 0;
  n = fclose(fp);
  fp = 0;
}
void envStale(void) {
  const char *p;
  const char *q;
  const char *r;
  p = getenv("A");
  getenv("B");
  q = p;
  r = q;
}
void envKept(void) {
  const char *p;
  p = getenv("A");
  p = getenv("B");
}
void envMutable(void) {
  char * const raw;
  char *copy;
  raw = getenv("A");
  copy = raw;
}
void envSigned(void) {
  signed char *envSig;
  signed char *envSigCopy;
  envSig = getenv("A");
  envSigCopy = envSig;
}
void envSigQuietFn(void) {
  const signed char *envSigQuiet;
  envSigQuiet = getenv("A");
}
void envUnsFn(void) {
  unsigned char *envUns;
  unsigned char *envUnsCopy;
  envUns = getenv("A");
  envUnsCopy = envUns;
}
void envUnsQuietFn(void) {
  const unsigned char *envUnsQuiet;
  envUnsQuiet = getenv("A");
}
void envTwoFn(void) {
  signed char **envTwo;
  envTwo = getenv("A");
}
void takesTwo(int a, int b) {
  (void)a;
  (void)b;
}
void takesNone(void) {
}
void takesVar(int a, ...) {
  (void)a;
}
void callArity(void) {
  takesTwo(1);
  takesTwo(1, 2);
  takesNone();
  takesNone(1);
  takesVar(1, 2);
}
void selfSet(void) {
  int a;
  a = 1;
  a = a;
}
void selfKept(void) {
  int a;
  a = 1;
  a = a + 1;
}
int desigOpen[] = { [0] = 1 };
int desigSized[2] = { [0] = 1 };
void nullPtr(void) {
  int *p;
  p = NULL;
  p = nullptr;
  if (p == NULL) {
    p = 0;
  }
}
void nullInt(void) {
  int n;
  n = 0;
  if (n == 0) {
    n = 1;
  }
}
char *nullCast(void) {
  return (char *)0;
}
void nullTypedef(void) {
  typedef int NullPlain;
  NullPlain nullTdPlain;
  nullTdPlain = 0;
  typedef int *NullPtrTd;
  NullPtrTd nullTdObj = 0;
  nullTdObj = 0;
  int nullTdKeep;
  nullTdKeep = nullTdObj == 0;
  nullTdKeep = 0 == nullTdObj;
  nullTdObj = NULL;
  nullTdObj = nullptr;
  typedef int **NullDeep;
  NullDeep nullTdDeep = 0;
  typedef NullPtrTd NullAlias;
  NullAlias nullTdAlias = 0;
  typedef void (*NullFnTd)(void);
  NullFnTd nullTdFn = 0;
  NullPtrTd *nullTdStar = 0;
  NullPtrTd nullTdCommaA, nullTdCommaB;
  nullTdCommaB = 0;
  NullPtrTd *nullLeadStar, nullAfterStar;
  nullLeadStar = 0;
  nullAfterStar = 0;
  NullPlain *nullPlainStar = 0;
  NullPtrTd nullCommaBase, *nullCommaStar;
  nullCommaStar = 0;
  NullPlain **nullTwoStar = 0;
  NullPtrTd (*nullParenStar) = 0;
  NullPtrTd *(nullParenName) = 0;
  NullPtrTd (nullParenBare) = 0;
  NullPtrTd ((*nullParenNest)) = 0;
  int *(nullIntStarName) = 0;
  NullPtrTd nullParenCommaA, (nullParenCommaB) = 0;
  NullPlain (nullPlainBare) = 0;
  int (nullIntBare) = 0;
  NullPtrTd (nullParenArr)[4];
  nullParenArr = 0;
  int commaIntA, *commaIntB;
  commaIntB = 0;
  int *commaKwLead, commaKwPlain;
  commaKwPlain = 0;
  unsigned commaKwUnsA, *commaKwUnsB = 0;
  const int commaKwConstA, *commaKwConstB = 0;
  NullFnTd *nullFnStar = 0;
  NullPtrTd const nullConstA, nullConstB;
  nullConstB = 0;
  NullPlain plainLead, plainAfter;
  plainAfter = 0;
  int *intLead, intAfter;
  intAfter = 0;
  {
    typedef int *NullBlock;
    NullBlock nullTdBlock = 0;
  }
  NullBlock nullTdGone = 0;
  (NullEarly)0;
  typedef int *NullEarly;
  LateStar *nullLate = 0;
  typedef int LateStar;
  (NullPtrTd)0;
  (const NullPtrTd)0;
  (NullAlias)0;
  (NullDeep)0;
  (NullPlain)0;
  (NullFnTd)0;
  ((NullPtrTd))0;
  ((const NullPtrTd))0;
  ((NullAlias))0;
  ((NullDeep))0;
  (((NullPtrTd)))0;
  ((NullPlain))0;
  ((NullFnTd))0;
  (nullTdObj) == 0;
  nullCall(nullTdObj) == 0;
  nullCall(nullTdObj) != 0;
  nullCall(nullTdPlain, nullTdObj) == 0;
  (nullCall)(nullTdObj) == 0;
  nullCall((nullTdObj)) == 0;
  sizeof(nullTdObj) == 0;
  0 == (nullTdObj);
  0 == (*nullTdObj);
  0 != ((nullTdObj));
  0 == *(nullTdObj);
  0 == *nullTdObj;
  0 == nullCall(nullTdObj);
  0 == nullCall(*nullTdObj);
  nullTdObj = (0);
  nullTdObj == (0);
  (0) == nullTdObj;
  (0) != nullTdObj;
  nullTdObj = ((0));
  (NullPtrTd)(0);
  (NullPtrTd)(1);
  (NullPtrTd)(0 + 0);
  nullTdObj = (1);
  nullTdObj = (0 + 0);
  nullCall(0) == nullTdObj;
}
void nullCommaParam(OneStar nullParA, nullParB) {
  (void)nullParA;
  nullParB = 0;
}
void nullCommaInt(int *nullIntLead, nullIntAfter) {
  (void)nullIntLead;
  nullIntAfter = 0;
}
void fnPtr(void) {
  void (*fp)(void);
  fp = (void (*)(void))0;
  (void)fp;
}
int fnTarget(void) {
  return 0;
}
void fnObj(void) {
  void *p;
  p = (void *)fnTarget;
}
void fnSize(void) {
  int n;
  n = (int)sizeof(void (*)(void));
}
void wideLit(void) {
  int n;
  n = strlen(L"hi");
  n = wcslen("hi");
  n = strlen("hi");
  n = wcslen(L"hi");
}
void tinyCopy(char *name) {
  char buf[4];
  char wide[8];
  strcpy(buf, "hello");
  strcpy(wide, "hi");
  strcpy(buf, name);
}
void again(void) {
  int x;
  int x;
  x = 1;
}
void againParen(void) {
  int againPlain;
  int (againPlain);
}
void listRepeat(void) {
  int listPlain, listPlain;
  int listFar, listNear, listFar;
  int listStar, *listStar;
  int *starBoth, *starBoth;
  int listBound, listBound[2];
  int arrBoth[2], arrBoth;
  int arrPair[2];
  int arrPair[2];
  int starArr, *starArr[2];
  int listFn, listFn(void);
  int (listBoth), (listBoth);
  int commaParen, (commaParen);
  int *(commaOut), *(commaOut);
  int (*commaStar), (*commaStar);
  int ((commaWrap)), ((commaWrap));
  int (commaArr)[2], (commaArr)[2];
  int (commaIn[2]), (commaIn[2]);
  int (commaFn)(void), (commaFn)(void);
}
void sameArgFn(int sameArg, int sameArg) {
  (void)sameArg;
}
void sameArgWrap(int ((sameArgW)), int ((sameArgW))) {
  (void)sameArgW;
}
void sameArgStar(int (*sameArgS), int (*sameArgS)) {
  (void)sameArgS;
}
void sameArgOut(int *(sameArgO), int *(sameArgO)) {
  (void)sameArgO;
}
void sameArgArr(int (sameArgA)[2], int (sameArgA)[2]) {
  (void)sameArgA;
}
void sameArgIn(int (sameArgI[2]), int (sameArgI[2])) {
  (void)sameArgI;
}
void sameArgMix(int sameArgM, int (sameArgM)) {
  (void)sameArgM;
}
void sameArgFp(int (*sameFp)(void), int (*sameFp)(void)) {
  (void)sameFp;
}
void sameArgProto(int sameArgP, int sameArgP);
void sameArgFnDecl(int (sameArgFnName)(void), int (sameArgFnName)(void)) {
  (void)sameArgFnName;
}
int (fileParenSame)(int fileParenA, int fileParenA);
void parenSame(void) {
  int (parenSameFn)(int parenSameA, int parenSameA);
  int (*parenSameFp)(int parenSameB, int parenSameB);
}
struct MemDup {
  int memA;
  int memA;
  int *memStar;
  int *memStar;
  int memArr[2];
  int memArr[2];
  int (memParen);
  int (memParen);
  int memList, memList;
  unsigned memBit:1;
  unsigned memBit:2;
  int memOk;
  int memOther;
  struct {
    int memNest;
  } memBox;
  int memNest;
  int (*memFp)(int memP, int memP);
};
struct MemDup memDupUse;
int listFile, listFile;
void againWrap(void) {
  int againWrapped;
  int ((againWrapped));
}
void againStar(void) {
  int againStarred;
  int (*againStarred);
}
void againOut(void) {
  int againOuter;
  int *(againOuter);
}
void againArr(void) {
  int againArray;
  int (againArray)[2];
}
void againFn(void) {
  int againFnName;
  int (againFnName)(void);
}
int againFile;
int (againFile);
int extParen = 1;
int (extParen) = 2;
int extWrap = 1;
int ((extWrap)) = 2;
int extStar = 1;
int (*extStar) = 2;
int extOut = 1;
int *(extOut) = 2;
int extArr[2] = {0};
int (extArr)[2] = {1};
int extIn[2] = {0};
int (extIn[2]) = {1};
int extFnPlain(void) { return 0; }
int (extFnPlain)(void) { return 1; }
int extFnWrap(void) { return 0; }
int ((extFnWrap))(void) { return 1; }
int extFnIn(void) { return 0; }
int (extFnIn(void)) { return 1; }
int extFnDeep(void) { return 0; }
int ((extFnDeep(void))) { return 1; }
static int (extKept) = 1;
int extKept = 2;
extern int (extExtern);
static int statParen = 1;
static int (statParen) = 2;
static int statWrap = 1;
static int ((statWrap)) = 2;
static int statStar = 1;
static int (*statStar) = 2;
static int statOut = 1;
static int *(statOut) = 2;
static int statArr[2] = {0};
static int (statArr)[2] = {1};
static int statIn[2] = {0};
static int (statIn[2]) = {1};
static int statTent;
static int (statTent);
static int statFn(void) { return 0; }
static int (statFn)(void) { return 1; }
static int statFnWrap(void) { return 0; }
static int ((statFnWrap))(void) { return 1; }
static int statFnIn(void) { return 0; }
static int (statFnIn(void)) { return 1; }
static int statFnDeep(void) { return 0; }
static int ((statFnDeep(void))) { return 1; }
void lateDecl(void) {
  n = 1;
  int n;
  n = 2;
}
void clash(int a);
void clash(int a, int b);
void clashOk(int a);
void clashOk(int b) {
  (void)b;
}
struct Dup {
  int n;
};
struct Dup {
  int n;
};
struct Dup dupUse;
void envWrite(void) {
  const char *p;
  const char *q;
  p = getenv("A");
  p[0] = 'x';
  *p = 'x';
  q = p;
  q[0] = 'y';
  *q = 'y';
}
struct EnvBox {
  char *p;
};
struct EnvBox envBoxUse;
void envMember(void) {
  struct EnvBox box;
  char *q;
  char *r;
  char *s;
  char *s2;
  char *s3;
  box.p = getenv("A");
  box.p[0] = 'x';
  *box.p = 'y';
  *(box.p) = 'q';
  (box.p)[0] = 'r';
  (*box.p) = 'i';
  ((box.p)[0]) = 't';
  (((box.p)[0])) = 'u';
  ((*box.p)) = 'j';
  ((box.p))[0] = 'a';
  *((box.p)) = 'b';
  q = box.p;
  q[0] = 'z';
  *q = 'z';
  s = (box.p);
  s[0] = 'm';
  *s = 'm';
  s2 = ((box.p));
  s2[0] = 'c';
  s3 = (*box.p);
  s3[0] = 'n';
  r = *box.p;
  r[0] = 'n';
  (box.p) = 0;
  (box.p)[0] = 'p';
  *(box.p) = 'p';
  (*box.p) = 'k';
  ((box.p)[0]) = 'f';
  (((box.p))) = getenv("D");
  (box.p)[0] = 'd';
  *(box.p) = 'd';
  ((box.p)) = getenv("C");
  (box.p)[0] = 'h';
  *(box.p) = 'h';
  box.p = 0;
  q = box.p;
  q[0] = 'w';
  *q = 'v';
  box.p[0] = 'w';
  *box.p = 'v';
  (box.p) = getenv("B");
  (box.p)[0] = 'g';
  *box.p = 'g';
  ((box.p)) = 0;
  (box.p)[0] = 'c';
}
void envArrow(void) {
  struct EnvBox box;
  struct EnvBox *bp;
  char *q;
  char *s;
  char *s2;
  bp = &box;
  bp->p = getenv("A");
  bp->p[0] = 'x';
  *bp->p = 'y';
  (bp->p)[0] = 'a';
  *(bp->p) = 'b';
  (*bp->p) = 'i';
  ((bp->p)[0]) = 't';
  (((bp->p)[0])) = 'u';
  ((*bp->p)) = 'j';
  ((bp->p))[0] = 'c';
  *((bp->p)) = 'd';
  q = bp->p;
  q[0] = 'q';
  *q = 'q';
  s = (bp->p);
  s[0] = 'm';
  *s = 'm';
  s2 = ((bp->p));
  s2[0] = 'e';
  (bp->p) = 0;
  (bp->p)[0] = 'p';
  *(bp->p) = 'p';
  (*bp->p) = 'k';
  ((bp->p)[0]) = 'f';
  bp = &box;
  bp->p[0] = 'z';
  q[0] = 'z';
  (((bp->p))) = getenv("F");
  (bp->p)[0] = 'd';
  ((bp->p)) = getenv("E");
  (bp->p)[0] = 'e';
  *bp->p = 'e';
  (bp->p) = getenv("B");
  (bp->p)[0] = 'g';
  *bp->p = 'g';
  ((bp->p)) = 0;
  (bp->p)[0] = 'c';
}
struct EnvIn {
  char *p;
};
struct EnvNest {
  struct EnvIn mid;
};
struct EnvDeep {
  struct EnvNest nest;
};
struct EnvIn envInUse;
struct EnvNest envNestUse;
struct EnvDeep envDeepUse;
void envNest(void) {
  struct EnvNest box;
  char *q;
  char *r;
  char *s;
  char *s2;
  box.mid.p = getenv("A");
  box.mid.p[0] = 'x';
  *box.mid.p = 'y';
  q = box.mid.p;
  q[0] = 'z';
  *q = 'z';
  (box.mid.p)[0] = 'p';
  *(box.mid.p) = 'p';
  s = (box.mid.p);
  s[0] = 's';
  *s = 's';
  (*box.mid.p) = 'k';
  ((box.mid.p)[0]) = 'f';
  ((box.mid.p))[0] = 'h';
  *((box.mid.p)) = 'h';
  ((*box.mid.p)) = 'h';
  (((box.mid.p)[0])) = 'h';
  s2 = ((box.mid.p));
  s2[0] = 'h';
  box.mid.p[0] = 'k';
  r = *box.mid.p;
  r[0] = 'n';
  box.mid = 0;
  box.mid.p[0] = 'm';
  *box.mid.p = 'm';
  (box.mid.p) = getenv("P");
  box.mid.p[0] = 'p';
  *box.mid.p = 'p';
  (box.mid) = 0;
  box.mid.p[0] = 'c';
  (((box.mid.p))) = getenv("D");
  box.mid.p[0] = 'd';
  ((box.mid.p)) = getenv("C");
  box.mid.p[0] = 'h';
  *(box.mid.p) = 'h';
  ((box.mid.p)) = 0;
  box.mid.p[0] = 'c';
}
void envNestArrow(void) {
  struct EnvNest box;
  struct EnvNest *np;
  char *q;
  np = &box;
  np->mid.p = getenv("A");
  np->mid.p[0] = 'x';
  *np->mid.p = 'y';
  q = np->mid.p;
  q[0] = 'z';
  *q = 'z';
  (np->mid.p)[0] = 'p';
  *(np->mid.p) = 'p';
  ((np->mid.p))[0] = 'h';
  np = &box;
  np->mid.p[0] = 'q';
  *np->mid.p = 'q';
}
void envNestDeep(void) {
  struct EnvDeep envDeepBox;
  char *q;
  envDeepBox.nest.mid.p = getenv("A");
  envDeepBox.nest.mid.p[0] = 'q';
  *envDeepBox.nest.mid.p = 'q';
  q = envDeepBox.nest.mid.p;
  q[0] = 'z';
  *q = 'z';
  (envDeepBox.nest.mid.p)[0] = 'p';
  ((envDeepBox.nest.mid.p))[0] = 'h';
  envDeepBox.nest = 0;
  envDeepBox.nest.mid.p[0] = 'm';
}
void envNestArrowDeep(void) {
  struct EnvDeep envDeepBox;
  struct EnvDeep *envDeepPtr;
  envDeepPtr = &envDeepBox;
  envDeepPtr->nest.mid.p = getenv("A");
  envDeepPtr->nest.mid.p[0] = 'x';
  *envDeepPtr->nest.mid.p = 'y';
}
struct EnvFar {
  struct EnvDeep far;
};
struct EnvFar envFarUse;
void envNestFar(void) {
  struct EnvFar envFarBox;
  envFarBox.far.nest.mid.p = getenv("A");
  envFarBox.far.nest.mid.p[0] = 'q';
  *envFarBox.far.nest.mid.p = 'q';
}
struct EnvHold {
  struct EnvIn mid[2];
};
struct EnvHold envHoldUse;
void envHoldIndex(void) {
  struct EnvHold box;
  char *q;
  int envIdx;
  box.mid[0].p = getenv("A");
  box.mid[0].p[0] = 'x';
  *box.mid[0].p = 'y';
  q = box.mid[0].p;
  q[0] = 'z';
  *q = 'z';
  (box.mid[0].p)[0] = 'p';
  ((box.mid[0].p))[0] = 'h';
  box.mid[1].p[0] = 'n';
  *box.mid[1].p = 'n';
  box.mid = 0;
  box.mid[0].p[0] = 'm';
  box.mid[0].p = getenv("A");
  box.mid[0].p[0] = 'w';
  box.mid[0].p = 0;
  box.mid[0].p[0] = 'w';
  envIdx = 1;
  box.mid[envIdx].p = getenv("B");
  box.mid[envIdx].p[0] = 'n';
  box.mid[0][1].p = getenv("T");
  box.mid[0][1].p[0] = 't';
}
void envHoldArrow(void) {
  struct EnvHold box;
  struct EnvHold *envHoldPtr;
  envHoldPtr = &box;
  envHoldPtr->mid[0].p = getenv("A");
  envHoldPtr->mid[0].p[0] = 'x';
  *envHoldPtr->mid[0].p = 'y';
  envHoldPtr->mid[1].p[0] = 'n';
}
void envHoldRow(void) {
  struct EnvNest row[2];
  char *q;
  row[0].mid.p = getenv("A");
  row[0].mid.p[0] = 'x';
  *row[0].mid.p = 'y';
  q = row[0].mid.p;
  q[0] = 'z';
  *q = 'z';
  row[1].mid.p[0] = 'n';
  *row[1].mid.p = 'n';
}
void envHoldPtrRow(void) {
  struct EnvNest row[2];
  struct EnvNest *envNestPtr;
  envNestPtr = row;
  envNestPtr[0].mid.p = getenv("A");
  envNestPtr[0].mid.p[0] = 'x';
  *envNestPtr[0].mid.p = 'y';
  envNestPtr[1].mid.p[0] = 'n';
}
void envParenHop(void) {
  struct EnvNest box;
  char *q;
  (box).mid.p = getenv("A");
  (box).mid.p[0] = 'x';
  *(box).mid.p = 'y';
  q = (box).mid.p;
  q[0] = 'z';
  *q = 'z';
  (box.mid).p[0] = 'p';
  *(box.mid).p = 'p';
  q = (box.mid).p;
  q[0] = 'q';
  *q = 'q';
  ((box)).mid.p[0] = 'c';
  *((box)).mid.p = 'c';
  sizeof(box).mid.p[0] = 's';
  (box).mid = 0;
  (box).mid.p[0] = 'm';
  *(box).mid.p = 'm';
  (box).mid.p = getenv("B");
  (box).mid.p[0] = 'b';
  (box) = 0;
  (box).mid.p[0] = 'e';
  *(box).mid.p = 'e';
}
void envParenHopArrow(void) {
  struct EnvNest box;
  struct EnvNest *np;
  char *q;
  np = &box;
  (np)->mid.p = getenv("A");
  (np)->mid.p[0] = 'x';
  *(np)->mid.p = 'y';
  q = (np)->mid.p;
  q[0] = 'z';
  *q = 'z';
  (np->mid).p[0] = 'p';
  *(np->mid).p = 'p';
  ((np))->mid.p[0] = 'c';
  np = &box;
  (np)->mid.p[0] = 'n';
}
void envParenSub(void) {
  struct EnvHold box;
  char *q;
  int envIdx;
  (box).mid[0].p = getenv("A");
  (box).mid[0].p[0] = 'x';
  *(box).mid[0].p = 'y';
  q = (box).mid[0].p;
  q[0] = 'z';
  *q = 'z';
  (box.mid[0]).p[0] = 'p';
  *(box.mid[0]).p = 'p';
  q = (box.mid[0]).p;
  q[0] = 'q';
  *q = 'q';
  (box).mid[1].p[0] = 'n';
  (box.mid[1]).p[0] = 'n';
  ((box.mid[0])).p[0] = 'c';
  sizeof(box).mid[0].p[0] = 's';
  (box).mid = 0;
  (box).mid[0].p[0] = 'm';
  (box.mid[0]).p[0] = 'm';
  (box).mid[0].p = getenv("B");
  (box).mid[0].p[0] = 'b';
  envIdx = 1;
  (box.mid[envIdx]).p = getenv("C");
  (box.mid[envIdx]).p[0] = 'n';
  (box.mid[0][1]).p = getenv("T");
  (box.mid[0][1]).p[0] = 't';
  (box) = 0;
  (box.mid[0]).p[0] = 'e';
}
void envParenSubRow(void) {
  struct EnvNest row[2];
  char *q;
  (row[0]).mid.p = getenv("A");
  (row[0]).mid.p[0] = 'x';
  *(row[0]).mid.p = 'y';
  q = (row[0]).mid.p;
  q[0] = 'z';
  *q = 'z';
  (row[1]).mid.p[0] = 'n';
  ((row[0])).mid.p[0] = 'c';
}
void envParenSubArrow(void) {
  struct EnvHold box;
  struct EnvHold *envHoldPtr;
  envHoldPtr = &box;
  (envHoldPtr)->mid[0].p = getenv("A");
  (envHoldPtr)->mid[0].p[0] = 'x';
  *(envHoldPtr)->mid[0].p = 'y';
  (envHoldPtr->mid[0]).p[0] = 'p';
  *(envHoldPtr->mid[0]).p = 'p';
  envHoldPtr->mid[1].p[0] = 'n';
  ((envHoldPtr->mid[0])).p[0] = 'c';
}
void envParenObjSub(void) {
  struct EnvNest row[2];
  char *q;
  int envIdx;
  (row)[0].mid.p = getenv("A");
  (row)[0].mid.p[0] = 'x';
  *(row)[0].mid.p = 'y';
  q = (row)[0].mid.p;
  q[0] = 'z';
  *q = 'z';
  (row)[1].mid.p[0] = 'n';
  ((row))[0].mid.p[0] = 'c';
  sizeof(row)[0].mid.p[0] = 's';
  envIdx = 1;
  (row)[envIdx].mid.p = getenv("B");
  (row)[envIdx].mid.p[0] = 'n';
}
void envParenObjSubPtr(void) {
  struct EnvNest row[2];
  struct EnvNest *envNestPtr;
  envNestPtr = row;
  (envNestPtr)[0].mid.p = getenv("A");
  (envNestPtr)[0].mid.p[0] = 'x';
  *(envNestPtr)[0].mid.p = 'y';
  (envNestPtr)[1].mid.p[0] = 'n';
  ((envNestPtr))[0].mid.p[0] = 'c';
}
void envParenMemSub(void) {
  struct EnvHold box;
  char *q;
  int envIdx;
  (box.mid)[0].p = getenv("A");
  (box.mid)[0].p[0] = 'x';
  *(box.mid)[0].p = 'y';
  q = (box.mid)[0].p;
  q[0] = 'z';
  *q = 'z';
  (box.mid)[1].p[0] = 'n';
  ((box.mid))[0].p[0] = 'c';
  sizeof(box.mid)[0].p[0] = 's';
  (box).mid = 0;
  (box.mid)[0].p[0] = 'm';
  (box.mid)[0].p = getenv("B");
  (box.mid)[0].p[0] = 'b';
  envIdx = 1;
  (box.mid)[envIdx].p = getenv("C");
  (box.mid)[envIdx].p[0] = 'n';
  (box) = 0;
  (box.mid)[0].p[0] = 'e';
}
void envParenMemSubArrow(void) {
  struct EnvHold box;
  struct EnvHold *envHoldPtr;
  char *q;
  envHoldPtr = &box;
  (envHoldPtr->mid)[0].p = getenv("A");
  (envHoldPtr->mid)[0].p[0] = 'x';
  *(envHoldPtr->mid)[0].p = 'y';
  q = (envHoldPtr->mid)[0].p;
  q[0] = 'z';
  *q = 'z';
  (envHoldPtr->mid)[1].p[0] = 'n';
  ((envHoldPtr->mid))[0].p[0] = 'c';
  envHoldPtr = &box;
  (envHoldPtr->mid)[0].p[0] = 'n';
}
void envParenDeep(void) {
  struct EnvDeep envDeepBox;
  char *q;
  (envDeepBox).nest.mid.p = getenv("A");
  (envDeepBox).nest.mid.p[0] = 'x';
  *(envDeepBox).nest.mid.p = 'y';
  q = (envDeepBox).nest.mid.p;
  q[0] = 'z';
  *q = 'z';
  (envDeepBox.nest).mid.p[0] = 'p';
  *(envDeepBox.nest).mid.p = 'p';
  q = (envDeepBox.nest).mid.p;
  q[0] = 'q';
  *q = 'q';
  (envDeepBox.nest.mid).p[0] = 'r';
  *(envDeepBox.nest.mid).p = 'r';
  ((envDeepBox)).nest.mid.p[0] = 'c';
  (envDeepBox).nest = 0;
  (envDeepBox).nest.mid.p[0] = 'm';
}
void envParenDeepArrow(void) {
  struct EnvDeep envDeepBox;
  struct EnvDeep *envDeepPtr;
  char *q;
  envDeepPtr = &envDeepBox;
  (envDeepPtr)->nest.mid.p = getenv("A");
  (envDeepPtr)->nest.mid.p[0] = 'x';
  *(envDeepPtr)->nest.mid.p = 'y';
  q = (envDeepPtr)->nest.mid.p;
  q[0] = 'z';
  *q = 'z';
  (envDeepPtr->nest).mid.p[0] = 'p';
  *(envDeepPtr->nest).mid.p = 'p';
  (envDeepPtr->nest.mid).p[0] = 'r';
  *(envDeepPtr->nest.mid).p = 'r';
  ((envDeepPtr))->nest.mid.p[0] = 'c';
  envDeepPtr = &envDeepBox;
  (envDeepPtr)->nest.mid.p[0] = 'n';
}
void envParenFar(void) {
  struct EnvFar envFarBox;
  (envFarBox).far.nest.mid.p = getenv("A");
  (envFarBox).far.nest.mid.p[0] = 'q';
  *(envFarBox).far.nest.mid.p = 'q';
}
struct EnvVia {
  struct EnvIn *to;
};
struct EnvVia envViaUse;
void envViaDot(void) {
  struct EnvVia box;
  char *q;
  box.to->p = getenv("A");
  box.to->p[0] = 'x';
  *box.to->p = 'y';
  q = box.to->p;
  q[0] = 'z';
  *q = 'z';
  (box.to)->p[0] = 'p';
  *(box.to)->p = 'p';
  q = (box.to)->p;
  q[0] = 'q';
  *q = 'q';
  (box).to->p[0] = 'r';
  *(box).to->p = 'r';
  ((box)).to->p[0] = 'c';
  sizeof(box).to->p[0] = 's';
  box.to = 0;
  box.to->p[0] = 'm';
  *box.to->p = 'm';
}
void envViaArrow(void) {
  struct EnvVia box;
  struct EnvVia *envViaPtr;
  char *q;
  envViaPtr = &box;
  envViaPtr->to->p = getenv("A");
  envViaPtr->to->p[0] = 'x';
  *envViaPtr->to->p = 'y';
  q = envViaPtr->to->p;
  q[0] = 'z';
  *q = 'z';
  (envViaPtr->to)->p[0] = 'p';
  *(envViaPtr->to)->p = 'p';
  ((envViaPtr))->to->p[0] = 'c';
  envViaPtr = &box;
  envViaPtr->to->p[0] = 'n';
}
struct EnvSpan {
  struct EnvNest *step;
};
struct EnvSpan envSpanUse;
void envSpanDot(void) {
  struct EnvSpan box;
  char *q;
  box.step->mid.p = getenv("A");
  box.step->mid.p[0] = 'x';
  *box.step->mid.p = 'y';
  q = box.step->mid.p;
  q[0] = 'z';
  *q = 'z';
  (box.step)->mid.p[0] = 'p';
  *(box.step)->mid.p = 'p';
  (box).step->mid.p[0] = 'r';
  ((box)).step->mid.p[0] = 'c';
  box.step = 0;
  box.step->mid.p[0] = 'm';
}
void envSpanArrow(void) {
  struct EnvSpan box;
  struct EnvSpan *envSpanPtr;
  envSpanPtr = &box;
  envSpanPtr->step->mid.p = getenv("A");
  envSpanPtr->step->mid.p[0] = 'x';
  *envSpanPtr->step->mid.p = 'y';
  (envSpanPtr->step)->mid.p[0] = 'p';
  envSpanPtr = &box;
  envSpanPtr->step->mid.p[0] = 'n';
}
void envSpanIndex(void) {
  struct EnvSpan box;
  char *q;
  int envIdx;
  box.step[0]->mid.p = getenv("A");
  box.step[0]->mid.p[0] = 'x';
  *box.step[0]->mid.p = 'y';
  q = box.step[0]->mid.p;
  q[0] = 'z';
  *q = 'z';
  (box.step)[0]->mid.p[0] = 'p';
  *(box.step)[0]->mid.p = 'p';
  (box.step[0])->mid.p[0] = 'r';
  *(box.step[0])->mid.p = 'r';
  box.step[1]->mid.p[0] = 'n';
  ((box.step))[0]->mid.p[0] = 'c';
  box.step = 0;
  box.step[0]->mid.p[0] = 'm';
  box.step[0]->mid.p = getenv("B");
  box.step[0]->mid.p[0] = 'b';
  envIdx = 1;
  box.step[envIdx]->mid.p = getenv("C");
  box.step[envIdx]->mid.p[0] = 'n';
  (box) = 0;
  box.step[0]->mid.p[0] = 'e';
}
void envSpanIndexArrow(void) {
  struct EnvSpan box;
  struct EnvSpan *envSpanPtr;
  envSpanPtr = &box;
  envSpanPtr->step[0]->mid.p = getenv("A");
  envSpanPtr->step[0]->mid.p[0] = 'x';
  *envSpanPtr->step[0]->mid.p = 'y';
  (envSpanPtr->step[0])->mid.p[0] = 'p';
  envSpanPtr->step[1]->mid.p[0] = 'n';
  envSpanPtr = &box;
  envSpanPtr->step[0]->mid.p[0] = 'n';
}
struct EnvRack {
  struct EnvHold *slot;
};
struct EnvRack envRackUse;
void envRackDot(void) {
  struct EnvRack box;
  char *q;
  int envIdx;
  box.slot->mid[0].p = getenv("A");
  box.slot->mid[0].p[0] = 'x';
  *box.slot->mid[0].p = 'y';
  q = box.slot->mid[0].p;
  q[0] = 'z';
  *q = 'z';
  (box.slot)->mid[0].p[0] = 'p';
  *(box.slot)->mid[0].p = 'p';
  (box).slot->mid[0].p[0] = 'r';
  *(box).slot->mid[0].p = 'r';
  (box.slot->mid)[0].p[0] = 's';
  *(box.slot->mid)[0].p = 's';
  (box.slot->mid[0]).p[0] = 't';
  *(box.slot->mid[0]).p = 't';
  box.slot->mid[1].p[0] = 'n';
  ((box)).slot->mid[0].p[0] = 'c';
  sizeof(box).slot->mid[0].p[0] = 'c';
  box.slot->mid[0][1].p[0] = 'n';
  box.slot->mid = 0;
  box.slot->mid[0].p[0] = 'm';
  box.slot->mid[0].p = getenv("B");
  box.slot->mid[0].p[0] = 'b';
  envIdx = 1;
  box.slot->mid[envIdx].p = getenv("C");
  box.slot->mid[envIdx].p[0] = 'n';
  (box) = 0;
  box.slot->mid[0].p[0] = 'e';
}
void envRackArrow(void) {
  struct EnvRack box;
  struct EnvRack *envRackPtr;
  envRackPtr = &box;
  envRackPtr->slot->mid[0].p = getenv("A");
  envRackPtr->slot->mid[0].p[0] = 'x';
  *envRackPtr->slot->mid[0].p = 'y';
  (envRackPtr->slot)->mid[0].p[0] = 'p';
  (envRackPtr->slot->mid[0]).p[0] = 'r';
  envRackPtr->slot->mid[1].p[0] = 'n';
  ((envRackPtr))->slot->mid[0].p[0] = 'c';
  envRackPtr = &box;
  envRackPtr->slot->mid[0].p[0] = 'n';
}
void envRackRow(void) {
  struct EnvRack row[2];
  char *q;
  int envIdx;
  row[0].slot->mid[0].p = getenv("A");
  row[0].slot->mid[0].p[0] = 'x';
  *row[0].slot->mid[0].p = 'y';
  q = row[0].slot->mid[0].p;
  q[0] = 'z';
  *q = 'z';
  (row[0]).slot->mid[0].p[0] = 'p';
  *(row[0]).slot->mid[0].p = 'p';
  (row)[0].slot->mid[0].p[0] = 'r';
  *(row)[0].slot->mid[0].p = 'r';
  row[1].slot->mid[0].p[0] = 'n';
  row[0].slot->mid[1].p[0] = 'n';
  ((row))[0].slot->mid[0].p[0] = 'c';
  sizeof(row)[0].slot->mid[0].p[0] = 'c';
  row[0].slot->mid = 0;
  row[0].slot->mid[0].p[0] = 'm';
  row[0].slot->mid[0].p = getenv("B");
  row[0].slot->mid[0].p[0] = 'b';
  envIdx = 1;
  row[envIdx].slot->mid[0].p = getenv("C");
  row[envIdx].slot->mid[0].p[0] = 'n';
  row[0].slot->mid[envIdx].p = getenv("D");
  row[0].slot->mid[envIdx].p[0] = 'n';
}
void envRackPtrRow(void) {
  struct EnvRack box;
  struct EnvRack *envRackPtr;
  envRackPtr = &box;
  envRackPtr[0].slot->mid[0].p = getenv("A");
  envRackPtr[0].slot->mid[0].p[0] = 'x';
  *envRackPtr[0].slot->mid[0].p = 'y';
  (envRackPtr[0]).slot->mid[0].p[0] = 'p';
  *(envRackPtr[0]).slot->mid[0].p = 'p';
  (envRackPtr)[0].slot->mid[0].p[0] = 'r';
  *(envRackPtr)[0].slot->mid[0].p = 'r';
  envRackPtr[1].slot->mid[0].p[0] = 'n';
  ((envRackPtr))[0].slot->mid[0].p[0] = 'c';
  envRackPtr[0].slot->mid = 0;
  envRackPtr[0].slot->mid[0].p[0] = 'm';
}
void envRackSub(void) {
  struct EnvRack box;
  char *q;
  int envIdx;
  box.slot[0]->mid[0].p = getenv("A");
  box.slot[0]->mid[0].p[0] = 'x';
  *box.slot[0]->mid[0].p = 'y';
  q = box.slot[0]->mid[0].p;
  q[0] = 'z';
  *q = 'z';
  (box.slot)[0]->mid[0].p[0] = 'p';
  *(box.slot)[0]->mid[0].p = 'p';
  (box.slot[0])->mid[0].p[0] = 'r';
  *(box.slot[0])->mid[0].p = 'r';
  box.slot[1]->mid[0].p[0] = 'n';
  box.slot[0]->mid[1].p[0] = 'n';
  ((box.slot))[0]->mid[0].p[0] = 'c';
  box.slot[0]->mid = 0;
  box.slot[0]->mid[0].p[0] = 'm';
  box.slot[0]->mid[0].p = getenv("B");
  box.slot[0]->mid[0].p[0] = 'b';
  envIdx = 1;
  box.slot[envIdx]->mid[0].p = getenv("C");
  box.slot[envIdx]->mid[0].p[0] = 'n';
  (box) = 0;
  box.slot[0]->mid[0].p[0] = 'e';
}
void envRackSubArrow(void) {
  struct EnvRack box;
  struct EnvRack *envRackPtr;
  envRackPtr = &box;
  envRackPtr->slot[0]->mid[0].p = getenv("A");
  envRackPtr->slot[0]->mid[0].p[0] = 'x';
  *envRackPtr->slot[0]->mid[0].p = 'y';
  (envRackPtr->slot)[0]->mid[0].p[0] = 'p';
  *(envRackPtr->slot)[0]->mid[0].p = 'p';
  (envRackPtr->slot[0])->mid[0].p[0] = 'r';
  *(envRackPtr->slot[0])->mid[0].p = 'r';
  envRackPtr->slot[1]->mid[0].p[0] = 'n';
  envRackPtr->slot[0]->mid[1].p[0] = 'n';
  ((envRackPtr->slot))[0]->mid[0].p[0] = 'c';
  envRackPtr = &box;
  envRackPtr->slot[0]->mid[0].p[0] = 'n';
}
struct EnvShelf {
  struct EnvHold row;
};
struct EnvShelf envShelfUse;
void envShelfMid(void) {
  struct EnvShelf box;
  char *q;
  int envIdx;
  box.row.mid[0].p = getenv("A");
  box.row.mid[0].p[0] = 'x';
  *box.row.mid[0].p = 'y';
  q = box.row.mid[0].p;
  q[0] = 'z';
  *q = 'z';
  (box.row).mid[0].p[0] = 'p';
  *(box.row).mid[0].p = 'p';
  (box).row.mid[0].p[0] = 'r';
  box.row.mid[1].p[0] = 'n';
  ((box)).row.mid[0].p[0] = 'c';
  box.row.mid = 0;
  box.row.mid[0].p[0] = 'm';
  box.row.mid[0].p = getenv("B");
  box.row.mid[0].p[0] = 'b';
  envIdx = 1;
  box.row.mid[envIdx].p = getenv("C");
  box.row.mid[envIdx].p[0] = 'n';
  box.row = 0;
  box.row.mid[0].p[0] = 'e';
}
void envShelfMidArrow(void) {
  struct EnvShelf box;
  struct EnvShelf *envShelfPtr;
  envShelfPtr = &box;
  envShelfPtr->row.mid[0].p = getenv("A");
  envShelfPtr->row.mid[0].p[0] = 'x';
  *envShelfPtr->row.mid[0].p = 'y';
  (envShelfPtr->row).mid[0].p[0] = 'p';
  envShelfPtr->row.mid[1].p[0] = 'n';
  envShelfPtr = &box;
  envShelfPtr->row.mid[0].p[0] = 'n';
}
struct EnvLane {
  struct EnvNest row[2];
};
struct EnvLane envLaneUse;
void envLaneRow(void) {
  struct EnvLane box;
  char *q;
  int envIdx;
  box.row[0].mid.p = getenv("A");
  box.row[0].mid.p[0] = 'x';
  *box.row[0].mid.p = 'y';
  q = box.row[0].mid.p;
  q[0] = 'z';
  *q = 'z';
  (box.row)[0].mid.p[0] = 'p';
  *(box.row)[0].mid.p = 'p';
  (box.row[0]).mid.p[0] = 'r';
  *(box.row[0]).mid.p = 'r';
  box.row[1].mid.p[0] = 'n';
  ((box.row))[0].mid.p[0] = 'c';
  sizeof(box.row)[0].mid.p[0] = 'c';
  box.row[0].mid = 0;
  box.row[0].mid.p[0] = 'm';
  box.row[0].mid.p = getenv("B");
  box.row[0].mid.p[0] = 'b';
  envIdx = 1;
  box.row[envIdx].mid.p = getenv("C");
  box.row[envIdx].mid.p[0] = 'n';
  (box) = 0;
  box.row[0].mid.p[0] = 'e';
}
void envLaneArrow(void) {
  struct EnvLane box;
  struct EnvLane *envLanePtr;
  envLanePtr = &box;
  envLanePtr->row[0].mid.p = getenv("A");
  envLanePtr->row[0].mid.p[0] = 'x';
  *envLanePtr->row[0].mid.p = 'y';
  (envLanePtr->row)[0].mid.p[0] = 'p';
  *(envLanePtr->row)[0].mid.p = 'p';
  envLanePtr->row[1].mid.p[0] = 'n';
  ((envLanePtr->row))[0].mid.p[0] = 'c';
  envLanePtr = &box;
  envLanePtr->row[0].mid.p[0] = 'n';
}
struct EnvBay {
  struct EnvHold row[2];
};
struct EnvBay envBayUse;
void envBayRow(void) {
  struct EnvBay box;
  char *q;
  int envIdx;
  box.row[0].mid[0].p = getenv("A");
  box.row[0].mid[0].p[0] = 'x';
  *box.row[0].mid[0].p = 'y';
  q = box.row[0].mid[0].p;
  q[0] = 'z';
  *q = 'z';
  (box.row)[0].mid[0].p[0] = 'p';
  *(box.row)[0].mid[0].p = 'p';
  (box.row[0]).mid[0].p[0] = 'r';
  *(box.row[0]).mid[0].p = 'r';
  box.row[1].mid[0].p[0] = 'n';
  box.row[0].mid[1].p[0] = 'n';
  ((box.row))[0].mid[0].p[0] = 'c';
  sizeof(box.row)[0].mid[0].p[0] = 'c';
  box.row[0].mid = 0;
  box.row[0].mid[0].p[0] = 'm';
  box.row[0].mid[0].p = getenv("B");
  box.row[0].mid[0].p[0] = 'b';
  envIdx = 1;
  box.row[envIdx].mid[0].p = getenv("C");
  box.row[envIdx].mid[0].p[0] = 'n';
  box.row[0].mid[envIdx].p = getenv("D");
  box.row[0].mid[envIdx].p[0] = 'n';
  (box) = 0;
  box.row[0].mid[0].p[0] = 'e';
}
void envBayArrow(void) {
  struct EnvBay box;
  struct EnvBay *envBayPtr;
  envBayPtr = &box;
  envBayPtr->row[0].mid[0].p = getenv("A");
  envBayPtr->row[0].mid[0].p[0] = 'x';
  *envBayPtr->row[0].mid[0].p = 'y';
  (envBayPtr->row)[0].mid[0].p[0] = 'p';
  *(envBayPtr->row[0]).mid[0].p = 'p';
  envBayPtr->row[1].mid[0].p[0] = 'n';
  envBayPtr->row[0].mid[1].p[0] = 'n';
  ((envBayPtr->row))[0].mid[0].p[0] = 'c';
  envBayPtr = &box;
  envBayPtr->row[0].mid[0].p[0] = 'n';
}
void envDeepRow(void) {
  struct EnvDeep row[2];
  char *q;
  int envIdx;
  row[0].nest.mid.p = getenv("A");
  row[0].nest.mid.p[0] = 'x';
  *row[0].nest.mid.p = 'y';
  q = row[0].nest.mid.p;
  q[0] = 'z';
  *q = 'z';
  (row[0]).nest.mid.p[0] = 'p';
  *(row[0]).nest.mid.p = 'p';
  (row)[0].nest.mid.p[0] = 'r';
  *(row)[0].nest.mid.p = 'r';
  row[1].nest.mid.p[0] = 'n';
  ((row))[0].nest.mid.p[0] = 'c';
  sizeof(row)[0].nest.mid.p[0] = 'c';
  row[0].nest = 0;
  row[0].nest.mid.p[0] = 'm';
  row[0].nest.mid.p = getenv("B");
  row[0].nest.mid.p[0] = 'b';
  envIdx = 1;
  row[envIdx].nest.mid.p = getenv("C");
  row[envIdx].nest.mid.p[0] = 'n';
}
void envDeepPtrRow(void) {
  struct EnvDeep box;
  struct EnvDeep *envDeepRowPtr;
  envDeepRowPtr = &box;
  envDeepRowPtr[0].nest.mid.p = getenv("A");
  envDeepRowPtr[0].nest.mid.p[0] = 'x';
  *envDeepRowPtr[0].nest.mid.p = 'y';
  (envDeepRowPtr[0]).nest.mid.p[0] = 'p';
  *(envDeepRowPtr[0]).nest.mid.p = 'p';
  (envDeepRowPtr)[0].nest.mid.p[0] = 'r';
  *(envDeepRowPtr)[0].nest.mid.p = 'r';
  envDeepRowPtr[1].nest.mid.p[0] = 'n';
  ((envDeepRowPtr))[0].nest.mid.p[0] = 'c';
  envDeepRowPtr[0].nest = 0;
  envDeepRowPtr[0].nest.mid.p[0] = 'm';
}
void envFarRow(void) {
  struct EnvFar row[2];
  row[0].far.nest.mid.p = getenv("A");
  row[0].far.nest.mid.p[0] = 'q';
  *row[0].far.nest.mid.p = 'q';
}
void envDeepArrowRow(void) {
  struct EnvDeep *row[2];
  char *q;
  int envIdx;
  row[0]->nest.mid.p = getenv("A");
  row[0]->nest.mid.p[0] = 'x';
  *row[0]->nest.mid.p = 'y';
  q = row[0]->nest.mid.p;
  q[0] = 'z';
  *q = 'z';
  (row[0])->nest.mid.p[0] = 'p';
  *(row[0])->nest.mid.p = 'p';
  (row)[0]->nest.mid.p[0] = 'r';
  *(row)[0]->nest.mid.p = 'r';
  row[1]->nest.mid.p[0] = 'n';
  ((row))[0]->nest.mid.p[0] = 'c';
  sizeof(row)[0]->nest.mid.p[0] = 'c';
  row[0]->nest = 0;
  row[0]->nest.mid.p[0] = 'm';
  row[0]->nest.mid.p = getenv("B");
  row[0]->nest.mid.p[0] = 'b';
  envIdx = 1;
  row[envIdx]->nest.mid.p = getenv("C");
  row[envIdx]->nest.mid.p[0] = 'n';
}
void envDeepArrowPtr(void) {
  struct EnvDeep *slot;
  struct EnvDeep **envDeepPP;
  envDeepPP = &slot;
  envDeepPP[0]->nest.mid.p = getenv("A");
  envDeepPP[0]->nest.mid.p[0] = 'x';
  *envDeepPP[0]->nest.mid.p = 'y';
  (envDeepPP[0])->nest.mid.p[0] = 'p';
  *(envDeepPP[0])->nest.mid.p = 'p';
  (envDeepPP)[0]->nest.mid.p[0] = 'r';
  *(envDeepPP)[0]->nest.mid.p = 'r';
  envDeepPP[1]->nest.mid.p[0] = 'n';
  ((envDeepPP))[0]->nest.mid.p[0] = 'c';
  envDeepPP[0]->nest = 0;
  envDeepPP[0]->nest.mid.p[0] = 'm';
}
void envFarArrowRow(void) {
  struct EnvFar *row[2];
  row[0]->far.nest.mid.p = getenv("A");
  row[0]->far.nest.mid.p[0] = 'q';
  *row[0]->far.nest.mid.p = 'q';
}
void envHoldArrowRow(void) {
  struct EnvHold *row[2];
  char *q;
  int envIdx;
  row[0]->mid[0].p = getenv("A");
  row[0]->mid[0].p[0] = 'x';
  *row[0]->mid[0].p = 'y';
  q = row[0]->mid[0].p;
  q[0] = 'z';
  *q = 'z';
  (row[0])->mid[0].p[0] = 'p';
  *(row[0])->mid[0].p = 'p';
  (row)[0]->mid[0].p[0] = 'r';
  *(row)[0]->mid[0].p = 'r';
  row[1]->mid[0].p[0] = 'n';
  row[0]->mid[1].p[0] = 'n';
  ((row))[0]->mid[0].p[0] = 'c';
  sizeof(row)[0]->mid[0].p[0] = 'c';
  row[0]->mid = 0;
  row[0]->mid[0].p[0] = 'm';
  row[0]->mid[0].p = getenv("B");
  row[0]->mid[0].p[0] = 'b';
  envIdx = 1;
  row[envIdx]->mid[0].p = getenv("C");
  row[envIdx]->mid[0].p[0] = 'n';
  row[0]->mid[envIdx].p = getenv("D");
  row[0]->mid[envIdx].p[0] = 'n';
}
void envHoldArrowPtr(void) {
  struct EnvHold *slot;
  struct EnvHold **envHoldPP;
  envHoldPP = &slot;
  envHoldPP[0]->mid[0].p = getenv("A");
  envHoldPP[0]->mid[0].p[0] = 'x';
  *envHoldPP[0]->mid[0].p = 'y';
  (envHoldPP[0])->mid[0].p[0] = 'p';
  *(envHoldPP[0])->mid[0].p = 'p';
  (envHoldPP)[0]->mid[0].p[0] = 'r';
  *(envHoldPP)[0]->mid[0].p = 'r';
  envHoldPP[1]->mid[0].p[0] = 'n';
  envHoldPP[0]->mid[1].p[0] = 'n';
  ((envHoldPP))[0]->mid[0].p[0] = 'c';
  envHoldPP[0]->mid = 0;
  envHoldPP[0]->mid[0].p[0] = 'm';
}
void envRackArrowRow(void) {
  struct EnvRack *row[2];
  char *q;
  int envIdx;
  row[0]->slot->mid[0].p = getenv("A");
  row[0]->slot->mid[0].p[0] = 'x';
  *row[0]->slot->mid[0].p = 'y';
  q = row[0]->slot->mid[0].p;
  q[0] = 'z';
  *q = 'z';
  (row[0])->slot->mid[0].p[0] = 'p';
  *(row[0])->slot->mid[0].p = 'p';
  (row)[0]->slot->mid[0].p[0] = 'r';
  *(row)[0]->slot->mid[0].p = 'r';
  row[1]->slot->mid[0].p[0] = 'n';
  row[0]->slot->mid[1].p[0] = 'n';
  ((row))[0]->slot->mid[0].p[0] = 'c';
  sizeof(row)[0]->slot->mid[0].p[0] = 'c';
  row[0]->slot = 0;
  row[0]->slot->mid[0].p[0] = 'm';
  row[0]->slot->mid[0].p = getenv("B");
  row[0]->slot->mid[0].p[0] = 'b';
  envIdx = 1;
  row[envIdx]->slot->mid[0].p = getenv("C");
  row[envIdx]->slot->mid[0].p[0] = 'n';
  row[0]->slot->mid[envIdx].p = getenv("D");
  row[0]->slot->mid[envIdx].p[0] = 'n';
}
void envRackArrowPP(void) {
  struct EnvRack *slot;
  struct EnvRack **envRackPP;
  envRackPP = &slot;
  envRackPP[0]->slot->mid[0].p = getenv("A");
  envRackPP[0]->slot->mid[0].p[0] = 'x';
  *envRackPP[0]->slot->mid[0].p = 'y';
  (envRackPP[0])->slot->mid[0].p[0] = 'p';
  *(envRackPP[0])->slot->mid[0].p = 'p';
  (envRackPP)[0]->slot->mid[0].p[0] = 'r';
  *(envRackPP)[0]->slot->mid[0].p = 'r';
  envRackPP[1]->slot->mid[0].p[0] = 'n';
  envRackPP[0]->slot->mid[1].p[0] = 'n';
  ((envRackPP))[0]->slot->mid[0].p[0] = 'c';
  envRackPP[0]->slot = 0;
  envRackPP[0]->slot->mid[0].p[0] = 'm';
}
void envRackSlotRow(void) {
  struct EnvRack *row[2];
  char *q;
  int envIdx;
  row[0]->slot[0].mid[0].p = getenv("A");
  row[0]->slot[0].mid[0].p[0] = 'x';
  *row[0]->slot[0].mid[0].p = 'y';
  q = row[0]->slot[0].mid[0].p;
  q[0] = 'z';
  *q = 'z';
  (row[0])->slot[0].mid[0].p[0] = 'p';
  *(row[0])->slot[0].mid[0].p = 'p';
  (row)[0]->slot[0].mid[0].p[0] = 'r';
  *(row)[0]->slot[0].mid[0].p = 'r';
  row[1]->slot[0].mid[0].p[0] = 'n';
  row[0]->slot[1].mid[0].p[0] = 'n';
  row[0]->slot[0].mid[1].p[0] = 'n';
  ((row))[0]->slot[0].mid[0].p[0] = 'c';
  sizeof(row)[0]->slot[0].mid[0].p[0] = 'c';
  row[0]->slot = 0;
  row[0]->slot[0].mid[0].p[0] = 'm';
  row[0]->slot[0].mid[0].p = getenv("B");
  row[0]->slot[0].mid[0].p[0] = 'b';
  envIdx = 1;
  row[envIdx]->slot[0].mid[0].p = getenv("C");
  row[envIdx]->slot[0].mid[0].p[0] = 'n';
  row[0]->slot[envIdx].mid[0].p = getenv("D");
  row[0]->slot[envIdx].mid[0].p[0] = 'n';
  row[0]->slot[0].mid[envIdx].p = getenv("E");
  row[0]->slot[0].mid[envIdx].p[0] = 'n';
}
void envRackSlotPP(void) {
  struct EnvRack *slot;
  struct EnvRack **envSlotPP;
  envSlotPP = &slot;
  envSlotPP[0]->slot[0].mid[0].p = getenv("A");
  envSlotPP[0]->slot[0].mid[0].p[0] = 'x';
  *envSlotPP[0]->slot[0].mid[0].p = 'y';
  (envSlotPP[0])->slot[0].mid[0].p[0] = 'p';
  *(envSlotPP[0])->slot[0].mid[0].p = 'p';
  (envSlotPP)[0]->slot[0].mid[0].p[0] = 'r';
  *(envSlotPP)[0]->slot[0].mid[0].p = 'r';
  envSlotPP[1]->slot[0].mid[0].p[0] = 'n';
  envSlotPP[0]->slot[1].mid[0].p[0] = 'n';
  envSlotPP[0]->slot[0].mid[1].p[0] = 'n';
  ((envSlotPP))[0]->slot[0].mid[0].p[0] = 'c';
  envSlotPP[0]->slot = 0;
  envSlotPP[0]->slot[0].mid[0].p[0] = 'm';
}
void envRackDotRow(void) {
  struct EnvRack row[2];
  char *q;
  int envIdx;
  row[0].slot[0].mid[0].p = getenv("A");
  row[0].slot[0].mid[0].p[0] = 'x';
  *row[0].slot[0].mid[0].p = 'y';
  q = row[0].slot[0].mid[0].p;
  q[0] = 'z';
  *q = 'z';
  (row[0]).slot[0].mid[0].p[0] = 'p';
  *(row[0]).slot[0].mid[0].p = 'p';
  (row)[0].slot[0].mid[0].p[0] = 'r';
  *(row)[0].slot[0].mid[0].p = 'r';
  row[1].slot[0].mid[0].p[0] = 'n';
  row[0].slot[1].mid[0].p[0] = 'n';
  row[0].slot[0].mid[1].p[0] = 'n';
  ((row))[0].slot[0].mid[0].p[0] = 'c';
  sizeof(row)[0].slot[0].mid[0].p[0] = 'c';
  row[0].slot = 0;
  row[0].slot[0].mid[0].p[0] = 'm';
  row[0].slot[0].mid[0].p = getenv("B");
  row[0].slot[0].mid[0].p[0] = 'b';
  envIdx = 1;
  row[envIdx].slot[0].mid[0].p = getenv("C");
  row[envIdx].slot[0].mid[0].p[0] = 'n';
  row[0].slot[envIdx].mid[0].p = getenv("D");
  row[0].slot[envIdx].mid[0].p[0] = 'n';
  row[0].slot[0].mid[envIdx].p = getenv("E");
  row[0].slot[0].mid[envIdx].p[0] = 'n';
}
void envRackDotPtr(void) {
  struct EnvRack box;
  struct EnvRack *envDotPtr;
  envDotPtr = &box;
  envDotPtr[0].slot[0].mid[0].p = getenv("A");
  envDotPtr[0].slot[0].mid[0].p[0] = 'x';
  *envDotPtr[0].slot[0].mid[0].p = 'y';
  (envDotPtr[0]).slot[0].mid[0].p[0] = 'p';
  *(envDotPtr[0]).slot[0].mid[0].p = 'p';
  (envDotPtr)[0].slot[0].mid[0].p[0] = 'r';
  *(envDotPtr)[0].slot[0].mid[0].p = 'r';
  envDotPtr[1].slot[0].mid[0].p[0] = 'n';
  envDotPtr[0].slot[1].mid[0].p[0] = 'n';
  envDotPtr[0].slot[0].mid[1].p[0] = 'n';
  ((envDotPtr))[0].slot[0].mid[0].p[0] = 'c';
  envDotPtr[0].slot = 0;
  envDotPtr[0].slot[0].mid[0].p[0] = 'm';
}
void envSlotParenDot(void) {
  struct EnvRack box;
  char *q;
  int envIdx;
  (box.slot)[0].mid[0].p = getenv("A");
  (box.slot)[0].mid[0].p[0] = 'x';
  *(box.slot)[0].mid[0].p = 'y';
  q = (box.slot)[0].mid[0].p;
  q[0] = 'z';
  *q = 'z';
  (box.slot[0]).mid[0].p[0] = 'p';
  *(box.slot[0]).mid[0].p = 'p';
  (box.slot)[1].mid[0].p[0] = 'n';
  (box.slot[1]).mid[0].p[0] = 'n';
  (box.slot[0]).mid[1].p[0] = 'n';
  ((box.slot))[0].mid[0].p[0] = 'c';
  sizeof(box.slot)[0].mid[0].p[0] = 'c';
  box.slot = 0;
  (box.slot)[0].mid[0].p[0] = 'm';
  (box.slot)[0].mid[0].p = getenv("B");
  (box.slot)[0].mid[0].p[0] = 'b';
  envIdx = 1;
  (box.slot)[envIdx].mid[0].p = getenv("C");
  (box.slot)[envIdx].mid[0].p[0] = 'n';
  (box.slot[0]).mid[envIdx].p = getenv("D");
  (box.slot[0]).mid[envIdx].p[0] = 'n';
}
void envSlotParenArrow(void) {
  struct EnvRack box;
  struct EnvRack *parenPtr;
  parenPtr = &box;
  (parenPtr->slot)[0].mid[0].p = getenv("A");
  (parenPtr->slot)[0].mid[0].p[0] = 'x';
  *(parenPtr->slot)[0].mid[0].p = 'y';
  (parenPtr->slot[0]).mid[0].p[0] = 'p';
  *(parenPtr->slot[0]).mid[0].p = 'p';
  (parenPtr->slot)[1].mid[0].p[0] = 'n';
  (parenPtr->slot[0]).mid[1].p[0] = 'n';
  ((parenPtr->slot))[0].mid[0].p[0] = 'c';
  parenPtr->slot = 0;
  (parenPtr->slot)[0].mid[0].p[0] = 'm';
}
void envSlotObjParen(void) {
  struct EnvRack box;
  char *q;
  int envIdx;
  (box).slot[0].mid[0].p = getenv("A");
  (box).slot[0].mid[0].p[0] = 'x';
  *(box).slot[0].mid[0].p = 'y';
  q = (box).slot[0].mid[0].p;
  q[0] = 'z';
  *q = 'z';
  (box).slot[1].mid[0].p[0] = 'n';
  (box).slot[0].mid[1].p[0] = 'n';
  ((box)).slot[0].mid[0].p[0] = 'c';
  sizeof(box).slot[0].mid[0].p[0] = 'c';
  (box).slot = 0;
  (box).slot[0].mid[0].p[0] = 'm';
  (box).slot[0].mid[0].p = getenv("B");
  (box).slot[0].mid[0].p[0] = 'b';
  envIdx = 1;
  (box).slot[envIdx].mid[0].p = getenv("C");
  (box).slot[envIdx].mid[0].p[0] = 'n';
  (box).slot[0].mid[envIdx].p = getenv("D");
  (box).slot[0].mid[envIdx].p[0] = 'n';
}
void envSlotObjParenPtr(void) {
  struct EnvRack box;
  struct EnvRack *objParenPtr;
  objParenPtr = &box;
  (objParenPtr)->slot[0].mid[0].p = getenv("A");
  (objParenPtr)->slot[0].mid[0].p[0] = 'x';
  *(objParenPtr)->slot[0].mid[0].p = 'y';
  (objParenPtr)->slot[1].mid[0].p[0] = 'n';
  (objParenPtr)->slot[0].mid[1].p[0] = 'n';
  ((objParenPtr))->slot[0].mid[0].p[0] = 'c';
  objParenPtr->slot = 0;
  (objParenPtr)->slot[0].mid[0].p[0] = 'm';
}
void envSlotWholeParen(void) {
  struct EnvRack box;
  char *q;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  q = (box.slot[0].mid[0].p);
  q[0] = 'z';
  *q = 'z';
  (box.slot[0].mid[0].p)[0] = 'x';
  *(box.slot[0].mid[0].p) = 'y';
  ((box.slot[0].mid[0].p))[0] = 'c';
  *((box.slot[0].mid[0].p)) = 'c';
  (box.slot[1].mid[0].p)[0] = 'n';
  box.slot = 0;
  (box.slot[0].mid[0].p)[0] = 'm';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  (box.slot[envIdx].mid[0].p)[0] = 'n';
}
void envSlotWholeArrow(void) {
  struct EnvRack box;
  struct EnvRack *wholePtr;
  char *q;
  wholePtr = &box;
  wholePtr->slot[0].mid[0].p = getenv("A");
  q = (wholePtr->slot[0].mid[0].p);
  q[0] = 'z';
  (wholePtr->slot[0].mid[0].p)[0] = 'x';
  *(wholePtr->slot[0].mid[0].p) = 'y';
  ((wholePtr->slot[0].mid[0].p))[0] = 'c';
  wholePtr->slot = 0;
  (wholePtr->slot[0].mid[0].p)[0] = 'm';
}
void envSlotCloseParen(void) {
  struct EnvRack box;
  char *q;
  int envIdx;
  (box.slot[0].mid[0]).p = getenv("A");
  (box.slot[0].mid[0]).p[0] = 'x';
  *(box.slot[0].mid[0]).p = 'y';
  q = (box.slot[0].mid[0]).p;
  q[0] = 'z';
  *q = 'z';
  (box.slot[1].mid[0]).p[0] = 'n';
  (box.slot[0].mid[1]).p[0] = 'n';
  ((box.slot[0].mid[0])).p[0] = 'c';
  sizeof(box.slot[0].mid[0]).p[0] = 'c';
  box.slot = 0;
  (box.slot[0].mid[0]).p[0] = 'm';
  (box.slot[0].mid[0]).p = getenv("B");
  (box.slot[0].mid[0]).p[0] = 'b';
  envIdx = 1;
  (box.slot[envIdx].mid[0]).p = getenv("C");
  (box.slot[envIdx].mid[0]).p[0] = 'n';
  (box.slot[0].mid[envIdx]).p = getenv("D");
  (box.slot[0].mid[envIdx]).p[0] = 'n';
}
void envSlotCloseArrow(void) {
  struct EnvRack box;
  struct EnvRack *closePtr;
  closePtr = &box;
  (closePtr->slot[0].mid[0]).p = getenv("A");
  (closePtr->slot[0].mid[0]).p[0] = 'x';
  *(closePtr->slot[0].mid[0]).p = 'y';
  (closePtr->slot[1].mid[0]).p[0] = 'n';
  (closePtr->slot[0].mid[1]).p[0] = 'n';
  ((closePtr->slot[0].mid[0])).p[0] = 'c';
  closePtr->slot = 0;
  (closePtr->slot[0].mid[0]).p[0] = 'm';
}
void envSlotMidParen(void) {
  struct EnvRack box;
  char *q;
  int envIdx;
  (box.slot[0].mid)[0].p = getenv("A");
  (box.slot[0].mid)[0].p[0] = 'x';
  *(box.slot[0].mid)[0].p = 'y';
  q = (box.slot[0].mid)[0].p;
  q[0] = 'z';
  *q = 'z';
  (box.slot[1].mid)[0].p[0] = 'n';
  (box.slot[0].mid)[1].p[0] = 'n';
  ((box.slot[0].mid))[0].p[0] = 'c';
  sizeof(box.slot[0].mid)[0].p[0] = 'c';
  box.slot = 0;
  (box.slot[0].mid)[0].p[0] = 'm';
  (box.slot[0].mid)[0].p = getenv("B");
  (box.slot[0].mid)[0].p[0] = 'b';
  envIdx = 1;
  (box.slot[envIdx].mid)[0].p = getenv("C");
  (box.slot[envIdx].mid)[0].p[0] = 'n';
  (box.slot[0].mid)[envIdx].p = getenv("D");
  (box.slot[0].mid)[envIdx].p[0] = 'n';
}
void envSlotMidArrow(void) {
  struct EnvRack box;
  struct EnvRack *midPtr;
  midPtr = &box;
  (midPtr->slot[0].mid)[0].p = getenv("A");
  (midPtr->slot[0].mid)[0].p[0] = 'x';
  *(midPtr->slot[0].mid)[0].p = 'y';
  (midPtr->slot[1].mid)[0].p[0] = 'n';
  (midPtr->slot[0].mid)[1].p[0] = 'n';
  ((midPtr->slot[0].mid))[0].p[0] = 'c';
  midPtr->slot = 0;
  (midPtr->slot[0].mid)[0].p[0] = 'm';
}
void envSlotInStar(void) {
  struct EnvRack box;
  char *q;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  (*box.slot[0].mid[0].p) = 'x';
  (*box.slot[0].mid[0].p)[0] = 'y';
  q = (*box.slot[0].mid[0].p);
  q[0] = 'n';
  ((*box.slot[0].mid[0].p)) = 'c';
  ((*box.slot[0].mid[0].p))[0] = 'c';
  (*box.slot[1].mid[0].p) = 'n';
  (*box.slot[0].mid[1].p) = 'n';
  box.slot = 0;
  (*box.slot[0].mid[0].p) = 'm';
  box.slot[0].mid[0].p = getenv("B");
  (*box.slot[0].mid[0].p) = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  (*box.slot[envIdx].mid[0].p) = 'n';
}
void envSlotInStarPtr(void) {
  struct EnvRack box;
  struct EnvRack *starPtr;
  starPtr = &box;
  starPtr->slot[0].mid[0].p = getenv("A");
  (*starPtr->slot[0].mid[0].p) = 'x';
  (*starPtr->slot[0].mid[0].p)[0] = 'y';
  ((*starPtr->slot[0].mid[0].p)) = 'c';
  (*starPtr->slot[1].mid[0].p) = 'n';
  starPtr->slot = 0;
  (*starPtr->slot[0].mid[0].p) = 'm';
}
void envSlotWrapSub(void) {
  struct EnvRack box;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  ((box.slot[0].mid[0].p)[0]) = 'x';
  (((box.slot[0].mid[0].p)[0])) = 'c';
  ((box.slot[1].mid[0].p)[0]) = 'n';
  ((box.slot[0].mid[1].p)[0]) = 'n';
  box.slot = 0;
  ((box.slot[0].mid[0].p)[0]) = 'm';
  box.slot[0].mid[0].p = getenv("B");
  ((box.slot[0].mid[0].p)[0]) = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  ((box.slot[envIdx].mid[0].p)[0]) = 'n';
}
void envSlotWrapSubPtr(void) {
  struct EnvRack box;
  struct EnvRack *wrapPtr;
  wrapPtr = &box;
  wrapPtr->slot[0].mid[0].p = getenv("A");
  ((wrapPtr->slot[0].mid[0].p)[0]) = 'x';
  (((wrapPtr->slot[0].mid[0].p)[0])) = 'c';
  ((wrapPtr->slot[1].mid[0].p)[0]) = 'n';
  wrapPtr->slot = 0;
  ((wrapPtr->slot[0].mid[0].p)[0]) = 'm';
}
void envSlotOuterSub(void) {
  struct EnvRack box;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  ((box.slot[0].mid[0]).p[0]) = 'x';
  (((box.slot[0].mid[0]).p[0])) = 'c';
  ((box.slot[1].mid[0]).p[0]) = 'n';
  ((box.slot[0].mid[1]).p[0]) = 'n';
  box.slot = 0;
  ((box.slot[0].mid[0]).p[0]) = 'm';
  box.slot[0].mid[0].p = getenv("B");
  ((box.slot[0].mid[0]).p[0]) = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  ((box.slot[envIdx].mid[0]).p[0]) = 'n';
}
void envSlotOuterSubPtr(void) {
  struct EnvRack box;
  struct EnvRack *outerPtr;
  outerPtr = &box;
  outerPtr->slot[0].mid[0].p = getenv("A");
  ((outerPtr->slot[0].mid[0]).p[0]) = 'x';
  (((outerPtr->slot[0].mid[0]).p[0])) = 'c';
  ((outerPtr->slot[1].mid[0]).p[0]) = 'n';
  outerPtr->slot = 0;
  ((outerPtr->slot[0].mid[0]).p[0]) = 'm';
}
void envSlotStarSub(void) {
  struct EnvRack box;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  *(box.slot[0].mid[0]).p[0] = 'x';
  *((box.slot[0].mid[0])).p[0] = 'c';
  *(box.slot[1].mid[0]).p[0] = 'n';
  *(box.slot[0].mid[1]).p[0] = 'n';
  box.slot = 0;
  *(box.slot[0].mid[0]).p[0] = 'm';
  box.slot[0].mid[0].p = getenv("B");
  *(box.slot[0].mid[0]).p[0] = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  *(box.slot[envIdx].mid[0]).p[0] = 'n';
}
void envSlotStarSubPtr(void) {
  struct EnvRack box;
  struct EnvRack *starSubPtr;
  starSubPtr = &box;
  starSubPtr->slot[0].mid[0].p = getenv("A");
  *(starSubPtr->slot[0].mid[0]).p[0] = 'x';
  *((starSubPtr->slot[0].mid[0])).p[0] = 'c';
  *(starSubPtr->slot[1].mid[0]).p[0] = 'n';
  starSubPtr->slot = 0;
  *(starSubPtr->slot[0].mid[0]).p[0] = 'm';
}
void envSlotOutStar(void) {
  struct EnvRack box;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  *((box.slot[0].mid[0]).p[0]) = 'x';
  *(((box.slot[0].mid[0]).p[0])) = 'c';
  *((box.slot[1].mid[0]).p[0]) = 'n';
  *((box.slot[0].mid[1]).p[0]) = 'n';
  box.slot = 0;
  *((box.slot[0].mid[0]).p[0]) = 'm';
  box.slot[0].mid[0].p = getenv("B");
  *((box.slot[0].mid[0]).p[0]) = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  *((box.slot[envIdx].mid[0]).p[0]) = 'n';
}
void envSlotOutStarPtr(void) {
  struct EnvRack box;
  struct EnvRack *outStarPtr;
  outStarPtr = &box;
  outStarPtr->slot[0].mid[0].p = getenv("A");
  *((outStarPtr->slot[0].mid[0]).p[0]) = 'x';
  *(((outStarPtr->slot[0].mid[0]).p[0])) = 'c';
  *((outStarPtr->slot[1].mid[0]).p[0]) = 'n';
  outStarPtr->slot = 0;
  *((outStarPtr->slot[0].mid[0]).p[0]) = 'm';
}
void envSlotEqStar(void) {
  struct EnvRack box;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  *((box.slot[0].mid[0]).p) = 'x';
  *(((box.slot[0].mid[0]).p)) = 'c';
  *((box.slot[1].mid[0]).p) = 'n';
  *((box.slot[0].mid[1]).p) = 'n';
  box.slot = 0;
  *((box.slot[0].mid[0]).p) = 'm';
  box.slot[0].mid[0].p = getenv("B");
  *((box.slot[0].mid[0]).p) = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  *((box.slot[envIdx].mid[0]).p) = 'n';
}
void envSlotEqStarPtr(void) {
  struct EnvRack box;
  struct EnvRack *eqStarPtr;
  eqStarPtr = &box;
  eqStarPtr->slot[0].mid[0].p = getenv("A");
  *((eqStarPtr->slot[0].mid[0]).p) = 'x';
  *(((eqStarPtr->slot[0].mid[0]).p)) = 'c';
  *((eqStarPtr->slot[1].mid[0]).p) = 'n';
  eqStarPtr->slot = 0;
  *((eqStarPtr->slot[0].mid[0]).p) = 'm';
}
void envSlotMidStar(void) {
  struct EnvRack box;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  *(box.slot[0].mid)[0].p[0] = 'x';
  *((box.slot[0].mid))[0].p[0] = 'c';
  *(box.slot[1].mid)[0].p[0] = 'n';
  *(box.slot[0].mid)[1].p[0] = 'n';
  box.slot = 0;
  *(box.slot[0].mid)[0].p[0] = 'm';
  box.slot[0].mid[0].p = getenv("B");
  *(box.slot[0].mid)[0].p[0] = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  *(box.slot[envIdx].mid)[0].p[0] = 'n';
}
void envSlotMidStarPtr(void) {
  struct EnvRack box;
  struct EnvRack *midStarPtr;
  midStarPtr = &box;
  midStarPtr->slot[0].mid[0].p = getenv("A");
  *(midStarPtr->slot[0].mid)[0].p[0] = 'x';
  *((midStarPtr->slot[0].mid))[0].p[0] = 'c';
  *(midStarPtr->slot[1].mid)[0].p[0] = 'n';
  midStarPtr->slot = 0;
  *(midStarPtr->slot[0].mid)[0].p[0] = 'm';
}
void envSlotOutMid(void) {
  struct EnvRack box;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  *((box.slot[0].mid)[0].p[0]) = 'x';
  *(((box.slot[0].mid)[0].p[0])) = 'c';
  *((box.slot[1].mid)[0].p[0]) = 'n';
  *((box.slot[0].mid)[1].p[0]) = 'n';
  box.slot = 0;
  *((box.slot[0].mid)[0].p[0]) = 'm';
  box.slot[0].mid[0].p = getenv("B");
  *((box.slot[0].mid)[0].p[0]) = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  *((box.slot[envIdx].mid)[0].p[0]) = 'n';
}
void envSlotOutMidPtr(void) {
  struct EnvRack box;
  struct EnvRack *outMidPtr;
  outMidPtr = &box;
  outMidPtr->slot[0].mid[0].p = getenv("A");
  *((outMidPtr->slot[0].mid)[0].p[0]) = 'x';
  *(((outMidPtr->slot[0].mid)[0].p[0])) = 'c';
  *((outMidPtr->slot[1].mid)[0].p[0]) = 'n';
  outMidPtr->slot = 0;
  *((outMidPtr->slot[0].mid)[0].p[0]) = 'm';
}
void envSlotEqMid(void) {
  struct EnvRack box;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  *((box.slot[0].mid)[0].p) = 'x';
  *(((box.slot[0].mid)[0].p)) = 'c';
  *((box.slot[1].mid)[0].p) = 'n';
  *((box.slot[0].mid)[1].p) = 'n';
  box.slot = 0;
  *((box.slot[0].mid)[0].p) = 'm';
  box.slot[0].mid[0].p = getenv("B");
  *((box.slot[0].mid)[0].p) = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  *((box.slot[envIdx].mid)[0].p) = 'n';
}
void envSlotEqMidPtr(void) {
  struct EnvRack box;
  struct EnvRack *eqMidPtr;
  eqMidPtr = &box;
  eqMidPtr->slot[0].mid[0].p = getenv("A");
  *((eqMidPtr->slot[0].mid)[0].p) = 'x';
  *(((eqMidPtr->slot[0].mid)[0].p)) = 'c';
  *((eqMidPtr->slot[1].mid)[0].p) = 'n';
  eqMidPtr->slot = 0;
  *((eqMidPtr->slot[0].mid)[0].p) = 'm';
}
void envSlotCopyClose(void) {
  struct EnvRack box;
  char *q;
  char *envWrap;
  char *envOther;
  char *envStar;
  char *envGone;
  char *envNamed;
  char *envCall;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  q = ((box.slot[0].mid[0]).p);
  q[0] = 'x';
  *q = 'y';
  envWrap = (((box.slot[0].mid[0]).p));
  envWrap[0] = 'c';
  envOther = ((box.slot[1].mid[0]).p);
  envOther[0] = 'n';
  envOther = ((box.slot[0].mid[1]).p);
  envOther[0] = 'n';
  envStar = *((box.slot[0].mid[0]).p);
  envStar[0] = 'c';
  envCall = sizeof(box.slot[0].mid[0]).p;
  envCall[0] = 'c';
  box.slot = 0;
  envGone = ((box.slot[0].mid[0]).p);
  envGone[0] = 'm';
  box.slot[0].mid[0].p = getenv("B");
  q = ((box.slot[0].mid[0]).p);
  q[0] = 'b';
  *q = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  envNamed = ((box.slot[envIdx].mid[0]).p);
  envNamed[0] = 'n';
  box.slot[0].mid[envIdx].p = getenv("D");
  envNamed = ((box.slot[0].mid[envIdx]).p);
  envNamed[0] = 'n';
}
void envSlotCopyClosePtr(void) {
  struct EnvRack box;
  struct EnvRack *copyClosePtr;
  char *q;
  char *envWrap;
  char *envOther;
  char *envGone;
  copyClosePtr = &box;
  copyClosePtr->slot[0].mid[0].p = getenv("A");
  q = ((copyClosePtr->slot[0].mid[0]).p);
  q[0] = 'x';
  *q = 'y';
  envWrap = (((copyClosePtr->slot[0].mid[0]).p));
  envWrap[0] = 'c';
  envOther = ((copyClosePtr->slot[1].mid[0]).p);
  envOther[0] = 'n';
  copyClosePtr->slot = 0;
  envGone = ((copyClosePtr->slot[0].mid[0]).p);
  envGone[0] = 'm';
}
void envSlotCopyMid(void) {
  struct EnvRack box;
  char *q;
  char *envMidWrap;
  char *envMidOther;
  char *envMidStar;
  char *envMidCall;
  char *envMidGone;
  char *envMidNamed;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  q = ((box.slot[0].mid)[0].p);
  q[0] = 'x';
  *q = 'y';
  envMidWrap = (((box.slot[0].mid)[0].p));
  envMidWrap[0] = 'c';
  envMidOther = ((box.slot[1].mid)[0].p);
  envMidOther[0] = 'n';
  envMidOther = ((box.slot[0].mid)[1].p);
  envMidOther[0] = 'n';
  envMidStar = *((box.slot[0].mid)[0].p);
  envMidStar[0] = 'c';
  envMidCall = sizeof((box.slot[0].mid)[0].p);
  envMidCall[0] = 'c';
  box.slot = 0;
  envMidGone = ((box.slot[0].mid)[0].p);
  envMidGone[0] = 'm';
  box.slot[0].mid[0].p = getenv("B");
  q = ((box.slot[0].mid)[0].p);
  q[0] = 'b';
  *q = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  envMidNamed = ((box.slot[envIdx].mid)[0].p);
  envMidNamed[0] = 'n';
  box.slot[0].mid[envIdx].p = getenv("D");
  envMidNamed = ((box.slot[0].mid)[envIdx].p);
  envMidNamed[0] = 'n';
}
void envSlotCopyMidPtr(void) {
  struct EnvRack box;
  struct EnvRack *copyMidPtr;
  char *q;
  char *envMidWrap;
  char *envMidOther;
  char *envMidGone;
  copyMidPtr = &box;
  copyMidPtr->slot[0].mid[0].p = getenv("A");
  q = ((copyMidPtr->slot[0].mid)[0].p);
  q[0] = 'x';
  *q = 'y';
  envMidWrap = (((copyMidPtr->slot[0].mid)[0].p));
  envMidWrap[0] = 'c';
  envMidOther = ((copyMidPtr->slot[1].mid)[0].p);
  envMidOther[0] = 'n';
  copyMidPtr->slot = 0;
  envMidGone = ((copyMidPtr->slot[0].mid)[0].p);
  envMidGone[0] = 'm';
}
void envSlotCopySlot(void) {
  struct EnvRack box;
  char *q;
  char *envSlotWrap;
  char *envSlotOther;
  char *envSlotStar;
  char *envSlotCall;
  char *envSlotGone;
  char *envSlotNamed;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  q = ((box.slot)[0].mid[0].p);
  q[0] = 'x';
  *q = 'y';
  envSlotWrap = (((box.slot)[0].mid[0].p));
  envSlotWrap[0] = 'c';
  envSlotOther = ((box.slot)[1].mid[0].p);
  envSlotOther[0] = 'n';
  envSlotOther = ((box.slot)[0].mid[1].p);
  envSlotOther[0] = 'n';
  envSlotStar = *((box.slot)[0].mid[0].p);
  envSlotStar[0] = 'c';
  envSlotCall = sizeof((box.slot)[0].mid[0].p);
  envSlotCall[0] = 'c';
  box.slot = 0;
  envSlotGone = ((box.slot)[0].mid[0].p);
  envSlotGone[0] = 'm';
  box.slot[0].mid[0].p = getenv("B");
  q = ((box.slot)[0].mid[0].p);
  q[0] = 'b';
  *q = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  envSlotNamed = ((box.slot)[envIdx].mid[0].p);
  envSlotNamed[0] = 'n';
  box.slot[0].mid[envIdx].p = getenv("D");
  envSlotNamed = ((box.slot)[0].mid[envIdx].p);
  envSlotNamed[0] = 'n';
}
void envSlotCopySlotPtr(void) {
  struct EnvRack box;
  struct EnvRack *copySlotPtr;
  char *q;
  char *envSlotWrap;
  char *envSlotOther;
  char *envSlotGone;
  copySlotPtr = &box;
  copySlotPtr->slot[0].mid[0].p = getenv("A");
  q = ((copySlotPtr->slot)[0].mid[0].p);
  q[0] = 'x';
  *q = 'y';
  envSlotWrap = (((copySlotPtr->slot)[0].mid[0].p));
  envSlotWrap[0] = 'c';
  envSlotOther = ((copySlotPtr->slot)[1].mid[0].p);
  envSlotOther[0] = 'n';
  copySlotPtr->slot = 0;
  envSlotGone = ((copySlotPtr->slot)[0].mid[0].p);
  envSlotGone[0] = 'm';
}
void envSlotCopyObj(void) {
  struct EnvRack box;
  char *q;
  char *envObjWrap;
  char *envObjOther;
  char *envObjStar;
  char *envObjCall;
  char *envObjGone;
  char *envObjNamed;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  q = ((box).slot[0].mid[0].p);
  q[0] = 'x';
  *q = 'y';
  envObjWrap = (((box).slot[0].mid[0].p));
  envObjWrap[0] = 'c';
  envObjOther = ((box).slot[1].mid[0].p);
  envObjOther[0] = 'n';
  envObjOther = ((box).slot[0].mid[1].p);
  envObjOther[0] = 'n';
  envObjStar = *((box).slot[0].mid[0].p);
  envObjStar[0] = 'c';
  envObjCall = sizeof((box).slot[0].mid[0].p);
  envObjCall[0] = 'c';
  box.slot = 0;
  envObjGone = ((box).slot[0].mid[0].p);
  envObjGone[0] = 'm';
  box.slot[0].mid[0].p = getenv("B");
  q = ((box).slot[0].mid[0].p);
  q[0] = 'b';
  *q = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  envObjNamed = ((box).slot[envIdx].mid[0].p);
  envObjNamed[0] = 'n';
  box.slot[0].mid[envIdx].p = getenv("D");
  envObjNamed = ((box).slot[0].mid[envIdx].p);
  envObjNamed[0] = 'n';
}
void envSlotCopyObjPtr(void) {
  struct EnvRack box;
  struct EnvRack *copyObjPtr;
  char *q;
  char *envObjWrap;
  char *envObjOther;
  char *envObjGone;
  copyObjPtr = &box;
  copyObjPtr->slot[0].mid[0].p = getenv("A");
  q = ((copyObjPtr)->slot[0].mid[0].p);
  q[0] = 'x';
  *q = 'y';
  envObjWrap = (((copyObjPtr)->slot[0].mid[0].p));
  envObjWrap[0] = 'c';
  envObjOther = ((copyObjPtr)->slot[1].mid[0].p);
  envObjOther[0] = 'n';
  copyObjPtr->slot = 0;
  envObjGone = ((copyObjPtr)->slot[0].mid[0].p);
  envObjGone[0] = 'm';
}
void envSlotCopyFirst(void) {
  struct EnvRack box;
  char *q;
  char *envFirstWrap;
  char *envFirstOther;
  char *envFirstStar;
  char *envFirstCall;
  char *envFirstGone;
  char *envFirstNamed;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  q = ((box.slot[0]).mid[0].p);
  q[0] = 'x';
  *q = 'y';
  envFirstWrap = (((box.slot[0]).mid[0].p));
  envFirstWrap[0] = 'c';
  envFirstOther = ((box.slot[1]).mid[0].p);
  envFirstOther[0] = 'n';
  envFirstOther = ((box.slot[0]).mid[1].p);
  envFirstOther[0] = 'n';
  envFirstStar = *((box.slot[0]).mid[0].p);
  envFirstStar[0] = 'c';
  envFirstCall = sizeof((box.slot[0]).mid[0].p);
  envFirstCall[0] = 'c';
  box.slot = 0;
  envFirstGone = ((box.slot[0]).mid[0].p);
  envFirstGone[0] = 'm';
  box.slot[0].mid[0].p = getenv("B");
  q = ((box.slot[0]).mid[0].p);
  q[0] = 'b';
  *q = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  envFirstNamed = ((box.slot[envIdx]).mid[0].p);
  envFirstNamed[0] = 'n';
  box.slot[0].mid[envIdx].p = getenv("D");
  envFirstNamed = ((box.slot[0]).mid[envIdx].p);
  envFirstNamed[0] = 'n';
}
void envSlotCopyFirstPtr(void) {
  struct EnvRack box;
  struct EnvRack *copyFirstPtr;
  char *q;
  char *envFirstWrap;
  char *envFirstOther;
  char *envFirstGone;
  copyFirstPtr = &box;
  copyFirstPtr->slot[0].mid[0].p = getenv("A");
  q = ((copyFirstPtr->slot[0]).mid[0].p);
  q[0] = 'x';
  *q = 'y';
  envFirstWrap = (((copyFirstPtr->slot[0]).mid[0].p));
  envFirstWrap[0] = 'c';
  envFirstOther = ((copyFirstPtr->slot[1]).mid[0].p);
  envFirstOther[0] = 'n';
  copyFirstPtr->slot = 0;
  envFirstGone = ((copyFirstPtr->slot[0]).mid[0].p);
  envFirstGone[0] = 'm';
}
void envSlotCopySub(void) {
  struct EnvRack box;
  char *q;
  char *envSubWrap;
  char *envSubOther;
  char *envSubStar;
  char *envSubCall;
  char *envSubGone;
  char *envSubNamed;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  q = (box.slot[0]).mid[0].p;
  q[0] = 'x';
  *q = 'y';
  envSubWrap = (((box.slot[0]).mid[0].p));
  envSubWrap[0] = 'c';
  envSubOther = (box.slot[1]).mid[0].p;
  envSubOther[0] = 'n';
  envSubOther = (box.slot[0]).mid[1].p;
  envSubOther[0] = 'n';
  envSubStar = *(box.slot[0]).mid[0].p;
  envSubStar[0] = 'c';
  envSubCall = sizeof(box.slot[0]).mid[0].p;
  envSubCall[0] = 'c';
  box.slot = 0;
  envSubGone = (box.slot[0]).mid[0].p;
  envSubGone[0] = 'm';
  box.slot[0].mid[0].p = getenv("B");
  q = (box.slot[0]).mid[0].p;
  q[0] = 'b';
  *q = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  envSubNamed = (box.slot[envIdx]).mid[0].p;
  envSubNamed[0] = 'n';
  box.slot[0].mid[envIdx].p = getenv("D");
  envSubNamed = (box.slot[0]).mid[envIdx].p;
  envSubNamed[0] = 'n';
}
void envSlotCopySubPtr(void) {
  struct EnvRack box;
  struct EnvRack *copySubPtr;
  char *q;
  char *envSubWrap;
  char *envSubOther;
  char *envSubGone;
  copySubPtr = &box;
  copySubPtr->slot[0].mid[0].p = getenv("A");
  q = (copySubPtr->slot[0]).mid[0].p;
  q[0] = 'x';
  *q = 'y';
  envSubWrap = (((copySubPtr->slot[0]).mid[0].p));
  envSubWrap[0] = 'c';
  envSubOther = (copySubPtr->slot[1]).mid[0].p;
  envSubOther[0] = 'n';
  copySubPtr->slot = 0;
  envSubGone = (copySubPtr->slot[0]).mid[0].p;
  envSubGone[0] = 'm';
}
void envSlotCopyPair(void) {
  struct EnvRack box;
  char *q;
  char *envPairWrap;
  char *envPairOther;
  char *envPairStar;
  char *envPairCall;
  char *envPairGone;
  char *envPairNamed;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  q = ((box.slot[0]).mid)[0].p;
  q[0] = 'x';
  *q = 'y';
  envPairWrap = (((box.slot[0]).mid))[0].p;
  envPairWrap[0] = 'c';
  envPairOther = ((box.slot[1]).mid)[0].p;
  envPairOther[0] = 'n';
  envPairOther = ((box.slot[0]).mid)[1].p;
  envPairOther[0] = 'n';
  envPairStar = *((box.slot[0]).mid)[0].p;
  envPairStar[0] = 'c';
  envPairCall = sizeof((box.slot[0]).mid)[0].p;
  envPairCall[0] = 'c';
  box.slot = 0;
  envPairGone = ((box.slot[0]).mid)[0].p;
  envPairGone[0] = 'm';
  box.slot[0].mid[0].p = getenv("B");
  q = ((box.slot[0]).mid)[0].p;
  q[0] = 'b';
  *q = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  envPairNamed = ((box.slot[envIdx]).mid)[0].p;
  envPairNamed[0] = 'n';
  box.slot[0].mid[envIdx].p = getenv("D");
  envPairNamed = ((box.slot[0]).mid)[envIdx].p;
  envPairNamed[0] = 'n';
}
void envSlotCopyPairPtr(void) {
  struct EnvRack box;
  struct EnvRack *copyPairPtr;
  char *q;
  char *envPairWrap;
  char *envPairOther;
  char *envPairGone;
  copyPairPtr = &box;
  copyPairPtr->slot[0].mid[0].p = getenv("A");
  q = ((copyPairPtr->slot[0]).mid)[0].p;
  q[0] = 'x';
  *q = 'y';
  envPairWrap = (((copyPairPtr->slot[0]).mid))[0].p;
  envPairWrap[0] = 'c';
  envPairOther = ((copyPairPtr->slot[1]).mid)[0].p;
  envPairOther[0] = 'n';
  copyPairPtr->slot = 0;
  envPairGone = ((copyPairPtr->slot[0]).mid)[0].p;
  envPairGone[0] = 'm';
}
void envSlotCopyObjMid(void) {
  struct EnvRack box;
  char *q;
  char *envObjMidWrap;
  char *envObjMidOther;
  char *envObjMidStar;
  char *envObjMidCall;
  char *envObjMidGone;
  char *envObjMidNamed;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  q = ((box).slot[0].mid)[0].p;
  q[0] = 'x';
  *q = 'y';
  envObjMidWrap = (((box).slot[0].mid))[0].p;
  envObjMidWrap[0] = 'c';
  envObjMidOther = ((box).slot[1].mid)[0].p;
  envObjMidOther[0] = 'n';
  envObjMidOther = ((box).slot[0].mid)[1].p;
  envObjMidOther[0] = 'n';
  envObjMidStar = *((box).slot[0].mid)[0].p;
  envObjMidStar[0] = 'c';
  envObjMidCall = sizeof((box).slot[0].mid)[0].p;
  envObjMidCall[0] = 'c';
  box.slot = 0;
  envObjMidGone = ((box).slot[0].mid)[0].p;
  envObjMidGone[0] = 'm';
  box.slot[0].mid[0].p = getenv("B");
  q = ((box).slot[0].mid)[0].p;
  q[0] = 'b';
  *q = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  envObjMidNamed = ((box).slot[envIdx].mid)[0].p;
  envObjMidNamed[0] = 'n';
  box.slot[0].mid[envIdx].p = getenv("D");
  envObjMidNamed = ((box).slot[0].mid)[envIdx].p;
  envObjMidNamed[0] = 'n';
}
void envSlotCopyObjMidPtr(void) {
  struct EnvRack box;
  struct EnvRack *copyObjMidPtr;
  char *q;
  char *envObjMidWrap;
  char *envObjMidOther;
  char *envObjMidGone;
  copyObjMidPtr = &box;
  copyObjMidPtr->slot[0].mid[0].p = getenv("A");
  q = ((copyObjMidPtr)->slot[0].mid)[0].p;
  q[0] = 'x';
  *q = 'y';
  envObjMidWrap = (((copyObjMidPtr)->slot[0].mid))[0].p;
  envObjMidWrap[0] = 'c';
  envObjMidOther = ((copyObjMidPtr)->slot[1].mid)[0].p;
  envObjMidOther[0] = 'n';
  copyObjMidPtr->slot = 0;
  envObjMidGone = ((copyObjMidPtr)->slot[0].mid)[0].p;
  envObjMidGone[0] = 'm';
}
void envSlotCopySlotMid(void) {
  struct EnvRack box;
  char *q;
  char *envCopySlotWrap;
  char *envCopySlotOther;
  char *envCopySlotStar;
  char *envCopySlotCall;
  char *envCopySlotGone;
  char *envCopySlotNamed;
  int envIdx;
  box.slot[0].mid[0].p = getenv("A");
  q = ((box.slot)[0].mid)[0].p;
  q[0] = 'x';
  *q = 'y';
  envCopySlotWrap = (((box.slot)[0].mid))[0].p;
  envCopySlotWrap[0] = 'c';
  envCopySlotOther = ((box.slot)[1].mid)[0].p;
  envCopySlotOther[0] = 'n';
  envCopySlotOther = ((box.slot)[0].mid)[1].p;
  envCopySlotOther[0] = 'n';
  envCopySlotStar = *((box.slot)[0].mid)[0].p;
  envCopySlotStar[0] = 'c';
  envCopySlotCall = sizeof((box.slot)[0].mid)[0].p;
  envCopySlotCall[0] = 'c';
  box.slot = 0;
  envCopySlotGone = ((box.slot)[0].mid)[0].p;
  envCopySlotGone[0] = 'm';
  box.slot[0].mid[0].p = getenv("B");
  q = ((box.slot)[0].mid)[0].p;
  q[0] = 'b';
  *q = 'b';
  envIdx = 1;
  box.slot[envIdx].mid[0].p = getenv("C");
  envCopySlotNamed = ((box.slot)[envIdx].mid)[0].p;
  envCopySlotNamed[0] = 'n';
  box.slot[0].mid[envIdx].p = getenv("D");
  envCopySlotNamed = ((box.slot)[0].mid)[envIdx].p;
  envCopySlotNamed[0] = 'n';
}
void envSlotCopySlotMidPtr(void) {
  struct EnvRack box;
  struct EnvRack *copySlotMidPtr;
  char *q;
  char *envCopySlotWrap;
  char *envCopySlotOther;
  char *envCopySlotGone;
  copySlotMidPtr = &box;
  copySlotMidPtr->slot[0].mid[0].p = getenv("A");
  q = ((copySlotMidPtr->slot)[0].mid)[0].p;
  q[0] = 'x';
  *q = 'y';
  envCopySlotWrap = (((copySlotMidPtr->slot)[0].mid))[0].p;
  envCopySlotWrap[0] = 'c';
  envCopySlotOther = ((copySlotMidPtr->slot)[1].mid)[0].p;
  envCopySlotOther[0] = 'n';
  copySlotMidPtr->slot = 0;
  envCopySlotGone = ((copySlotMidPtr->slot)[0].mid)[0].p;
  envCopySlotGone[0] = 'm';
}
void envKeptRead(void) {
  const char *p;
  char c;
  p = getenv("A");
  c = p[0];
}
struct Bits {
  unsigned ok : 1;
  signed int also : 1;
  _Bool flag : 1;
  int bad : 2;
  char worse : 3;
};
struct Bits bitsUse;
struct Pair {
  int n;
};
struct Pair barePair = 0;
struct Pair *pairPtr = 0;
struct Pair dupInit = { .n = 1, .n = 2 };
struct Pair okInit = { .n = 1 };
void commaStruct(void) {
  struct Pair commaStA, *commaStB;
  commaStB = 0;
  struct Pair *commaStLead, commaStObj;
  commaStObj = 0;
}
int dupArr[2] = { [0] = 1, [0] = 2 };
int okArr[2] = { [0] = 1, [1] = 2 };
int bracedArr[2] = { 0 };
int bareArr[3] = 0;
int scalarInit = 1;
struct WordList {
  const char **items;
};
static implicitInt(void) {
  return 0;
}
void stripConst(const char *cmd) {
  char *p;
  p = (char *)cmd;
}
void stripField(struct WordList *args, int i) {
  char *p;
  p = (char *)args->items[i];
}
struct WordGrid {
  const char ***cells;
};
void stripGrid(struct WordGrid *args, int i, int j) {
  char *p;
  p = (char *)args->cells[i][j];
}
void keepGrid(struct WordGrid *args, int i, int j, int k) {
  char *p;
  const char *q;
  p = (char *)args->cells[i];
  q = (const char *)args->cells[i][j];
  p = (char *)args->cells[i][j][k];
}
void stripItemsDeep(struct WordList *args, int i, int j) {
  char *p;
  p = (char *)args->items[i][j];
}
struct WordCube {
  const char ****rows;
};
void stripCube(struct WordCube *args, int i, int j, int k) {
  char *p;
  p = (char *)args->rows[i][j][k];
}
void keepCube(struct WordCube *args, int i, int j, int k) {
  char *p;
  p = (char *)args->rows[i][j];
  p = (char *)args->rows[i][j][k][i];
}
struct WordBox {
  const char *boxName;
};
struct WordShelf {
  struct WordBox box;
};
void stripShelf(struct WordShelf *args) {
  char *p;
  p = (char *)args->box.boxName;
}
void keepShelf(struct WordShelf *args) {
  char *p;
  const char *q;
  q = (const char *)args->box.boxName;
  p = (char *)args->box;
}
struct WordDeep {
  struct WordShelf shelf;
};
void keepDeep(struct WordDeep *args) {
  char *p;
  p = (char *)args->shelf.box.boxName;
}
struct WordPtr {
  struct WordBox *box;
};
void stripPtr(struct WordPtr *args) {
  char *p;
  p = (char *)args->box->boxName;
}
void keepPtr(struct WordPtr *args) {
  char *p;
  const char *q;
  q = (const char *)args->box->boxName;
  p = (char *)args->box.boxName;
  p = (char *)args->box[0]->boxName;
}
void stripDot(struct WordPtr *args) {
  char *p;
  p = (char *)args->box[0].boxName;
}
void keepDot(struct WordPtr *args) {
  char *p;
  const char *q;
  p = (char *)args->box[0][1].boxName;
  q = (const char *)args->box[0].boxName;
}
struct WordPtr2 {
  struct WordBox **box;
};
void stripPtr2(struct WordPtr2 *args, int i) {
  char *p;
  p = (char *)args->box[i]->boxName;
}
void keepPtr2(struct WordPtr2 *args, int i, int j) {
  char *p;
  const char *q;
  p = (char *)args->box->boxName;
  q = (const char *)args->box[i]->boxName;
  p = (char *)args->box[i][j]->boxName;
  p = (char *)args->box[i].boxName;
}
void stripDot2(struct WordPtr2 *args, int i, int j) {
  char *p;
  p = (char *)args->box[i][j].boxName;
}
void keepDot2(struct WordPtr2 *args, int i, int j, int k) {
  char *p;
  const char *q;
  p = (char *)args->box[i][j][k].boxName;
  q = (const char *)args->box[i][j].boxName;
}
struct WordPtr3 {
  struct WordBox ***box;
};
void stripPtr3(struct WordPtr3 *args, int i, int j) {
  char *p;
  p = (char *)args->box[i][j]->boxName;
}
void keepPtr3(struct WordPtr3 *args, int i, int j, int k) {
  char *p;
  const char *q;
  p = (char *)args->box[i]->boxName;
  q = (const char *)args->box[i][j]->boxName;
  p = (char *)args->box[i][j][k]->boxName;
}
struct WordPtr4 {
  struct WordBox ****box;
};
void stripPtr4(struct WordPtr4 *args, int i, int j, int k) {
  char *p;
  p = (char *)args->box[i][j][k]->boxName;
}
void keepPtr4(struct WordPtr4 *args, int i, int j, int k) {
  char *p;
  const char *q;
  p = (char *)args->box[i][j]->boxName;
  q = (const char *)args->box[i][j][k]->boxName;
  p = (char *)args->box[i][j][k][i]->boxName;
}
struct WordPtr5 {
  struct WordBox *****box;
};
void stripPtr5(struct WordPtr5 *args, int i, int j, int k) {
  char *p;
  p = (char *)args->box[i][j][k][i]->boxName;
}
void keepPtr5(struct WordPtr5 *args, int i, int j, int k) {
  char *p;
  const char *q;
  p = (char *)args->box[i][j][k]->boxName;
  q = (const char *)args->box[i][j][k][i]->boxName;
  p = (char *)args->box[i][j][k][i][j]->boxName;
}
struct WordHop {
  struct WordPtr *hop;
};
void stripHop(struct WordHop *args) {
  char *p;
  p = (char *)args->hop->box->boxName;
}
struct WordFar {
  struct WordHop *far;
};
void stripFar(struct WordFar *args) {
  char *p;
  p = (char *)args->far->hop->box->boxName;
}
struct WordPast {
  struct WordFar *past;
};
void stripPast(struct WordPast *args) {
  char *p;
  p = (char *)args->past->far->hop->box->boxName;
}
void keepPast(struct WordPast *args) {
  char *p;
  p = (char *)args->past.far->hop->box->boxName;
}
typedef const char *BoxTd;
typedef char *BareTd;
typedef volatile char *VolTd;
void stripBox(BoxTd cmd) {
  char *p;
  p = (char *)cmd;
}
void keepBare(BareTd cmd) {
  char *p;
  const char *q;
  p = (char *)cmd;
  q = (const char *)cmd;
}
void stripVol(VolTd cmd) {
  char *p;
  p = (char *)cmd;
}
void keepVol(VolTd cmd) {
  volatile char *p;
  p = (volatile char *)cmd;
}
void keepVolStar(VolTd *cmd) {
  char *p;
  p = (char *)cmd;
}
void soonVol(SoonVol cmd) {
  char *p;
  p = (char *)cmd;
}
struct WordVolSoon {
  SoonVol name;
};
void keepVolSoonMember(struct WordVolSoon *args) {
  char *p;
  p = (char *)args->name;
}
typedef volatile char *SoonVol;
void volInFn(void) {
  typedef volatile char *VolIn;
  VolIn cmd;
  char *p;
  p = (char *)cmd;
}
VolIn volGone;
void keepVolOut(void) {
  char *p;
  p = (char *)volGone;
}
typedef const volatile char *BothTd;
void stripBoth(BothTd cmd) {
  char *p;
  volatile char *v;
  const char *c;
  p = (char *)cmd;
  v = (volatile char *)cmd;
  c = (const char *)cmd;
}
void keepBoth(BothTd cmd) {
  const volatile char *p;
  p = (const volatile char *)cmd;
}
struct WordVol {
  VolTd name;
};
void stripVolMember(struct WordVol *args) {
  char *p;
  volatile char *q;
  p = (char *)args->name;
  q = (volatile char *)args->name;
}
struct WordVolStar {
  VolTd *name;
};
void keepVolStarMember(struct WordVolStar *args) {
  char *p;
  p = (char *)args->name;
}
struct WordBoth {
  BothTd name;
};
void stripBothMember(struct WordBoth *args) {
  char *p;
  p = (char *)args->name;
}
struct WordBothStar {
  BothTd *name;
};
void stripBothStarMember(struct WordBothStar *args, int i) {
  char *p;
  const volatile char *q;
  p = (char *)args->name[i];
  q = (const volatile char *)args->name[i];
  p = (char *)args->name;
}
void keepBoxStar(BoxTd *cmd) {
  char *p;
  p = (char *)cmd;
}
struct WordTd {
  BoxTd name;
};
void stripMember(struct WordTd *args) {
  char *p;
  const char *q;
  p = (char *)args->name;
  q = (const char *)args->name;
}
struct WordBare {
  BareTd name;
};
void keepBareMember(struct WordBare *args) {
  char *p;
  p = (char *)args->name;
}
struct WordBareStar {
  BareTd *name;
};
void keepBareStarMember(struct WordBareStar *args, int i) {
  char *p;
  p = (char *)args->name[i];
}
struct WordStar {
  BoxTd *name;
};
void keepStarMember(struct WordStar *args) {
  char *p;
  p = (char *)args->name;
}
void stripStarMember(struct WordStar *args, int i) {
  char *p;
  const char *q;
  p = (char *)args->name[i];
  q = (const char *)args->name[i];
  p = (char *)args->name[i][i];
}
struct WordStarTwo {
  BoxTd **name;
};
void stripStarTwoMember(struct WordStarTwo *args, int i, int j) {
  char *p;
  const char *q;
  p = (char *)args->name[i][j];
  q = (const char *)args->name[i][j];
  p = (char *)args->name[i];
  p = (char *)args->name;
}
void stripVolStarMember(struct WordVolStar *args, int i) {
  char *p;
  volatile char *q;
  p = (char *)args->name[i];
  q = (volatile char *)args->name[i];
}
void soonTd(SoonTd cmd) {
  char *p;
  p = (char *)cmd;
}
struct WordSoon {
  SoonTd name;
};
void keepSoonMember(struct WordSoon *args) {
  char *p;
  p = (char *)args->name;
}
typedef const char *SoonTd;
void tdInFn(void) {
  typedef const char *TdIn;
  TdIn cmd;
  char *p;
  p = (char *)cmd;
}
TdIn tdGone;
void keepTdOut(void) {
  char *p;
  p = (char *)tdGone;
}
const char *boxId(const char *cmd) {
  return cmd;
}
const char * const boxConstId(const char *cmd) {
  return cmd;
}
const char * volatile boxVolId(const char *cmd) {
  return cmd;
}
char * const bareConstId(char *cmd) {
  return cmd;
}
void stripConstId(const char *cmd) {
  char *p;
  const char *q;
  p = (char *)boxConstId(cmd);
  q = (const char *)boxConstId(cmd);
  p = (char *)boxVolId(cmd);
}
void keepConstId(char *cmd) {
  char *p;
  p = (char *)bareConstId(cmd);
}
char *bareId(char *cmd) {
  return cmd;
}
volatile char *volId(volatile char *cmd) {
  return cmd;
}
BoxTd boxTdId(BoxTd cmd) {
  return cmd;
}
void stripCall(const char *cmd) {
  char *p;
  p = (char *)boxId(cmd);
}
void keepCall(char *callRaw, const char *callHeld) {
  char *p;
  const char *q;
  volatile char *v;
  p = (char *)bareId(callRaw);
  q = (const char *)boxId(callHeld);
  v = (volatile char *)volId(callRaw);
}
void stripVolCall(volatile char *cmd) {
  char *p;
  p = (char *)volId(cmd);
}
const volatile char *bothId(const volatile char *cmd) {
  return cmd;
}
void stripBothCall(const volatile char *cmd) {
  char *p;
  volatile char *v;
  const char *c;
  p = (char *)bothId(cmd);
  v = (volatile char *)bothId(cmd);
  c = (const char *)bothId(cmd);
}
void keepBothCall(const volatile char *cmd) {
  const volatile char *p;
  p = (const volatile char *)bothId(cmd);
}
volatile char * volatile volAfterId(volatile char *cmd) {
  return cmd;
}
void stripVolAfter(volatile char *cmd) {
  char *p;
  p = (char *)volAfterId(cmd);
}
VolTd volTdId(VolTd cmd) {
  return cmd;
}
void stripVolTdCall(VolTd cmd) {
  char *p;
  volatile char *q;
  p = (char *)volTdId(cmd);
  q = (volatile char *)volTdId(cmd);
}
void soonVolCall(volatile char *cmd) {
  char *p;
  p = (char *)soonVolId(cmd);
}
volatile char *soonVolId(volatile char *cmd) {
  return cmd;
}
void soonCall(const char *cmd) {
  char *p;
  p = (char *)soonId(cmd);
}
const char *soonId(const char *cmd) {
  return cmd;
}
void stripTdCall(BoxTd cmd) {
  char *p;
  p = (char *)boxTdId(cmd);
}
void stripFp(const char *(*callFp)(void)) {
  char *p;
  const char *q;
  p = (char *)callFp();
  q = (const char *)callFp();
  p = (char *)callFp;
  p = (char *)(*callFp)();
  p = (char *)(callFp)();
  q = (const char *)(*callFp)();
  p = (char *)(**callFp)();
  p = (char *)(***callFp)();
  p = (char *)(**callFp);
  q = (const char *)(**callFp)();
  p = (char *)(*callFp);
}
void keepPlainFp(char *(*plainCallFp)(void)) {
  char *p;
  p = (char *)plainCallFp();
  p = (char *)(**plainCallFp)();
}
void keepBareFp(char * const (*bareCallFp)(void)) {
  char *p;
  p = (char *)bareCallFp();
}
void keepStarTwo(const char *(**starTwoFp)(void)) {
  char *p;
  const char *q;
  p = (char *)starTwoFp();
  p = (char *)(*starTwoFp)();
  p = (char *)(**starTwoFp)();
  p = (char *)(***starTwoFp)();
  q = (const char *)(**starTwoFp)();
}
void keepStarThree(const char *(***starThreeFp)(void)) {
  char *p;
  const char *q;
  p = (char *)starThreeFp();
  p = (char *)(*starThreeFp)();
  p = (char *)(**starThreeFp)();
  p = (char *)(***starThreeFp)();
  q = (const char *)(**starThreeFp)();
}
void keepStarFour(const char *(****starFourFp)(void)) {
  char *p;
  p = (char *)starFourFp();
  p = (char *)(**starFourFp)();
  p = (char *)(***starFourFp)();
}
void stripVolTwo(volatile char *(**volTwoFp)(void)) {
  char *p;
  volatile char *v;
  p = (char *)(**volTwoFp)();
  v = (volatile char *)(**volTwoFp)();
  p = (char *)volTwoFp();
}
void soonCallFp(SoonCallTd (*soonCallName)(void)) {
  char *p;
  p = (char *)soonCallName();
}
typedef const char *SoonCallTd;
void stripVolFp(volatile char *(*volCallFp)(void)) {
  char *p;
  volatile char *v;
  p = (char *)volCallFp();
  v = (volatile char *)volCallFp();
  p = (char *)(**volCallFp)();
  v = (volatile char *)(**volCallFp)();
}
void stripBothFp(const volatile char *(*bothCallFp)(void)) {
  char *p;
  volatile char *v;
  const char *c;
  const volatile char *q;
  p = (char *)bothCallFp();
  v = (volatile char *)bothCallFp();
  c = (const char *)bothCallFp();
  q = (const volatile char *)bothCallFp();
}
void stripBoxFp(BoxTd (*boxCallFp)(void)) {
  char *p;
  const char *q;
  p = (char *)boxCallFp();
  q = (const char *)boxCallFp();
}
void stripVolTdFp(VolTd (*volTdCallFp)(void)) {
  char *p;
  volatile char *v;
  p = (char *)volTdCallFp();
  v = (volatile char *)volTdCallFp();
}
void stripQualFp(const char * const (*qualCallFp)(void)) {
  char *p;
  const char *q;
  p = (char *)qualCallFp();
  q = (const char *)qualCallFp();
}
void stripHeldFp(const char *(* const heldCallFp)(void)) {
  char *p;
  p = (char *)heldCallFp();
}
void stripVolAfterFp(volatile char * volatile (*volAfterFp)(void)) {
  char *p;
  p = (char *)volAfterFp();
}
const char *(*fileCallFp)(void);
void stripFileFp(void) {
  char *p;
  const char *q;
  p = (char *)fileCallFp();
  q = (const char *)fileCallFp();
}
void stripInnerFp(const char *(*localCallFp)(void)) {
  const char *(*innerCallFp)(void) = localCallFp;
  char *p;
  p = (char *)innerCallFp();
}
void keepFpGone(void) {
  char *p;
  p = (char *)innerCallFp();
}
void soonAlias(VolSoon cmd) {
  char *p;
  p = (char *)cmd;
}
typedef VolTd VolSoon;
typedef VolTd VolAlias;
struct WordAliasStar {
  VolAlias *name;
};
void stripAliasMember(struct WordAliasStar *args, int i) {
  char *p;
  volatile char *q;
  p = (char *)args->name[i];
  q = (volatile char *)args->name[i];
}
void stripAlias(VolAlias cmd) {
  char *p;
  volatile char *v;
  p = (char *)cmd;
  v = (volatile char *)cmd;
}
void keepAliasStar(VolAlias *cmd) {
  char *p;
  p = (char *)cmd;
}
typedef BoxTd BoxAlias;
void stripBoxAlias(BoxAlias cmd) {
  char *p;
  const char *q;
  p = (char *)cmd;
  q = (const char *)cmd;
}
void aliasInFn(VolTd cmd) {
  typedef VolTd VolInAlias;
  VolInAlias aliasHeld = cmd;
  char *p;
  p = (char *)aliasHeld;
}
void keepAliasGone(void) {
  char *p;
  p = (char *)aliasHeld;
}
VolAlias volAliasId(VolAlias cmd) {
  return cmd;
}
void stripAliasCall(VolAlias cmd) {
  char *p;
  volatile char *v;
  p = (char *)volAliasId(cmd);
  v = (volatile char *)volAliasId(cmd);
}
void stripBoxIndex(BoxTd *cmd, int i) {
  char *p;
  const char *q;
  p = (char *)cmd[i];
  q = (const char *)cmd[i];
  p = (char *)cmd;
  p = (char *)cmd[i][i];
}
void stripVolIndex(VolTd *cmd, int i) {
  char *p;
  volatile char *v;
  p = (char *)cmd[i];
  v = (volatile char *)cmd[i];
}
void stripWritten(const char **cmd, int i) {
  char *p;
  const char *q;
  p = (char *)cmd[i];
  q = (const char *)cmd[i];
  p = (char *)cmd;
  p = (char *)cmd[i][i];
}
void stripVolWritten(volatile char **cmd, int i) {
  char *p;
  p = (char *)cmd[i];
}
void stripBothIndex(BothTd *cmd, int i) {
  char *p;
  p = (char *)cmd[i];
}
void stripAliasIndex(VolAlias *cmd, int i) {
  char *p;
  p = (char *)cmd[i];
}
void stripDeepIndex(const char ***cmd, int i, int j) {
  char *p;
  p = (char *)cmd[i][j];
  p = (char *)cmd[i];
}
const char **fileStars;
void stripFileIndex(int i) {
  char *p;
  p = (char *)fileStars[i];
  p = (char *)fileStars;
}
void stripObjConst(const char * const cmd) {
  char *p;
  const char *q;
  p = (char *)cmd;
  q = (const char *)cmd;
}
void stripObjVol(const char * volatile cmd) {
  char *p;
  p = (char *)cmd;
}
void keepObjBare(char * const cmd) {
  char *p;
  p = (char *)cmd;
}
void stripObjVolPointee(volatile char * const cmd) {
  char *p;
  volatile char *q;
  p = (char *)cmd;
  q = (volatile char *)cmd;
}
const char * const fileConstObj;
void stripFileObj(void) {
  char *p;
  const char *q;
  p = (char *)fileConstObj;
  q = (const char *)fileConstObj;
}
struct WordHold {
  const char * const name;
};
void keepHoldMember(struct WordHold *args) {
  char *p;
  const char *q;
  p = (char *)args->name;
  q = (const char *)args->name;
}
struct WordHoldVol {
  const char * volatile name;
};
void stripHoldVol(struct WordHoldVol *args) {
  char *p;
  const char *q;
  p = (char *)args->name;
  q = (const char *)args->name;
}
struct WordHoldVolChar {
  volatile char * const name;
};
void stripHoldVolPointee(struct WordHoldVolChar *args) {
  char *p;
  volatile char *q;
  p = (char *)args->name;
  q = (volatile char *)args->name;
}
struct WordBareHold {
  char * const name;
};
void keepBareHold(struct WordBareHold *args) {
  char *p;
  p = (char *)args->name;
}
void stripParenConst(const char (* const parenHeld)) {
  char *p;
  const char *q;
  p = (char *)parenHeld;
  q = (const char *)parenHeld;
}
void keepParenGone(void) {
  char *p;
  p = (char *)parenHeld;
}
void stripParenStar(const char (*cmd)) {
  char *p;
  const char *q;
  p = (char *)cmd;
  q = (const char *)cmd;
}
void stripParenName(const char *(cmd)) {
  char *p;
  const char *q;
  p = (char *)cmd;
  q = (const char *)cmd;
}
void keepParenBare(char (* const cmd)) {
  char *p;
  p = (char *)cmd;
}
void stripParenVol(const char (* volatile cmd)) {
  char *p;
  const char *q;
  p = (char *)cmd;
  q = (const char *)cmd;
}
void stripParenVolChar(volatile char (* const cmd)) {
  char *p;
  volatile char *q;
  p = (char *)cmd;
  q = (volatile char *)cmd;
}
const char (* const fileParenObj);
void stripFileParen(void) {
  char *p;
  const char *q;
  p = (char *)fileParenObj;
  q = (const char *)fileParenObj;
}
struct WordParen {
  const char (* const name);
};
void stripParenMember(struct WordParen *args) {
  char *p;
  const char *q;
  p = (char *)args->name;
  q = (const char *)args->name;
}
struct WordParenBare {
  char (* const name);
};
void keepParenMember(struct WordParenBare *args) {
  char *p;
  p = (char *)args->name;
}
void stripParenBlock(const char *cmd) {
  const char (* const localParen) = cmd;
  char *p;
  const char *q;
  p = (char *)localParen;
  q = (const char *)localParen;
}
void stripParenNest(const char ((* const cmd))) {
  char *p;
  const char *q;
  p = (char *)cmd;
  q = (const char *)cmd;
}
void stripParenArray(const char (*arr)[4]) {
  char *p;
  const char *q;
  p = (char *)arr;
  q = (const char *)arr;
}
void keepArrayBare(char (*arr)[4]) {
  char *p;
  p = (char *)arr;
}
void stripArrayVol(volatile char (*arr)[4]) {
  char *p;
  volatile char *q;
  p = (char *)arr;
  q = (volatile char *)arr;
}
void stripArrayDims(const char (*arr)[4][2]) {
  char *p;
  const char *q;
  p = (char *)arr;
  q = (const char *)arr;
}
const char (*fileArray)[4];
void stripFileArray(void) {
  char *p;
  const char *q;
  p = (char *)fileArray;
  q = (const char *)fileArray;
}
struct WordArray {
  const char (*name)[4];
};
void stripArrayMember(struct WordArray *args) {
  char *p;
  const char *q;
  p = (char *)args->name;
  q = (const char *)args->name;
}
struct WordArrayBare {
  char (*name)[4];
};
void keepArrayMember(struct WordArrayBare *args) {
  char *p;
  p = (char *)args->name;
}
void stripCommaTd(BoxTd commaTdLeft, commaTdRight) {
  char *p;
  const char *q;
  q = commaTdLeft;
  p = (char *)commaTdRight;
  q = (const char *)commaTdRight;
}
void stripCommaVolTd(VolTd volTdLeft, volTdRight) {
  char *p;
  volatile char *q;
  q = volTdLeft;
  p = (char *)volTdRight;
  q = (volatile char *)volTdRight;
}
void keepCommaBareTd(BareTd bareTdLeft, bareTdRight) {
  char *p;
  p = (char *)bareTdLeft;
  p = (char *)bareTdRight;
}
void stripCommaStarTd(BoxTd commaStarLeft, *commaStarRight, int i) {
  char *p;
  const char *q;
  q = commaStarLeft;
  p = (char *)commaStarRight[i];
  q = (const char *)commaStarRight[i];
  p = (char *)commaStarRight;
  p = (char *)commaStarRight[i][i];
}
void stripCommaVolStar(VolTd volStarLeft, *volStarRight, int i) {
  char *p;
  volatile char *v;
  v = volStarLeft;
  p = (char *)volStarRight[i];
  v = (volatile char *)volStarRight[i];
  p = (char *)volStarRight;
}
void keepCommaBareStar(BareTd bareStarLeft, *bareStarRight, int i) {
  char *p;
  p = (char *)bareStarLeft;
  p = (char *)bareStarRight[i];
}
void stripCommaParenTd(BoxTd parenTdLeft, (*parenTdRight), int i) {
  char *p;
  const char *q;
  q = parenTdLeft;
  p = (char *)parenTdRight[i];
  q = (const char *)parenTdRight[i];
  p = (char *)parenTdRight;
}
void stripCommaDeep(BoxTd deepTdLeft, **deepTdRight, int i, int j) {
  char *p;
  const char *q;
  q = deepTdLeft;
  p = (char *)deepTdRight[i][j];
  q = (const char *)deepTdRight[i][j];
  p = (char *)deepTdRight[i];
  p = (char *)deepTdRight;
}
BoxTd *fileStarA, *fileStarB;
void stripFileStar(int i) {
  char *p;
  const char *q;
  p = (char *)fileStarB[i];
  q = (const char *)fileStarB[i];
  p = (char *)fileStarB;
}
BoxTd fileTdA, fileTdB;
void stripFileTd(void) {
  char *p;
  const char *q;
  p = (char *)fileTdB;
  q = (const char *)fileTdB;
}
struct WordTdComma {
  BoxTd left, right;
};
void stripTdCommaMember(struct WordTdComma *args) {
  char *p;
  const char *q;
  p = (char *)args->right;
  q = (const char *)args->right;
}
struct WordTdCommaStar {
  BoxTd left, *right;
};
void stripTdCommaStar(struct WordTdCommaStar *args, int i) {
  char *p;
  const char *q;
  p = (char *)args->right[i];
  q = (const char *)args->right[i];
  p = (char *)args->right;
}
struct WordVolTdComma {
  VolTd left, right;
};
void stripVolTdComma(struct WordVolTdComma *args) {
  char *p;
  volatile char *v;
  p = (char *)args->right;
  v = (volatile char *)args->right;
}
struct WordBareTdComma {
  BareTd left, right;
};
void keepBareTdComma(struct WordBareTdComma *args) {
  char *p;
  p = (char *)args->right;
}
struct WordTdCommaDeep {
  BoxTd left, **right;
};
void stripTdCommaDeep(struct WordTdCommaDeep *args, int i, int j) {
  char *p;
  const char *q;
  p = (char *)args->right[i][j];
  q = (const char *)args->right[i][j];
  p = (char *)args->right[i];
  p = (char *)args->right;
}
struct WordTdParen {
  BoxTd (*name);
};
void stripTdParen(struct WordTdParen *args, int i) {
  char *p;
  const char *q;
  p = (char *)args->name[i];
  q = (const char *)args->name[i];
  p = (char *)args->name;
}
struct WordVolTdParen {
  VolTd (*name);
};
void stripVolTdParen(struct WordVolTdParen *args, int i) {
  char *p;
  volatile char *v;
  p = (char *)args->name[i];
  v = (volatile char *)args->name[i];
  p = (char *)args->name;
}
struct WordBareTdParen {
  BareTd (*name);
};
void keepBareTdParen(struct WordBareTdParen *args, int i) {
  char *p;
  p = (char *)args->name[i];
}
struct WordTdParenComma {
  BoxTd left, (*right);
};
void stripTdParenComma(struct WordTdParenComma *args, int i) {
  char *p;
  const char *q;
  q = args->left;
  p = (char *)args->right[i];
  q = (const char *)args->right[i];
  p = (char *)args->right;
}
struct WordTdParenArr {
  BoxTd (*name)[4];
};
void keepTdParenArr(struct WordTdParenArr *args) {
  char *p;
  p = (char *)args->name;
}
void stripCommaParam(const char *commaLeft, *commaRight) {
  char *p;
  const char *q;
  q = commaLeft;
  p = (char *)commaRight;
  q = (const char *)commaRight;
}
void stripCommaVol(volatile char *volLeft, *volRight) {
  char *p;
  volatile char *q;
  q = volLeft;
  p = (char *)volRight;
  q = (volatile char *)volRight;
}
void keepCommaBare(char *bareLeft, *bareRight) {
  char *p;
  p = (char *)bareLeft;
  p = (char *)bareRight;
}
void keepCommaPtr(char * const heldLeft, *heldRight) {
  char *p;
  p = (char *)heldLeft;
  p = (char *)heldRight;
}
void stripCommaHeld(const char *heldShare, * const heldSecond) {
  char *p;
  const char *q;
  q = heldShare;
  p = (char *)heldSecond;
  q = (const char *)heldSecond;
}
void stripCommaParen(const char (*parenLeft), (*parenRight)) {
  char *p;
  const char *q;
  q = parenLeft;
  p = (char *)parenRight;
  q = (const char *)parenRight;
}
void stripCommaIndex(const char *idxLeft, **idxRight, int i) {
  char *p;
  const char *q;
  q = idxLeft;
  p = (char *)idxRight[i];
  q = (const char *)idxRight[i];
  p = (char *)idxRight;
}
const char *fileCommaA, *fileCommaB;
void stripFileComma(void) {
  char *p;
  const char *q;
  p = (char *)fileCommaB;
  q = (const char *)fileCommaB;
}
struct WordComma {
  const char *left, *right;
};
void stripCommaMember(struct WordComma *args) {
  char *p;
  const char *q;
  p = (char *)args->right;
  q = (const char *)args->right;
}
struct WordCommaBare {
  char *left, *right;
};
void keepCommaMember(struct WordCommaBare *args) {
  char *p;
  p = (char *)args->right;
}
void keepConst(const char *cmd) {
  const char *p;
  int n;
  p = (const char *)cmd;
  n = (int)sizeof(char *);
}
void filePeek(FILE *fp) {
  int n;
  n = fp->flags;
  n = *fp;
}
void fileKeep(FILE *fp) {
  int n;
  n = fclose(fp);
}
int div0 = 1 / 0;
int mod0 = 1 % 0u;
int div1 = 1 / 1;
int notFloat = 1 / 0.0;
int hexWide = 0x80000000;
int hexFit = 0x7FFFFFFF;
int hexU = 0x80000000u;
int shiftWide = hexWide << 64;
int shiftNeg = hexWide >> -1;
int shiftOk = hexWide << 1;
#define STR(x) #x
#define CAT(a, b) a ## b
#define MSG "a # b"
#define PLAIN 1
#define INC(x) x + 1
#define PAREN(x) ((x) + 1)
#define GLUE(x) #x ## y
#define BOTH(x) #x x
#define MAX(a, b) ((a) > (b) ? (a) : (b))
#define MACRO_NAMES_MUST_STAY_DISTINCT_AAA 1
#define MACRO_NAMES_MUST_STAY_DISTINCT_BBB 2
int hideFile;
void hides(int hideParam) {
  int hideParam;
  int hideFile;
  {
    int hideFile;
  }
  for (int hideFile = 0; hideFile < 1; hideFile = hideFile + 1) {
  }
}
int hideParenFile;
void hideParenObj(void) {
  int (hideParenFile);
}
void hideParenWrap(void) {
  int hideWrap;
  {
    int ((hideWrap));
  }
}
void hideParenStar(int hideStar) {
  int (*hideStar);
}
void hideParenPtr(void) {
  int hidePtr;
  {
    int *(hidePtr);
  }
}
void hideParenFor(void) {
  int hideFor;
  for (int (hideFor) = 0;;) {
  }
}
void hideParenArr(void) {
  int hideArr;
  {
    int (hideArr)[2];
  }
}
void hideParenFn(void) {
  int hideFnDecl;
  {
    int (hideFnDecl)(void);
  }
}
int hideArg;
void hideParenArg(int (hideArg)) {
  (void)hideArg;
}
int hideArgWrap;
void hideParenArgWrap(int ((hideArgWrap))) {
  (void)hideArgWrap;
}
int hideArgStar;
void hideParenArgStar(int (*hideArgStar)) {
  (void)hideArgStar;
}
int hideArgOut;
void hideParenArgOut(int *(hideArgOut)) {
  (void)hideArgOut;
}
int hideArgArr;
void hideParenArgArr(int (hideArgArr)[2]) {
  (void)hideArgArr;
}
int hideArgIn;
void hideParenArgIn(int (hideArgIn[2])) {
  (void)hideArgIn;
}
int hideArgFp;
void hideParenArgFp(int (*hideArgFp)(void)) {
  (void)hideArgFp;
}
int hideArgProto;
void hideParenProto(int (hideArgProto));
int hideArgFn;
void hideParenArgFn(int (hideArgFn)(void)) {
  (void)hideArgFn;
}
int hideArgFnWrap;
void hideParenArgFnWrap(int ((hideArgFnWrap))(void)) {
  (void)hideArgFnWrap;
}
int hideArgFnProto;
void hideFnProto(int (hideArgFnProto)(void));
int hideArgFnIn;
void hideParenArgFnIn(int (hideArgFnIn(void))) {
  (void)hideArgFnIn;
}
int hideArgFnDeep;
void hideParenArgFnDeep(int ((hideArgFnDeep(void)))) {
  (void)hideArgFnDeep;
}
int hideKnrObj;
int knrHideObj(hideKnrObj)
  int hideKnrObj;
{
  return hideKnrObj;
}
int hideKnrParen;
int knrHideParen(hideKnrParen)
  int (hideKnrParen);
{
  return hideKnrParen;
}
struct hideTag;
struct hideTag *hideTagUse;
void hideTagFn(void) {
  struct hideTag { int n; };
}
enum hideEnum;
enum hideEnum *hideEnumUse;
void hideEnumFn(void) {
  enum hideEnum { hideEnumA };
}
union hideUnion;
union hideUnion *hideUnionUse;
void hideUnionFn(void) {
  union hideUnion { int n; };
}
void commaEnum(void) {
  enum hideEnum commaEnA, *commaEnB, *commaEnLead, commaEnObj;
  commaEnB = 0;
  commaEnObj = 0;
}
void commaUnion(void) {
  union hideUnion commaUnA, *commaUnB, *commaUnLead, commaUnObj;
  commaUnB = 0;
  commaUnObj = 0;
}
void parenRecord(void) {
  struct Pair (*parenStIn) = 0;
  struct Pair *(parenStOut) = 0;
  struct Pair *((parenStNest)) = 0;
  struct Pair (parenStBare);
  parenStBare = 0;
  struct Pair (parenStArr)[4];
  parenStArr = 0;
  union hideUnion *(parenUnOut) = 0;
  enum hideEnum *(parenEnOut) = 0;
}
struct hideTagSame;
struct hideTagSame;
struct hideTagSame *hideTagSameUse;
struct hideTagQuiet;
void hideTagQuietFn(void) {
  struct hideTagQuiet *hideTagQuietPtr;
}
typedef int HideTd;
HideTd (tdExtParen) = 1;
HideTd (tdExtParen) = 2;
static HideTd (tdStatObj) = 1;
static HideTd (tdStatObj) = 2;
HideTd (tdFnTd)(void) { return 0; }
HideTd (tdFnTd)(void) { return 1; }
HideTd ((tdFnWrap))(void) { return 0; }
HideTd ((tdFnWrap))(void) { return 1; }
static HideTd (tdFnStat)(void) { return 0; }
static HideTd (tdFnStat)(void) { return 1; }
HideTd (tdFnNest(void)) { return 0; }
HideTd (tdFnNest(void)) { return 1; }
static HideTd ((tdFnStatDeep(void))) { return 0; }
static HideTd ((tdFnStatDeep(void))) { return 1; }
EarlyTd (earlyFn)(void) { return 0; }
typedef int EarlyTd;
EarlyTd (earlyFn)(void) { return 1; }
int hideTdObj;
void hideTdFn(HideTd (hideTdObj)) {
  (void)hideTdObj;
}
int hideTdWrap;
void hideTdWrapFn(HideTd ((hideTdWrap))) {
  (void)hideTdWrap;
}
int hideTdStar;
void hideTdStarFn(HideTd (*hideTdStar)) {
  (void)hideTdStar;
}
int hideTdOut;
void hideTdOutFn(HideTd *(hideTdOut)) {
  (void)hideTdOut;
}
int hideTdArr;
void hideTdArrFn(HideTd (hideTdArr)[2]) {
  (void)hideTdArr;
}
int hideTdFp;
void hideTdFpFn(HideTd (hideTdFp)(void)) {
  (void)hideTdFp;
}
int hideTdIn;
void hideTdInFn(HideTd (hideTdIn(void))) {
  (void)hideTdIn;
}
int hideTdLocal;
void hideTdLocalFn(void) {
  HideTd (hideTdLocal);
}
int hideTdFor;
void hideTdForFn(void) {
  for (HideTd (hideTdFor) = 0;;) {
    break;
  }
}
void hideTdLateFn(LateTd (hideTdLate)) {
  (void)hideTdLate;
}
typedef int LateTd;
void hideTdMiss(NotATypedef (hideTdMissName)) {
  (void)hideTdMissName;
}
int hideTdBlock;
void hideTdBlockFn(void) {
  typedef int BlockTd;
  BlockTd (hideTdBlock);
}
int hideTdInBlock;
void hideTdInBlockFn(void) {
  {
    typedef int InTd;
    InTd (hideTdInBlock);
  }
}
int hideTdNest;
void hideTdNestFn(void) {
  {
    typedef int NestTd;
  }
  NestTd (hideTdNest);
}
int hideTdDeep;
void hideTdDeepFn(HideTd ((hideTdDeep(void)))) {
  (void)hideTdDeep;
}
typedef void (*HideFnTd)(int);
int hideFnTdObj;
void hideFnTdFn(HideFnTd (hideFnTdObj)) {
  (void)hideFnTdObj;
}
typedef int (HideParenTd);
int hideParenTdObj;
void hideParenTdFn(HideParenTd (hideParenTdObj)) {
  (void)hideParenTdObj;
}
typedef int (*HideArrTd)[4];
int hideArrTdObj;
void hideArrTdFn(HideArrTd (hideArrTdObj)) {
  (void)hideArrTdObj;
}
typedef int (*(HideWrapTd))(void);
int hideWrapTdObj;
void hideWrapTdFn(HideWrapTd (hideWrapTdObj)) {
  (void)hideWrapTdObj;
}
typedef int (HideInsideTd(void));
int hideInsideTdObj;
void hideInsideTdFn(HideInsideTd (hideInsideTdObj)) {
  (void)hideInsideTdObj;
}
int hideInsideWrapObj;
typedef int ((HideInsideWrap(void)));
void hideInsideWrapFn(HideInsideWrap (hideInsideWrapObj)) {
  (void)hideInsideWrapObj;
}
int laterFirstObj;
typedef int LaterFirst, LaterSecond;
void laterFirstFn(LaterFirst (laterFirstObj)) {
  (void)laterFirstObj;
}
int laterStarObj;
typedef int *LaterStarA, *LaterStarB;
void laterStarFn(LaterStarA (laterStarObj)) {
  (void)laterStarObj;
}
int laterParenObj;
typedef int (LaterParenA), (LaterParenB);
void laterParenFn(LaterParenB (laterParenObj)) {
  (void)laterParenObj;
}
int laterNestObj;
typedef int LaterKept, (LaterNest(void));
void laterNestFn(LaterNest (laterNestObj)) {
  (void)laterNestObj;
}
int laterFnObj;
typedef int (LaterA(void)), (LaterB(void));
void laterFnBFn(LaterB (laterFnObj)) {
  (void)laterFnObj;
}
#define MACRO_NAME_CLASH 1
int MACRO_NAME_CLASH;
#define IDENT_DISTINCT_FROM_MACRO_NAME_AAA 1
int IDENT_DISTINCT_FROM_MACRO_NAME_BBB;
#define FN_CLASH 1
void FN_CLASH(void);
#define TAG_CLASH 1
struct TAG_CLASH {
  int n;
};
struct TAG_CLASH tagClashUse;
#define PAREN_MACRO 1
void parenMacro(void) {
  int (PAREN_MACRO);
}
#define PAREN_WRAP 1
void parenWrap(void) {
  int ((PAREN_WRAP));
}
#define PAREN_STAR 1
void macroParenStar(void) {
  int (*PAREN_STAR);
}
#define PAREN_OUT 1
void parenOut(void) {
  int *(PAREN_OUT);
}
#define PAREN_ARR 1
void parenArr(void) {
  int (PAREN_ARR)[2];
}
#define PAREN_FN 1
void parenFnMacro(void) {
  int (PAREN_FN)(void);
}
#define PAREN_FN_WRAP 1
void parenFnWrapMacro(void) {
  int ((PAREN_FN_WRAP))(void);
}
#define PAREN_FN_IN 1
void parenFnInMacro(void) {
  int (PAREN_FN_IN(void));
}
#define PAREN_FN_DEEP 1
void parenFnDeepMacro(void) {
  int ((PAREN_FN_DEEP(void)));
}
typedef int SameType;
typedef int SameType;
typedef int (DupParenTd);
typedef int (DupParenTd);
typedef void (*DupFnTd)(int);
typedef void (*DupFnTd)(int);
typedef int (*DupArrTd)[4];
typedef int (*DupArrTd)[4];
typedef int (*(DupWrapTd))(void);
typedef int (*(DupWrapTd))(void);
typedef int (DupInsideTd(void));
typedef int (DupInsideTd(void));
typedef int ((DupInsideWrap(void)));
typedef int ((DupInsideWrap(void)));
typedef int (DupListTd), (DupListTd);
typedef int DupPlain, DupPlain;
typedef int *DupStar, *DupStar;
typedef int DupOne, DupTwo;
typedef int TYPEDEF_NAMES_MUST_BE_DISTINCT_AAA;
typedef int TYPEDEF_NAMES_MUST_BE_DISTINCT_BBB;
#define SEMI(x) foo(x);
#define NOSEMI(x) foo(x)
#not a directive
void nestedCase(int x) {
  switch (x) {
    case 1:
      {
        case 2:
          break;
      }
      break;
    default:
      break;
  }
}
void nestedSwitch(int x, int y) {
  switch (x) {
    case 1:
      switch (y) {
        case 2:
          break;
        default:
          break;
      }
      break;
    default:
      break;
  }
}
char *mut = "hi";
const char *quietLit = "hi";
char const *alsoQuiet = "hi";
char * const alsoMut = "hi";
char buf[] = "hi";
char *commaA, *commaB = "hi";
const char *commaC, *commaD = "hi";
char *commaE, commaF = "hi";
char *commaG, * const commaH = "hi";
char *commaK = commaA, *commaL = "hi";
void laterLit(void) {
  char *laterMut;
  const char *laterQuiet;
  laterMut = "hi";
  laterQuiet = "hi";
  char *commaI, *commaJ;
  commaJ = "hi";
  for (char *commaForA, *commaForB = "hi";;) {
    commaForA = "ho";
  }
}
void forLit(int forIfN) {
  for (char *forMut = "hi";;) {
    forMut = "ho";
  }
  forMut = "x";
  for (const char *forQuiet = "hi";;) {
  }
  for (char forBuf[] = "hi";;) {
  }
  for (char * const forPtr = "hi";;) {
  }
  for (char *(forWrap) = "hi";;) {
    forWrap = "ho";
  }
  for (char *forBare = "hi";;)
    forBare = "ho";
  forBare = "z";
  for (char *forNest = "hi";;)
    for (int forSkip = 0;;)
      forNest = "ho";
  forNest = "z";
  for (char *forElse = "hi";;)
    if (forIfN)
      forElse = "ho";
    else
      forElse = "x";
  forElse = "z";
  for (char *forBraceElse = "hi";;)
    if (forIfN) {
      char *forBraceHide = "no";
      forBraceElse = "ho";
    } else
      forBraceElse = "x";
  forBraceElse = "z";
  forBraceHide = "z";
}
typedef char CtdChar;
CtdChar *ctdMut = "hi";
const CtdChar *ctdQuiet = "hi";
CtdChar const *ctdAlso = "hi";
CtdChar ctdArr[] = "hi";
CtdChar * const ctdHold = "hi";
CtdChar *ctdCommaA, *ctdCommaB = "hi";
typedef const char CtdConst;
CtdConst *ctdConst = "hi";
typedef char *CtdPtr;
CtdPtr ctdPtr = "hi";
CtdPtr *ctdStar = "hi";
typedef const char *CtdCptr;
CtdCptr ctdCptr = "hi";
void envTdFn(void) {
  CtdPtr envFromCtd;
  CtdPtr envFromCopy;
  envFromCtd = getenv("A");
  envFromCopy = envFromCtd;
  CtdChar *envFromChar;
  envFromChar = getenv("B");
}
void envTdQuiet(void) {
  CtdCptr envFromC;
  envFromC = getenv("A");
}
void envTdEarly(void) {
  EnvEarly *envEarly;
  envEarly = getenv("A");
}
typedef char *EnvEarly;
void envTdBlock(void) {
  typedef char *EnvBlock;
  EnvBlock envBlock;
  envBlock = getenv("A");
}
EnvBlock envBlockOut;
void envTdLeak(void) {
  envBlockOut = getenv("A");
}
void envParenFn(void) {
  char *(envParenOut);
  envParenOut = getenv("A");
  char *envParenCopy;
  envParenCopy = envParenOut;
  char (*envParenIn);
  envParenIn = getenv("B");
  char *((envParenNest));
  envParenNest = getenv("C");
  const char *(envParenQuiet);
  envParenQuiet = getenv("D");
  char (envParenBare);
  envParenBare = getenv("E");
}
void envParenInitFn(void) {
  char *(envParenInit) = getenv("F");
  char *envParenInitCopy;
  envParenInitCopy = envParenInit;
  char *((envParenInitNest)) = getenv("G");
  char (*envParenInitIn) = getenv("H");
  char ((*envParenInitDeep)) = getenv("M");
  const char *(envParenInitQ) = getenv("I");
}
void envParenGroupFn(void) {
  char *(envParenGroup);
  (envParenGroup) = getenv("K");
}
void envParenThruFn(void) {
  char envParenByte;
  char *envParenThru = &envParenByte;
  *(envParenThru) = getenv("J");
  (*envParenThru) = getenv("L");
}
typedef char * const CtdPconst;
CtdPconst ctdPc = "hi";
const CtdPtr ctdOnPtr = "hi";
CtdPtr ctdRepA, CtdPtr ctdRepB = "hi";
CtdPtr ctdShareA, ctdShareB = "hi";
typedef char **CtdPP;
CtdPP ctdPP = "hi";
typedef CtdChar *CtdFromChar;
CtdFromChar ctdFrom = "hi";
typedef CtdChar CtdAlias;
CtdAlias *ctdAlias = "hi";
typedef const CtdChar CtdAliasConst;
CtdAliasConst *ctdAliasConst = "hi";
typedef CtdChar const *CtdFromAlso;
CtdFromAlso ctdFromAlso = "hi";
typedef CtdConst *CtdFromConst;
CtdFromConst ctdFromConst = "hi";
typedef CtdPtr CtdPtrAlias;
CtdPtrAlias ctdPtrAlias = "hi";
typedef const CtdPtr CtdHeld;
CtdHeld ctdHeld = "hi";
typedef CtdCptr CtdCptrAlias;
CtdCptrAlias ctdCptrAlias = "hi";
typedef CtdPtr *CtdTooFar;
CtdTooFar ctdTooFar = "hi";
typedef CtdChar **CtdTwo;
CtdTwo ctdTwo = "hi";
CtdChar *ctdCommaHoldA, * const ctdCommaHoldB = "hi";
const CtdPtr ctdCommaKeptA, ctdCommaKeptB = "hi";
CtdAlias *ctdCommaAlA, *ctdCommaAlB = "hi";
CtdChar *ctdCommaPlainA, ctdCommaPlainB = "hi";
CtdPtr ctdCommaDeepA, *ctdCommaDeepB = "hi";
CtdCptr ctdCommaCpA, ctdCommaCpB = "hi";
const CtdChar *ctdCommaCqA, *ctdCommaCqB = "hi";
int ctdCommaSkip, CtdChar *ctdCommaWritten = "hi";
CtdEarly *ctdEarly = "hi";
typedef char CtdEarly;
typedef signed char CtdSigned;
CtdSigned *ctdSigned = "hi";
typedef char CtdArr[4];
CtdArr *ctdArrStar = "hi";
void ctdFn(CtdChar *ctdP) {
  ctdP = "hi";
  CtdChar *ctdLater;
  ctdLater = "ho";
  for (CtdChar *ctdLoop = "hi";;) {
    ctdLoop = "x";
  }
  typedef char CtdBlock;
  CtdBlock *ctdIn = "hi";
}
CtdBlock *ctdOut = "hi";
void ctdPtrFn(void) {
  CtdPtr ctdKeep;
  ctdKeep = "hi";
  typedef char *CtdInPtr;
  CtdInPtr ctdInPtr = "hi";
}
CtdInPtr ctdInLeak = "hi";
void ctdChainFn(void) {
  CtdFromChar ctdFromLater;
  ctdFromLater = "ho";
  typedef char CtdLocal;
  typedef CtdLocal *CtdLocalPtr;
  CtdLocalPtr ctdLocalUse = "hi";
  for (CtdChar *ctdForA, *ctdForB = "hi";;) {
  }
  for (CtdPtr ctdForP, ctdForQ = "hi";;) {
  }
}
CtdLocalPtr ctdLocalLeak = "hi";
char *(ctdParen) = "hi";
char (*ctdParenStar) = "hi";
char *((ctdParenDeep)) = "hi";
const char *(ctdParenQuiet) = "hi";
char (ctdParenArr)[] = "hi";
CtdChar *(ctdParenTd) = "hi";
CtdPtr (ctdParenPtr) = "hi";
void ctdParenFn(void) {
  char *(ctdParenLater);
  ctdParenLater = "ho";
  for (char *(ctdParenFor) = "hi";;) {
    ctdParenFor = "ho";
  }
  for (const char *(ctdParenForQ) = "hi";;) {
  }
}
void ctdParenParam(char *(ctdParenP), char (*ctdParenPs), CtdPtr (ctdParenPtd)) {
  ctdParenP = "hi";
  ctdParenPs = "ho";
  ctdParenPtd = "x";
}
void ctdParenParamQ(const char *(ctdParenPq)) {
  ctdParenPq = "hi";
}
void pre31(void) {
  int i = 0;
  int pre = MAX(i++, 1);
  int preQuiet = MAX(i, 1);
}
void side(void) {
  int a = 0;
  int b = 0;
  if (a && b++) {
    a = 0;
  }
  if (a && b == 1) {
    a = 0;
  }
  if (a || b) {
    a = 0;
  }
  if (a = b) {
    a = 0;
  }
  a = b;
  a = b = 1;
  int used = (a = b) + 1;
  (a = b) + 1;
  sizeof(a);
  sizeof(b++);
  sizeof(int);
}
void dead(int c) {
  int n = c;
  if (0) {
    n = 5;
  }
  while (1) {
    break;
  }
  for (; 0;) {
    break;
  }
  for (float step = 0.0f; step < 1.0f; step = step + 0.1f) {
    break;
  }
  if (c) {
    return;
  } else {
    return;
  }
  n = 2;
}
void io(void) {
  char ch = getchar();
  int inch = getchar();
  char *p = 0;
  ch = getchar();
  inch = getchar();
  p = getchar();
  int keptRead;
  char copied;
  keptRead = inch;
  copied = keptRead;
}
void sized(int buf[static 4]) {
  /* ??< */
  buf[0] = 0;
}
inline void bare(void) {
}
static inline void kept(void) {
}
void onBool(int a, int b) {
  switch (a == b) {
    case 0:
      break;
    default:
      break;
  }
  switch (a == b + 1) {
    case 0:
      break;
    default:
      break;
  }
  switch (a + (b == 1)) {
    case 0:
      break;
    default:
      break;
  }
  switch (a == b ? 1 : 0) {
    case 0:
      break;
    default:
      break;
  }
  switch (a) {
    case 1:
      break;
    default:
      break;
  }
}
const char *hexEnd = "\x41";
const char *hexOk = "\x41Z";
const char *octLong = "\1234";
const char *octOk = "\123";
/* see // inside */
// has /*
// spliced \
int spliceSink;
#if 2
#elif 3
#endif
#if 2 + 0
#endif
#if 1 + 0
#endif
#if 2 / 2
#endif
#if 1 / 0
#endif
#if -1
#endif
#if 1 + 1 + 1
#endif
#if 2 + 3 * 0
#endif
#if ((2))
#endif
#if 1 + 0 + 0
#endif
#if 8 / 4 / 2
#endif
#if 5 - 2 - 3
#endif
#if 7 - 3 * 2
#endif
#if (2 + 3) * 0
#endif
#if (0)
#endif
#if (1)
#endif
#if 1 / 0 + 1
#endif
#if 1 + 1 / 0
#endif
#if 1 << 2
#endif
#if 4 >> 2 - 1
#endif
#if -(1 << 2)
#endif
#if 4 >> 2
#endif
#if 4 >> 2 >> 1
#endif
#if 1 << 0
#endif
#if 1 << 64
#endif
#if 1 << -1
#endif
#if -1 << 1
#endif
#if 1 & 2 | 4
#endif
#if 7 ^ 1 & 1
#endif
#if 3 & 3 & 2
#endif
#if 2 << 1 & 1
#endif
#if 3 & 1
#endif
#if 1 ^ 1
#endif
#if 1 | 0
#endif
#if 3 && 2
#endif
#if 1 || 2
#endif
#if 1 ? 2 : 3
#endif
#if 0 ? 1 : 1 ? 4 : 5
#endif
#if 1 ? 0 ? 4 : 5 : 2
#endif
#if 0 ? 4 : 1
#endif
#if 2 | 0 ? 0 : 1
#endif
#if 1 ? 0 : 4
#endif
#if ~0
#endif
#if ~~0
#endif
#if ~-1
#endif
#if ~0 + 1
#endif
#if 1, 2, 4
#endif
#if 1 ? 0 : 2, 3
#endif
#if 1 ? 2, 3 : 0
#endif
#if 2, 0
#endif
#if 2, 1
#endif
#if (1, 0)
#endif
#if (1 < 2 < 3) + 1
#endif
#if (2 > 1) + 3
#endif
#if (1 <= 1) + 4
#endif
#if (2 >= 1) + 4
#endif
#if (2 == 2) + 3
#endif
#if (1 != 0) + 3
#endif
#if 1 < 2 + 3
#endif
#if 1 <= 2 << 1
#endif
#if 1 == 2 + 3
#endif
#if (2 == 1 < 2) + 1
#endif
#if 1 > 2
#endif
#if 2 != 2
#endif
#if 3 >= 4
#endif
#if !0 + 3
#endif
#if (3 && 2) + 3
#endif
#if (1 || 0) + 3
#endif
#if (0 && 1 || 1) + 1
#endif
#if !2
#endif
#if !!2
#endif
#if 0 && 3
#endif
#if 0 || 0
#endif
#define citeTwo 2
#if citeTwo
#endif
#define citeTwo 0
#if citeTwo
#endif
#undef citeTwo
#if citeTwo
#endif
#define citeSum 1-1
#if 5*citeSum
#endif
#define citeInner 3
#define citeOuter citeInner
#if citeOuter
#endif
#define citeLoop citeLoop
#if citeLoop
#endif
#define citeFn(x) 2
#if citeFn(2)
#endif
#if 'A'
#endif
#if 'A' - 65
#endif
#if 'A' - 64
#endif
#if '\n'
#endif
#if '\n' - 10
#endif
#if '\n' - 9
#endif
#if '\''
#endif
#if '\0'
#endif
#if 'AB'
#endif
#if (0 && (1 / 0)) + 3
#endif
#if (1 || (1 / 0)) + 3
#endif
#if (1 && (1 / 0)) + 3
#endif
#if (0 || (1 / 0)) + 3
#endif
#if (0 && (1 << -1)) + 3
#endif
#if (1 || (-1 << 1)) + 3
#endif
#if (0 && (1 << 63)) + 3
#endif
#if (1 && (1 << -1)) + 3
#endif
#if (0 || (-1 << 1)) + 3
#endif
#if (0 ? (1 / 0) : 3) + 1
#endif
#if (1 ? 3 : (1 / 0)) + 1
#endif
#if (0 ? (1 << -1) : 3) + 1
#endif
#if (1 ? 3 : (1 << 63)) + 1
#endif
#if (1 ? (1 / 0) : 3) + 1
#endif
#if (0 ? 3 : (1 / 0)) + 1
#endif
#if (0 ? citeBare : 4) + 1
#endif
#if (1 ? 4 : citeBare) + 1
#endif
#if (0 && 1 / 0 + 3) + 4
#endif
#if (1 || 1 / 0 + 3) + 4
#endif
#if (0 && 1 / 0 * 2) + 4
#endif
#if (0 && 1 / 0 << 2) + 4
#endif
#if (0 && 1 / 0 | 2) + 4
#endif
#if (0 && 1 / 0 < 2) + 4
#endif
#if (1 && 1 / 0 + 3) + 4
#endif
#if (0 || 1 / 0 + 3) + 4
#endif
#if (0 && 1 / 0 + citeBare) + 4
#endif
#if '\t'
#endif
#if '\t' - 9
#endif
#if '\t' - 8
#endif
#if '\101'
#endif
#if '\101' - 65
#endif
#if '\101' - 64
#endif
#if '\x41'
#endif
#if '\x41' - 65
#endif
#if '\x41' - 64
#endif
#if '\x'
#endif
#if '\8'
#endif
#if defined(citeInner) * 3
#endif
#if defined citeInner * 3
#endif
#if defined(citeFn) * 3
#endif
#if defined(citeInner) - 1
#endif
#if defined(citeTwo) - 1
#endif
#if defined(citeTwo) + 1
#endif
#if defined(citeNever) + 2
#endif
#if defined(citeNever) * 3
#endif
#if defined(citeNever) - 1
#endif
#if 0
#elif defined(citeInner) * 3
#endif
#include "later.h"
#if 0
"""
  let openHdr = """
int exposed;
"""
  let lateHdr = """
#include "a.h"
#ifndef LATE_H
#define LATE_H
int x;
#endif
"""
  let guardHdr = """
/* lead comment */
#ifndef GUARD_H
#define GUARD_H
char x;
#ifndef INNER
#define INNER
char y;
#endif
#endif
"""
  let onceHdr = """
#pragma once
char kept;
"""
  const expect = [
    ("2.1", 13), ("2.2", 2), ("2.4", 4), ("2.6", 1), ("2.7", 7), ("3.1", 2), ("3.2", 1), ("4.1", 5), ("4.2", 1), ("4.10", 2), ("5.1", 2), ("5.2", 45), ("5.3", 51), ("5.4", 2), ("5.5", 13), ("5.6", 22), ("5.7", 2), ("5.8", 34), ("5.9", 30), ("6.1", 2), ("6.2", 1),
    ("7.1", 1), ("7.2", 1), ("7.3", 1), ("7.4", 61),
    ("8.1", 1), ("8.2", 7), ("8.3", 2), ("8.6", 16), ("8.7", 2), ("8.10", 1), ("8.11", 1), ("8.12", 2), ("8.14", 2), ("9.1", 4), ("9.2", 2), ("9.4", 2), ("9.5", 1), ("11.1", 3), ("11.3", 1), ("11.4", 26), ("11.5", 1), ("11.6", 3), ("11.7", 3), ("11.8", 115), ("11.9", 70), ("12.2", 19), ("12.3", 7), ("12.5", 6), ("13.1", 1), ("13.2", 2), ("13.4", 19), ("13.5", 26), ("13.6", 1), ("14.1", 1), ("14.3", 73), ("14.4", 41),
    ("15.1", 6), ("15.2", 3), ("15.3", 2), ("15.4", 1),
    ("15.5", 3), ("15.6", 11), ("15.7", 2), ("16.2", 1), ("16.3", 6), ("16.4", 1), ("16.5", 1),
    ("16.6", 1), ("16.7", 2), ("17.1", 1), ("17.2", 1), ("17.4", 1), ("17.6", 1), ("17.7", 3), ("17.8", 29), ("18.2", 2), ("18.4", 778), ("18.5", 47), ("18.6", 80), ("18.7", 2), ("18.8", 3), ("19.2", 6),
    ("20.1", 1), ("20.2", 1), ("20.3", 1), ("20.4", 1), ("20.5", 3), ("20.7", 2),
    ("20.10", 4), ("20.11", 1),
    ("20.12", 1), ("20.13", 1),
    ("20.14", 1), ("20.8", 60), ("21.1", 2), ("21.3", 5), ("21.4", 1), ("21.5", 1), ("21.6", 17),
    ("21.7", 1), ("21.8", 245), ("21.9", 1), ("21.10", 1),
    ("21.11", 1), ("21.12", 1), ("21.19", 20), ("21.20", 2), ("22.2", 1), ("22.5", 2), ("22.6", 2),
    ("CON36-C", 1), ("DCL16-C", 1), ("DCL31-C", 3), ("DCL37-C", 2), ("DCL38-C", 2), ("DCL40-C", 2), ("DCL41-C", 1), ("ENV30-C", 474), ("ENV33-C", 1), ("ENV34-C", 2),
    ("ERR33-C", 2), ("ERR34-C", 1), ("EXP30-C", 2), ("EXP33-C", 4), ("EXP34-C", 3), ("EXP37-C", 2), ("EXP44-C", 3), ("EXP45-C", 6), ("FIO30-C", 2), ("FIO34-C", 3), ("FIO46-C", 2), ("FLP30-C", 1), ("INT33-C", 160), ("INT34-C", 19), ("INT36-C", 26),
    ("MEM30-C", 3), ("MEM34-C", 1),
    ("MSC17-C", 2), ("MSC24-C", 4),
    ("MSC30-C", 1), ("MSC37-C", 1), ("PRE06-C", 2), ("PRE11-C", 1), ("PRE31-C", 1), ("PRE32-C", 1), ("STR31-C", 1), ("STR38-C", 2),
    ("ARR30-C", 2), ("ARR32-C", 2), ("ARR36-C", 3), ("ARR37-C", 39), ("ARR38-C", 2), ("ARR39-C", 2), ("CON30-C", 1), ("CON31-C", 1), ("CON33-C", 9), ("CON34-C", 1), ("CON35-C", 2), ("CON37-C", 4), ("CON39-C", 1), ("CON40-C", 1), ("CON41-C", 1), ("DCL30-C", 80), ("DCL36-C", 3), ("ENV31-C", 1), ("ENV32-C", 1), ("ERR30-C", 1), ("ERR32-C", 1), ("EXP32-C", 37), ("EXP36-C", 2), ("EXP39-C", 1), ("EXP40-C", 2), ("EXP42-C", 2), ("EXP43-C", 2), ("EXP46-C", 17), ("EXP47-C", 2), ("FIO37-C", 1), ("FIO38-C", 2), ("FIO39-C", 1), ("FIO41-C", 1), ("FIO42-C", 2), ("FIO44-C", 1), ("FIO45-C", 1), ("FIO47-C", 2), ("FLP32-C", 3), ("FLP34-C", 3), ("FLP36-C", 2), ("FLP37-C", 1), ("INT30-C", 2), ("INT31-C", 5), ("INT32-C", 2), ("MEM31-C", 2), ("MEM33-C", 4), ("MEM35-C", 1), ("MEM36-C", 1), ("MSC32-C", 2), ("MSC38-C", 4), ("MSC39-C", 1), ("MSC40-C", 2), ("PRE30-C", 1), ("SIG30-C", 1), ("SIG31-C", 1), ("SIG34-C", 1), ("SIG35-C", 1), ("STR30-C", 3), ("STR32-C", 1), ("STR34-C", 1), ("STR37-C", 2), ("EXP35-C", 3), ("FIO40-C", 2), ("MSC33-C", 2),
    ("1.4", 4), ("2.3", 31), ("2.5", 1), ("8.8", 2), ("9.3", 1), ("12.1", 109), ("13.3", 5),
    ("14.2", 7), ("16.1", 3), ("17.3", 2), ("20.6", 1), ("20.9", 2), ("21.2", 3),
    ("Dir 4.3", 1), ("Dir 4.4", 1), ("Dir 4.5", 29), ("Dir 4.6", 960), ("Dir 4.9", 3),
  ]
  let ran = check("sample.c", src)
  if "INT33-C" notin nearMiss or nearMiss["INT33-C"] == 0 or
      "STR31-C" notin nearMiss or nearMiss["STR31-C"] == 0:
    quit("self-test missed a near miss", 1)
  var tally = initCountTable[string]()
  for item in ran.findings:
    tally.inc(item.rule)
  for item in recursive(ran.funcs):
    tally.inc(item.rule)
  for item in unusedTags(ran.tags):
    tally.inc(item.rule)
  let sampleNames = fileNames("sample.c", src)
  for item in unusedTypedefs(ran.typedefs, sampleNames.words):
    tally.inc(item.rule)
  for item in unusedMacros(sampleNames.macros, sampleNames.words):
    tally.inc(item.rule)
  for item in dupDefs(ran.funcs):
    tally.inc(item.rule)
  for item in samePrefix(ran.funcs):
    tally.inc(item.rule)
  for item in dupTypedefs(ran.typedefs):
    tally.inc(item.rule)
  for item in uniqueExternal(ran.funcs, ran.objs):
    tally.inc(item.rule)
  for item in uniqueInternal(ran.funcs, ran.objs):
    tally.inc(item.rule)
  let lone = oneFile(
    check("a.c", "int lone(void) { return 1; }\n").funcs &
      check("b.c", "int other(void) { return 2; }\n").funcs,
    check("a.c", "int lone(void) { return 1; }\n").objs &
      check("b.c", "int other(void) { return 2; }\n").objs,
    check("a.c", "int lone(void) { return 1; }\n").uses &
      check("b.c", "int other(void) { return 2; }\n").uses)
  for item in lone:
    tally.inc(item.rule)
  let across = usedAcross(
    check("a.c", "int answerAcross(void) { return 1; }\nstatic int hidden(void) { return 2; }\nvoid nothingAcross(void) {}\n").funcs,
    check("b.c", "void use(void) { answerAcross(); hidden(); nothingAcross(); }\n").ignored)
  for item in across:
    tally.inc(item.rule)
  ## Rows whose cases live in their own sample, so the large one keeps its counts.
  const certTwo = """
#define PRE32_MAC(a) ((a) + 1)
int exp45(int a, int b) {
    if (a = b) return 1;
    if ((a = b)) return 2;
    if ((a = b) != 0) return 3;
    if (a == b) return 4;
    if (a = b, a != 0) return 5;
    switch (a += 1) {
    default:
        break;
    }
    return 0;
}
#define QUIET_TY(x) int
int f(int);
unsigned exp44(int a) {
    unsigned n = sizeof(a++);
    n += sizeof(f(a));
    n += sizeof(a);
    n += _Alignof(int);
    n += sizeof(QUIET_TY(a));
    n += sizeof(undeclaredCall(a));
    return n;
}
int pre32(int a) {
    int quiet = PRE32_MAC(a);
    return PRE32_MAC(
#ifdef X
        a
#else
        1
#endif
    ) + quiet;
}
"""
  for item in check("certtwo.c", certTwo).findings:
    if item.rule in ["EXP44-C", "EXP45-C", "PRE32-C"]:
      tally.inc(item.rule)
  ## The CERT rows that read a declaration, a call, or one function body.
  const certThree = """
#include <stdarg.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <threads.h>
#include <ctype.h>
#include <math.h>
#include <errno.h>
struct Flex { int n; int data[]; };
struct Pad { char c; int n; };
int shared_count;
volatile sig_atomic_t flag;
static int hidden_state;
int linked;
static int linked;
static int objLink;
int objLink;
extern int errno;
int lit32 = 2147483647 + 1;
int lit32ok = 2147483646 + 1;
int lit32mul = 65536 * 65536;
unsigned lit30 = 4294967295u + 1u;
unsigned lit30sub = 1u - 2u;
unsigned lit30ok = 3u - 2u;
unsigned char narrow = 300;
signed char narrowS = 200;
unsigned char narrowOk = 255;
short narrowShort = 70000;
int fromFloat = 3e10;
unsigned fromNeg = -1.5;
int fromFloatOk = 3.5;
float bigFloat = 1e39;
float inexact = 16777217;
float exactF = 16777216;
double inexactD = 9007199254740993;
#define UCN(h) \u ## h
#define PASTE(a, b) a ## b
void onSig(int sig) {
    printf("got %d\n", sig);
    shared_count++;
    flag = 1;
    if (signal(sig, onSig) == SIG_ERR) {
        if (errno) _Exit(1);
    }
}
void onFpe(int sig) {
    flag = sig;
}
void onSegv(int sig) {
    flag = sig;
    abort();
}
void atEnd(void) {
    exit(1);
}
void atEndOk(void) {
    flag = 0;
}
static inline int peek(void) { return 1; }
inline int bump(void) {
    static int count;
    return count + hidden_state;
}
int worker(void *arg) { return 0; }
void setup(void) {
    signal(SIGINT, onSig);
    signal(SIGFPE, onFpe);
    signal(SIGSEGV, onSegv);
    atexit(atEnd);
    atexit(atEndOk);
}
int variadic(int n, ...) {
    va_list ap;
    va_start(ap, n);
    char c = va_arg(ap, char);
    float f = va_arg(ap, float);
    int i = va_arg(ap, int);
    double d = va_arg(ap, double);
    vprintf("%d", ap);
    int again = va_arg(ap, int);
    va_end(ap);
    return c + i + again + (int)f + (int)d;
}
int threads(void) {
    thrd_t t;
    int local = 0;
    thrd_create(&t, worker, &local);
    thrd_join(t, NULL);
    thrd_join(t, NULL);
    thrd_t u;
    int other = 0;
    thrd_create(&u, worker, &other);
    _Atomic int hits = 0;
    hits = hits + 1;
    hits += 1;
    atomic_compare_exchange_weak(&hits, &local, 2);
    while (local) {
        atomic_compare_exchange_weak(&hits, &local, 2);
    }
    char *tok = strtok(NULL, " ");
    return tok != 0;
}
mtx_t ma, mb;
void lockAB(void) {
    mtx_lock(&ma);
    mtx_lock(&mb);
    mtx_unlock(&mb);
    mtx_unlock(&ma);
    mtx_destroy(&ma);
}
void lockBA(void) {
    mtx_lock(&mb);
    mtx_lock(&ma);
    mtx_destroy(&ma);
}
void strings(char *in) {
    char *p = "literal";
    p[0] = 'x';
    *p = 'y';
    strcpy(p, "z");
    char *q = "x";
    q = in;
    q[0] = 'x';
    const char *r = "fine";
    char buf[4] = "abcd";
    char ok[5] = "abcd";
    size_t n = strlen(buf) + strlen(ok);
    char c = in[0];
    unsigned char uc = 1;
    if (isdigit(c)) n++;
    if (isdigit((unsigned char)c)) n++;
    if (isdigit(uc)) n++;
    if (isspace(*in)) n++;
    int wide = c;
    int wideOk = (unsigned char)c;
    char small[8];
    memset(small, 0, 9);
    memset(small, 0, 8);
    fgets(small, 16, stdin);
    small[8] = 0;
    small[7] = 0;
    char *end = &small[8];
    small[-1] = 0;
    (void)r; (void)wide; (void)wideOk; (void)end; (void)n;
}
void streams(FILE *fp, FILE *fq, const char *path) {
    char line[64];
    fgets(line, sizeof line, fp);
    line[strlen(line) - 1] = 0;
    fputs("x", fp);
    fgets(line, sizeof line, fq);
    fseek(fq, 0, SEEK_SET);
    fputs("x", fq);
    fputs("x", fp);
    fflush(fp);
    fgets(line, sizeof line, fp);
    FILE copy = *fp;
    *fp = *fq;
    fpos_t pos;
    memset(&pos, 0, sizeof pos);
    fsetpos(fp, &pos);
    fpos_t good;
    fgetpos(fp, &good);
    fsetpos(fp, &good);
    if (access(path, 0) == 0) {
        FILE *f = fopen(path, "r");
        fclose(f);
    }
    getc(fp = fq);
    putc('a', fq);
    (void)copy;
}
void numbers(char *s, int a, int b) {
    errno = 0;
    long v = strtol(s, NULL, 10);
    if (errno) return;
    long w = strtol(s, NULL, 10);
    if (errno == ERANGE) return;
    srand(42);
    srand((unsigned)7);
    srand(a);
    double x = sqrt(-1.0) + log(0) + acos(2.0) + sqrt(4.0) + log(1.0);
    if (a == 1 & b == 2) v++;
    if ((a < b) | (b > 3)) v++;
    if (a & b) v++;
    if (!a | b) v++;
    char cbuf[16];
    memcpy(cbuf, cbuf + 1, 4);
    sprintf(cbuf, "%s", cbuf);
    memmove(cbuf, cbuf + 1, 4);
    printf("%d %d\n", a);
    printf("%d %y\n", a, b);
    printf("%d %s\n", a, s);
    printf("%*d\n", a, b);
    printf("%%d\n");
    scanf("%d %*d", &a);
    (void)v; (void)w; (void)x;
}
void arrays(void) {
    int arr[4];
    int brr[4];
    int x = 0;
    int *ip = arr;
    int *p = &x + 1;
    int *pq = &arr[0] + 1;
    long gap = arr - brr;
    long gap2 = &arr[1] - &brr[0];
    int less = arr < brr;
    ip = ip + 2 * sizeof(int);
    ip += sizeof(*ip);
    ip = ip + 2;
    char *cp = (char *)ip + sizeof(int);
    char cb[8];
    int *bad = (int *)cb;
    int *bad2 = (int *)&cb[0];
    char single;
    long *badl = (long *)&single;
    float fl = 1.0f;
    int pun = *(int *)&fl;
    const int frozen = 1;
    *(int *)&frozen = 2;
    struct Pad pa, pb;
    struct Pad *pp = &pa;
    int same = memcmp(&pa, &pb, sizeof pa) + memcmp(pp, &pb, sizeof pa);
    double da = 1, db = 2;
    same += memcmp(&da, &db, sizeof da);
    same += memcmp(arr, brr, sizeof arr);
    struct Flex fo;
    struct Flex *fp2 = 0;
    (void)p; (void)pq; (void)gap; (void)gap2; (void)less; (void)cp; (void)bad; (void)bad2;
    (void)badl; (void)pun; (void)same; (void)fo; (void)fp2;
}
void allocs(void) {
    int *p = malloc(sizeof(p));
    int *q = malloc(sizeof(*q));
    char *leak = malloc(10);
    leak[0] = 1;
    char *kept = malloc(10);
    free(kept);
    char *gone = malloc(10);
    gone = malloc(20);
    free(gone);
    void *al = aligned_alloc(16, 32);
    al = realloc(al, 64);
    char *out = malloc(4);
    use(out);
    FILE *f = fopen("a", "r");
    fgetc(f);
    FILE *g = fopen("b", "r");
    fclose(g);
    free(al);
    free(q);
    free(p);
}
char *giveBack(void) {
    char *r = malloc(4);
    return r;
}
int main(int argc, char *argv[], char *envp[]) {
    setenv("A", "1", 1);
    return envp[0] != 0 && argc && argv;
}
void flexArg(struct Flex value);
struct Flex flexBack(void);
typedef struct Flex FlexT;
int (assert)(int);
int callAssert(void) { return (assert)(1); }
#undef setjmp
void tss(void) { tss_t key; tss_create(&key, NULL); }
void vla(int m) {
    int n = 0;
    int bad[n];
    int k = -2;
    int bad2[k];
    n = 4;
    int fine[n];
    if (m) { n = 0; }
    int fine2[n];
    int fine3[m];
    (void)bad; (void)bad2; (void)fine; (void)fine2; (void)fine3;
}
typedef unsigned char QuietU8;
int quietReal(int a, int b, int *ip, QuietU8 *up) {
    int v = (a == b ? 1 : 2) | 4;
    int ibuf[4];
    char qbuf[8];
    v |= a | !!b << 2;
    v |= *(unsigned char *)&a == 1;
    memcpy(&ibuf[2], &ibuf[1], sizeof(ibuf[1]));
    memcpy(qbuf, qbuf + 4, 4);
    strcpy(qbuf, qbuf + 1);
    up += sizeof(int);
    ip += (a + sizeof(int)) / sizeof(int);
    return v + ibuf[0] + qbuf[0] + *up + *ip;
}
struct TmpBox { int a[4]; int n; };
struct TmpBox tmpMake(void);
int *tmpPtr(void);
void exp35(void) {
    tmpMake().a[0] = 1;
    ++(tmpMake().a[1]);
    tmpMake().a[2]++;
    int v = tmpMake().a[0];
    tmpMake().n;
    (void)v;
}
void msc33(void) {
    struct tm bad = { .tm_year = 9000 };
    asctime(&bad);
    struct tm hour = { .tm_hour = 3 };
    hour.tm_hour = 25;
    asctime(&hour);
    struct tm fine = { .tm_year = 120 };
    asctime(&fine);
    struct tm fixed = { .tm_mon = 12 };
    fixed.tm_mon = 11;
    asctime(&fixed);
    struct tm passed = { .tm_year = 9000 };
    mktime(&passed);
    asctime(&passed);
}
void fio40(FILE *f) {
    char buf[16];
    if (!fgets(buf, sizeof buf, f)) {
        puts(buf);
    }
    if (fgets(buf, sizeof buf, f) == NULL)
        printf("%s", buf);
    if (NULL == fgets(buf, sizeof buf, f)) {
        buf[0] = '\0';
        puts(buf);
    }
    if (!fgets(buf, sizeof buf, f)) {
        strcpy(buf, "");
    }
    if (fgets(buf, sizeof buf, f) != NULL) {
        puts(buf);
    }
}
"""
  const certThreeIds = ["EXP35-C", "FIO40-C", "MSC33-C", "ARR30-C", "ARR32-C", "ARR36-C", "ARR37-C", "ARR38-C", "ARR39-C", "CON30-C", "CON31-C", "CON33-C", "CON34-C", "CON35-C", "CON37-C", "CON39-C", "CON40-C", "CON41-C", "DCL30-C", "DCL36-C", "ENV31-C", "ENV32-C", "ERR30-C", "ERR32-C", "EXP32-C", "EXP36-C", "EXP39-C", "EXP40-C", "EXP42-C", "EXP43-C", "EXP46-C", "EXP47-C", "FIO37-C", "FIO38-C", "FIO39-C", "FIO41-C", "FIO42-C", "FIO44-C", "FIO45-C", "FIO47-C", "FLP32-C", "FLP34-C", "FLP36-C", "FLP37-C", "INT30-C", "INT31-C", "INT32-C", "MEM31-C", "MEM33-C", "MEM35-C", "MEM36-C", "MSC32-C", "MSC38-C", "MSC39-C", "MSC40-C", "PRE30-C", "SIG30-C", "SIG31-C", "SIG34-C", "SIG35-C", "STR30-C", "STR32-C", "STR34-C", "STR37-C"]
  for item in check("certthree.c", certThree).findings:
    if item.rule in certThreeIds:
      tally.inc(item.rule)
  for item in check("open.h", openHdr).findings:
    tally.inc(item.rule)
  for item in check("late.h", lateHdr).findings:
    tally.inc(item.rule)

  const misraIds = ["1.4", "2.3", "2.5", "8.8", "9.3", "12.1", "13.3", "14.2", "16.1", "17.3", "20.6", "20.9", "21.2", "Dir 4.3", "Dir 4.4", "Dir 4.5", "Dir 4.6", "Dir 4.9"]
  const misraSrc = """
#include <stdnoreturn.h>
#define __STDC_WANT_LIB_EXT1__ 1

_Noreturn void stop_fn(void);

void annex_fn(char *d, char *s) {
  memcpy_s(d, 4, s, 4);
}

int ordinary14;

typedef int UnusedTd;
typedef int UsedTd;
UsedTd used_value;

#define UNUSED_MAC 1
#define USED_MAC 2
int mac_use = USED_MAC;

static int kept88;
int kept88;
static int only_static;
int ordinary88;

int part93[3] = {1, 2};
int full93[2] = {1, 2};
int zero93[3] = {0};
char word93[4] = "ab";

int prec_bad(int a, int b, int c) { return a + b * c; }
int prec_ok(int a, int b, int c) { return a + (b * c); }

void incmix(int i) {
  int u = 0;
  u = i++;
  i++;
  (void)u;
}

void forshape(int n) {
  int i;
  int j;
  for (i = 0, j = 0; i < n; i++) {
  }
  for (i = 0; i < n; i++) {
  }
  for (i = 0; j < n; i++) {
  }
  for (i = 0; i < n; i++, j++) {
  }
  for (i = 0; i < n; i++) {
    i++;
  }
}

void sw_bad(int x) {
  switch (x)
  default:
    break;
}

void sw_code(int x) {
  switch (x) {
    x = 1;
  case 1:
    break;
  default:
    break;
  }
}

void sw_ok(int x) {
  switch (x) {
  case 1:
    break;
  default:
    break;
  }
}

#define GONE 1
#undef GONE
#if GONE
#endif
#define STAY209 1
#if STAY209
#endif

int _Hidden;
int __hidden2;
int plain21;

void asm_only(void) {
  asm("nop");
}

void asm_and_c(void) {
  int n;
  n = 1;
  asm("nop");
  n = n + 1;
}

/* gone = 1; */
/* just a note */

int look45;
int Look45;
int other45;

int basic46;
char plain46;
typedef int Td46;
Td46 uses_td;

#define ADD49(a, b) ((a) + (b))
int use49(int a, int b) { return ADD49(a, b); }
#define STMT49(a) \
  do {            \
    (a)++;        \
  } while (0)
void use_stmt(int a) { STMT49(a); }
"""
  const misra206 = """
#define MAC20(a) (a)
void m20(int x) {
  MAC20(
#include "x.h"
      x);
  MAC20(x);
}
"""
  const misra173 = """
int caller173(void) { return later_fn(); }
int later_fn(void) { return 1; }
int declared173(void);
int caller_ok(void) { return declared173(); }
int declared173(void) { return 0; }
"""
  const misra173b = """
int missing_header(void) { return puts("x"); }
"""
  for one in [("misra.c", misraSrc), ("misra206.c", misra206), ("misra173.c", misra173), ("misra173b.c", misra173b)]:
    let path = one[0]
    let text = one[1]
    let got = check(path, text)
    for item in got.findings:
      if item.rule in misraIds:
        tally.inc(item.rule)
    let named = fileNames(path, text)
    for item in unusedTypedefs(got.typedefs, named.words):
      if item.rule in misraIds:
        tally.inc(item.rule)
    for item in unusedMacros(named.macros, named.words):
      if item.rule in misraIds:
        tally.inc(item.rule)
  for quiet in [("guard.h", guardHdr), ("once.h", onceHdr)]:
    let clean = check(quiet[0], quiet[1])
    if clean.findings.len != 0 or recursive(clean.funcs).len != 0 or
        unusedTags(clean.tags).len != 0 or dupDefs(clean.funcs).len != 0 or
        samePrefix(clean.funcs).len != 0 or dupTypedefs(clean.typedefs).len != 0 or
        uniqueExternal(clean.funcs, clean.objs).len != 0 or
        uniqueInternal(clean.funcs, clean.objs).len != 0:
      var shown = quiet[0]
      if clean.findings.len != 0:
        shown = shown & " " & clean.findings[0].rule
      quit("self-test expected a quiet header, got " & shown, 1)
  var seen = initHashSet[string]()
  for row in expect:
    if row[0] in seen:
      quit("duplicate self-test count " & row[0], 1)
    seen.incl(row[0])
    if tally[row[0]] != row[1]:
      quit("self-test " & row[0] & " expected " & $row[1] & " got " & $tally[row[0]], 1)
  for id in checkedIds:
    if id notin seen:
      quit("self-test has no count for " & id, 1)
  for id in seen:
    if id notin checkedIds:
      quit("self-test counts " & id & ", which is not checked", 1)
  for id, n in tally:
    if id notin seen:
      quit("self-test found unexpected " & id & " x" & $n, 1)
  var called = false
  for fn in ran.funcs:
    if fn.path == "sample.c" and fn.name == "twice" and "twice" in fn.calls:
      called = true
  if not called:
    quit("self-test missed recursion", 1)
  let shared = unusedTags(
    check("a.c", "struct Shared { int n; };").tags &
    check("b.c", "struct Shared s;").tags)
  if shared.len != 0:
    quit("self-test cited a tag that another file names", 1)
  if unusedTags(check("posix.c", "struct dirent *ent;\n").tags).len != 0:
    quit("self-test cited a tag that is only a type", 1)
  let fwd = unusedTags(check("fwd.c", "struct Lonely;\n").tags)
  if fwd.len != 1 or fwd[0].rule != "2.4":
    quit("self-test missed an unused forward tag", 1)
  let usedFwd = unusedTags(
    check("later.h", "struct Later;\n").tags &
    check("later.c", "void f(struct Later *p);\n").tags)
  if usedFwd.len != 0:
    quit("self-test cited a forward tag that another file uses", 1)
  let internal = dupDefs(
    check("a.c", "static int hidden(void) { return 0; }\n").funcs &
    check("b.c", "static int hidden(void) { return 1; }\n").funcs)
  if internal.len != 0:
    quit("self-test cited a static function defined in two files", 1)
  let oneDef = dupDefs(
    check("a.c", "int onlyOnce(void) { return 0; }\n").funcs &
    check("b.c", "int other(void) { return 1; }\n").funcs)
  if oneDef.len != 0:
    quit("self-test cited a function that is defined once", 1)
  let again = dupTypedefs(
    check("a.c", "typedef int Shared;\n").typedefs &
    check("b.c", "typedef int Shared;\n").typedefs)
  if again.len != 2:
    quit("self-test missed a typedef name used in two files", 1)
  let onceTd = dupTypedefs(
    check("a.c", "typedef int Only;\n").typedefs &
    check("b.c", "typedef int Other;\n").typedefs)
  if onceTd.len != 0:
    quit("self-test cited a typedef that is unique", 1)
  let arms = dupTypedefs(check("t.c", """
#if 0
typedef int Hide;
#else
typedef int Hide;
#endif
""").typedefs)
  if arms.len != 0:
    quit("self-test cited a typedef split by #else", 1)
  let sharedObj = uniqueExternal(
    check("a.c", "int sharedObj;\n").funcs & check("b.c", "int sharedObj;\n").funcs,
    check("a.c", "int sharedObj;\n").objs & check("b.c", "int sharedObj;\n").objs)
  if sharedObj.len != 2:
    quit("self-test missed an external object defined in two files", 1)
  let tent = uniqueExternal(
    check("one.c", "int onceObj;\nint onceObj;\n").funcs,
    check("one.c", "int onceObj;\nint onceObj;\n").objs)
  if tent.len != 0:
    quit("self-test cited two tentative definitions in one file", 1)
  let kept = uniqueExternal(
    check("a.c", "int onlyObj;\n").funcs & check("b.c", "static int onlyObj;\n").funcs,
    check("a.c", "int onlyObj;\n").objs & check("b.c", "static int onlyObj;\n").objs)
  if kept.len != 0:
    quit("self-test cited a static object as external", 1)
  let sharedStatic = uniqueInternal(
    check("a.c", "static int localName;\n").funcs & check("b.c", "static int localName;\n").funcs,
    check("a.c", "static int localName;\n").objs & check("b.c", "static int localName;\n").objs)
  if sharedStatic.len != 2:
    quit("self-test missed a static name used in two files", 1)
  let tentStatic = uniqueInternal(
    check("one.c", "static int onceLocal;\nstatic int onceLocal;\n").funcs,
    check("one.c", "static int onceLocal;\nstatic int onceLocal;\n").objs)
  if tentStatic.len != 0:
    quit("self-test cited two tentative static definitions in one file", 1)
  let notInternal = uniqueInternal(
    check("a.c", "int extOnly;\n").funcs & check("b.c", "int extOnly;\n").funcs,
    check("a.c", "int extOnly;\n").objs & check("b.c", "int extOnly;\n").objs)
  if notInternal.len != 0:
    quit("self-test cited an external object as static", 1)
  let oneOnly = oneFile(
    check("only.c", "int lone(void) { return 1; }\n").funcs,
    check("only.c", "int lone(void) { return 1; }\n").objs,
    check("only.c", "int lone(void) { return 1; }\n").uses)
  if oneOnly.len != 0:
    quit("self-test cited 8.7 when only one file was passed", 1)
  let sharedFn = oneFile(
    check("a.c", "int shared(void) { return 1; }\n").funcs &
      check("b.c", "int shared(void);\n").funcs,
    check("a.c", "int shared(void) { return 1; }\n").objs &
      check("b.c", "int shared(void);\n").objs,
    check("a.c", "int shared(void) { return 1; }\n").uses &
      check("b.c", "int shared(void);\n").uses)
  if sharedFn.len != 0:
    quit("self-test cited an external name used in two files", 1)
  let entry = oneFile(
    check("a.c", "int main(void) { return 0; }\n").funcs &
      check("b.c", "int other(void) { return 1; }\n").funcs,
    check("a.c", "int main(void) { return 0; }\n").objs &
      check("b.c", "int other(void) { return 1; }\n").objs,
    check("a.c", "int main(void) { return 0; }\n").uses &
      check("b.c", "int other(void) { return 1; }\n").uses)
  if entry.len != 1 or entry[0].text != "external 'other' is referenced in one file":
    quit("self-test cited main or missed a one-file function", 1)
  let sharedExt = oneFile(
    check("a.c", "int loneObj;\n").funcs & check("b.c", "extern int loneObj;\n").funcs,
    check("a.c", "int loneObj;\n").objs & check("b.c", "extern int loneObj;\n").objs,
    check("a.c", "int loneObj;\n").uses & check("b.c", "extern int loneObj;\n").uses)
  if sharedExt.len != 0:
    quit("self-test cited an external object declared in two files", 1)
  let spaced = check("spaced.sc", """
int spaced(int n):
    int oct = 012
    if (n):
        return
    else:
        return 0
void spacedSwitch(int n):
    switch (n):
        case 1:
            break
        default:
            break
struct Sp:
    int x
    int y
struct Sp spacedUse
""")
  var sawOctal = false
  var sawBare = false
  for finding in spaced.findings:
    if finding.rule == "7.1":
      sawOctal = true
    elif finding.rule == "17.4":
      sawBare = true
    elif finding.rule in ["15.6", "16.2", "8.2"]:
      quit("self-test misread spaced C as " & finding.rule, 1)
  if not sawOctal or not sawBare:
    quit("self-test missed a spaced C citation", 1)
  if unusedTags(spaced.tags).len != 0:
    quit("self-test cited a spaced tag that is used", 1)
  let branched = check("branch.c", """
void same(void) {
  int z;
#if 1
  z = 1;
#endif
  int z;
  z = 2;
}
void sides(void) {
#if 0
  int x;
#else
  int x;
#endif
}
""")
  var repeats = 0
  for finding in branched.findings:
    if finding.rule == "5.2":
      inc repeats
  if repeats != 1:
    quit("self-test expected one repeated name across a directive, got " & $repeats, 1)
  let piece = witnessOf("void f(void) {\n  int oct = 012;\n}\n", 2)
  if "012" notin piece or "{" notin piece:
    quit("self-test witness missed the citation", 1)
  let same = diffTexts("int main(void):\n    return 0\n", "int main(void) {\n    return 0;\n}\n")
  if same.len != 0:
    quit("self-test differed from its own restore: " & same[0], 1)
  let other = diffTexts("int main(void):\n    return 0\n", "int main(void) {\n    return 1;\n}\n")
  if other.len == 0:
    quit("self-test missed an offside disagreement", 1)
  let continued = diffTexts(
    "void f(void):\n    if (a\n        || b):\n        return 1\n    return 0\n",
    "void f(void) {\n    if (a\n        || b) {\n        return 1;\n    }\n    return 0;\n}\n")
  if continued.len != 0:
    quit("self-test continued header differed: " & continued[0], 1)
  let tern = diffTexts(
    "void g(void):\n    int x = a\n        ? b\n        : c\n",
    "void g(void) {\n    int x = a\n        ? b\n        : c;\n}\n")
  if tern.len != 0:
    quit("self-test ternary colon differed: " & tern[0], 1)
  let label = diffTexts(
    "void h(void):\n    name\n    :\n        return 1\n",
    "void h(void) {\n    name\n    :\n        return 1;\n}\n")
  if label.len != 0:
    quit("self-test label colon differed: " & label[0], 1)
  let deadArm = diffTexts(
    "#if 0\nvoid dead(void):\n    return 1\n#else\nvoid live(void):\n    return 2\n#endif\n",
    "#if 0\nvoid dead(void):\n    return 1\n#else\nvoid live(void) {\n    return 2;\n}\n#endif\n")
  if deadArm.len != 0:
    quit("self-test dead arm differed: " & deadArm[0], 1)
  let attrTail = diffTexts(
    "struct Pair:\n    int value\n\n[[nodiscard]]\nint id(void):\n    return 1\n",
    "struct Pair {\n    int value\n} [[nodiscard]];\nint id(void) {\n    return 1;\n}\n")
  if attrTail.len != 0:
    quit("self-test attribute tail differed: " & attrTail[0], 1)
  let attrMid = diffTexts(
    "struct S:\n    int x\n    [[deprecated]]\n    int y\n\nint f(void):\n    return 0\n",
    "struct S {\n    int x\n    [[deprecated]]\n    int y;\n};\n\nint f(void) {\n    return 0;\n}\n")
  if attrMid.len != 0:
    quit("self-test attribute between members differed: " & attrMid[0], 1)
  let fall = diffTexts(
    "void f(void):\n    int x = 1\n    [[fallthrough]]\n    return x\n",
    "void f(void) {\n    int x = 1;\n    [[fallthrough]];\n    return x;\n}\n")
  if fall.len != 0:
    quit("self-test fallthrough differed: " & fall[0], 1)
  let heldIf = diffTexts(
    "void oom(int ctx):\n    int rc = 0\n    #ifdef KEEP\n    if (ctx == 0)\n    #endif\n        rc = 1\n    return rc\n",
    "void oom(int ctx) {\n    int rc = 0;\n    #ifdef KEEP\n    if (ctx == 0)\n    #endif\n        rc = 1;\n    return rc;\n}\n")
  if heldIf.len != 0:
    quit("self-test if across endif differed: " & heldIf[0], 1)
  let heldComma = diffTexts(
    "const char *mode(void):\n    static const char * const name[] = {\n        \"memory\"\n        #ifndef OMIT_WAL\n        , \"wal\"\n        #endif\n    }\n    return name[0]\n",
    "const char *mode(void) {\n    static const char * const name[] = {\n        \"memory\"\n        #ifndef OMIT_WAL\n        , \"wal\",\n        #endif\n    };\n    return name[0];\n}\n")
  if heldComma.len != 0:
    quit("self-test comma across endif differed: " & heldComma[0], 1)
  let heldOr = diffTexts(
    "int flags(void):\n    int f = 1\n    #ifdef EXTRA\n        | 2\n    #endif\n        ;\n    return f\n",
    "int flags(void) {\n    int f = 1\n    #ifdef EXTRA\n        | 2\n    #endif\n        ;\n    return f;\n}\n")
  if heldOr.len != 0:
    quit("self-test operator across endif differed: " & heldOr[0], 1)
  let designator = diffTexts(
    "void f(void):\n    struct Point p = {\n        .x = 3\n        .y = 4\n    }\n    int designated[] = {\n        [0] = 1\n        [2] = 9\n    }\n",
    "void f(void) {\n    struct Point p = {\n        .x = 3,\n        .y = 4,\n    };\n    int designated[] = {\n        [0] = 1,\n        [2] = 9,\n    };\n}\n")
  if designator.len != 0:
    quit("self-test designator differed: " & designator[0], 1)
  let doWhile = diffTexts(
    "void nested(void):\n    int i = 0\n    do:\n        i++\n    while (i < 2):\n    return i\n",
    "void nested(void) {\n    int i = 0;\n    do {\n        i++;\n    } while (i < 2);\n    return i;\n}\n")
  if doWhile.len != 0:
    quit("self-test do-while differed: " & doWhile[0], 1)
  let knr = diffTexts(
    "int legacy(a, b)\n    int a\n    int b\n:\n    return a + b\n",
    "int legacy(a, b)\n    int a;\n    int b;\n{\n    return a + b;\n}\n")
  if knr.len != 0:
    quit("self-test K&R definition differed: " & knr[0], 1)
  let splitDecl = diffTexts(
    "static inline int\ntwice(int x):\n    return x << 1\nint\nwide(int a,\n    int b):\n    return a - b\n",
    "static inline int\ntwice(int x) {\n    return x << 1;\n}\nint\nwide(int a,\n    int b) {\n    return a - b;\n}\n")
  if splitDecl.len != 0:
    quit("self-test split declarator differed: " & splitDecl[0], 1)
  let macroCont = diffTexts(
    "#define ADD(a, b) \\\n    ((a) + (b))\nvoid f(void):\n    return ADD(1, 2)\n",
    "#define ADD(a, b) \\\n    ((a) + (b))\nvoid f(void) {\n    return ADD(1, 2);\n}\n")
  if macroCont.len != 0:
    quit("self-test macro continuation differed: " & macroCont[0], 1)
  let elifdef = diffTexts(
    "void f(void):\n    return 0\n#if 0\nint skipped = 1\n#elifdef FEATURE\nint kept = 3\n#endif\n",
    "void f(void) {\n    return 0;\n}\n#if 0\nint skipped = 1\n#elifdef FEATURE\nint kept = 3;\n#endif\n")
  if elifdef.len != 0:
    quit("self-test elifdef differed: " & elifdef[0], 1)
  matrixAgrees()
  echo "self-test ok"

proc main() =
  var advisory = false
  var witness = false
  var diffEmit = false
  var mapPath = ""
  var roots: seq[string] = @[]
  var args = commandLineParams()
  var i = 0
  while i < args.len:
    let arg = args[i]
    if arg == "--help" or arg == "-h":
      echo "cite " & citeVersion
      echo "cite [--advisory] [--witness] [--diff-emit] [--map file] [--matrix] [--self-test] [--version] [files or directories]"
      echo "Cites guideline numbers a parse can see. --matrix lists what is not decided."
      echo "--witness prints the brace-bounded fragment around each citation."
      echo "--diff-emit compares a .sc file with offside emit. That is not a guideline."
      echo "--map reads host-line spaced-line pairs and prints the spaced line."
      return
    elif arg == "--version":
      echo "cite " & citeVersion
      return
    elif arg == "--matrix":
      printMatrix()
      return
    elif arg == "--self-test":
      selfTest()
      return
    elif arg == "--advisory":
      advisory = true
    elif arg == "--witness":
      witness = true
    elif arg == "--diff-emit":
      diffEmit = true
    elif arg == "--map":
      inc i
      if i >= args.len:
        quit("--map needs a file", 2)
      mapPath = args[i]
    elif arg.startsWith("-"):
      quit("unknown option " & arg, 2)
    else:
      roots.add(arg)
    inc i
  if roots.len == 0:
    roots.add(".")
  var findings: seq[Finding] = @[]
  var funcs: seq[FuncBody] = @[]
  var tags: seq[TagRef] = @[]
  var typedefs: seq[TypedefRef] = @[]
  var objs: seq[ExtObj] = @[]
  var uses: seq[NameUse] = @[]
  var ignored: seq[IgnoredCall] = @[]
  var sources = initTable[string, string]()
  var near = initCountTable[string]()
  var count = 0
  let lineMap = loadMap(mapPath)
  if mapPath.len > 0 and lineMap.len == 0:
    stderr.writeLine("map: no pairs in " & mapPath)
  for root in roots:
    for path in filesOf(root):
      inc count
      let src = readFile(path)
      sources[path] = src
      let ran = check(path, src)
      findings.add(ran.findings)
      funcs.add(ran.funcs)
      tags.add(ran.tags)
      typedefs.add(ran.typedefs)
      objs.add(ran.objs)
      uses.add(ran.uses)
      ignored.add(ran.ignored)
      for id, n in nearMiss:
        near.inc(id, n)
      if diffEmit and path.endsWith(".sc"):
        let bin = offsideBin()
        if bin.len == 0:
          stderr.writeLine("diff-emit: offside was not found")
        else:
          let emitted = execProcess(bin, args = ["emit", path], options = {poUsePath})
          if "{\n" notin emitted and "{" notin emitted:
            stderr.writeLine("diff-emit: " & bin & " did not emit C for " & path)
          else:
            for row in diffTexts(src, emitted):
              echo "diff ", path, ": ", row
  findings.add(recursive(funcs))
  findings.add(unusedTags(tags))
  var words: seq[NameUse] = @[]
  var macros: seq[MacroDef] = @[]
  for path, src in sources:
    let named = fileNames(path, src)
    words.add(named.words)
    macros.add(named.macros)
  findings.add(unusedTypedefs(typedefs, words))
  findings.add(unusedMacros(macros, words))
  findings.add(dupDefs(funcs))
  findings.add(samePrefix(funcs))
  findings.add(dupTypedefs(typedefs))
  findings.add(uniqueExternal(funcs, objs))
  findings.add(uniqueInternal(funcs, objs))
  findings.add(oneFile(funcs, objs, uses))
  findings.add(usedAcross(funcs, ignored))
  var required: seq[Finding] = @[]
  var advice: seq[Finding] = @[]
  for item in findings:
    if item.required: required.add(item) else: advice.add(item)
  let shown = if advisory: required & advice else: required
  for item in shown:
    var lineNo = item.line
    if lineMap.len > 0 and not item.path.endsWith(".sc") and lineNo in lineMap:
      lineNo = lineMap[lineNo]
    if lineNo == 0:
      echo item.path, ": ", item.rule, ": ", item.text
    else:
      echo item.path, ":", lineNo, ": ", item.rule, ": ", item.text
    if witness and lineNo > 0 and item.path in sources:
      var shownSrc = sources[item.path]
      if looksSpaced(shownSrc):
        shownSrc = restoreSpaced(shownSrc)
      echo "witness:"
      echo witnessOf(shownSrc, lineNo)
  echo ""
  if near.len > 0:
    var ids: seq[string] = @[]
    for id in near.keys:
      ids.add(id)
    ids.sort(cmpRule)
    for id in ids:
      echo "near ", id, "  ", near[id]
  var tally = initCountTable[string]()
  for item in findings:
    tally.inc(item.rule)
  if tally.len == 0:
    echo "no findings"
  else:
    var names: seq[string] = @[]
    for name in tally.keys:
      names.add(name)
    names.sort(cmpRule)
    for name in names:
      echo name, "  ", tally[name]
  echo "files ", count, "  required ", required.len, "  advisory ", advice.len
  if required.len > 0:
    quit(1)

main()
