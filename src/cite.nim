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

const citeVersion = "0.2.0-alpha.3"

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

proc cmpRule(a, b: string): int =
  let aNum = a.len > 0 and a[0] in {'0' .. '9'}
  let bNum = b.len > 0 and b[0] in {'0' .. '9'}
  if aNum and bNum:
    proc key(name: string): seq[int] =
      for part in name.split('.'):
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
    if id.len > 0 and id[0] in {'0' .. '9'}:
      misra.add(id)
    else:
      cert.add(id)
  misra.sort(cmpRule)
  cert.sort(cmpRule)
  echo "checked"
  echo "  MISRA " & misra.join(" ")
  echo "  CERT " & cert.join(" ")
  echo "not decided"
  for row in undecided():
    let family = if row[0].len > 0 and row[0][0] in {'0' .. '9'}: "MISRA" else: "CERT"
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
void unusedParam(int used, int ignored) {
  used = 1;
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
int **two;
int *const *const *deepC;
void takesDeep(int ***p) {
  (void)p;
}
void arrSize(int sizedA[4], int openA[], int *ptr) {
  int localA[4];
  (void)sizeof(sizedA);
  (void)sizeof openA;
  (void)sizeof(ptr);
  (void)sizeof(localA);
  (void)sizeof(sizedA[0]);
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
void freePlain(void) {
  int *p;
  p = 0;
  free(p);
  *p = 1;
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
int *fieldOk(struct Box *obj) {
  return &obj->n;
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
  int n;
  fp = 0;
  n = fclose(fp);
  q = fp;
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
  p = getenv("A");
  getenv("B");
  q = p;
}
void envKept(void) {
  const char *p;
  p = getenv("A");
  p = getenv("B");
}
void envMutable(void) {
  char * const raw;
  raw = getenv("A");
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
  p = getenv("A");
  p[0] = 'x';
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
typedef int SameType;
typedef int SameType;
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
int x;
#ifndef INNER
#define INNER
int y;
#endif
#endif
"""
  let onceHdr = """
#pragma once
int kept;
"""
  const expect = [
    ("2.1", 13), ("2.2", 2), ("2.4", 4), ("2.6", 1), ("2.7", 1), ("3.1", 2), ("3.2", 1), ("4.1", 2), ("4.2", 1), ("4.10", 2), ("5.1", 2), ("5.2", 1), ("5.3", 4), ("5.4", 2), ("5.5", 4), ("5.6", 4), ("5.7", 2), ("5.8", 6), ("5.9", 4), ("6.1", 2), ("6.2", 1),
    ("7.1", 1), ("7.2", 1), ("7.3", 1), ("7.4", 2),
    ("8.1", 1), ("8.2", 3), ("8.3", 2), ("8.6", 2), ("8.10", 1), ("8.11", 1), ("8.12", 2), ("8.14", 1), ("9.1", 1), ("9.2", 2), ("9.4", 2), ("9.5", 1), ("11.1", 2), ("11.3", 1), ("11.4", 4), ("11.5", 1), ("11.6", 3), ("11.8", 2), ("11.9", 15), ("12.2", 2), ("12.3", 2), ("12.5", 2), ("13.1", 1), ("13.2", 2), ("13.4", 4), ("13.5", 1), ("13.6", 1), ("14.1", 1), ("14.3", 3), ("14.4", 6),
    ("15.1", 6), ("15.2", 3), ("15.3", 2), ("15.4", 1),
    ("15.5", 3), ("15.6", 3), ("15.7", 2), ("16.2", 1), ("16.3", 6), ("16.4", 1), ("16.5", 1),
    ("16.6", 1), ("16.7", 2), ("17.1", 1), ("17.2", 1), ("17.4", 1), ("17.6", 1), ("17.7", 2), ("17.8", 17), ("18.5", 3), ("18.6", 2), ("18.7", 2), ("18.8", 3), ("19.2", 1),
    ("20.1", 1), ("20.2", 1), ("20.3", 1), ("20.4", 1), ("20.5", 2), ("20.7", 2),
    ("20.10", 4), ("20.11", 1),
    ("20.12", 1), ("20.13", 1),
    ("20.14", 1), ("20.8", 2), ("21.1", 2), ("21.3", 4), ("21.4", 1), ("21.5", 1), ("21.6", 17),
    ("21.7", 1), ("21.8", 9), ("21.9", 1), ("21.10", 1),
    ("21.11", 1), ("21.12", 1), ("21.19", 1), ("21.20", 1), ("22.2", 1), ("22.5", 2), ("22.6", 1),
    ("CON36-C", 1), ("DCL16-C", 1), ("DCL31-C", 1), ("DCL37-C", 2), ("DCL38-C", 2), ("DCL40-C", 2), ("DCL41-C", 1), ("ENV30-C", 1), ("ENV33-C", 1), ("ENV34-C", 1),
    ("ERR33-C", 2), ("ERR34-C", 1), ("EXP30-C", 2), ("EXP33-C", 1), ("EXP34-C", 1), ("EXP37-C", 2), ("FIO30-C", 2), ("FIO34-C", 2), ("FIO46-C", 1), ("FLP30-C", 1), ("INT33-C", 2), ("INT34-C", 2),
    ("MEM30-C", 1), ("MEM34-C", 1),
    ("MSC17-C", 2), ("MSC24-C", 4),
    ("MSC30-C", 1), ("MSC37-C", 1), ("PRE06-C", 2), ("PRE11-C", 1), ("PRE31-C", 1), ("STR31-C", 1), ("STR38-C", 2),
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
  for item in check("open.h", openHdr).findings:
    tally.inc(item.rule)
  for item in check("late.h", lateHdr).findings:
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
  findings.add(dupDefs(funcs))
  findings.add(samePrefix(funcs))
  findings.add(dupTypedefs(typedefs))
  findings.add(uniqueExternal(funcs, objs))
  findings.add(uniqueInternal(funcs, objs))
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
