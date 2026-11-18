## cite: report guideline numbers a parse can see.
##
## A finding means the source matched a checked row. A guideline that needs
## values is listed by --matrix as not decided. Silence is not a proof.
## MISRA wording is not included. CERT details are short paraphrases.

import std/algorithm
import std/os
import std/sets
import std/strutils
import std/tables
import check
import rules

const citeVersion = "0.1.0-alpha.2"

proc hasBuildPart(path: string): bool =
  for part in path.replace('\\', '/').split('/'):
    if part == "build":
      return true
  false

proc filesOf(root: string): seq[string] =
  if fileExists(root):
    let ext = root.splitFile.ext
    if ext in [".c", ".h"] and not hasBuildPart(root):
      return @[root]
    return
  if not dirExists(root):
    stderr.writeLine(root & ": not a file or directory")
    return
  for path in walkDirRec(root):
    let ext = path.splitFile.ext
    if ext in [".c", ".h"] and not hasBuildPart(path):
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
int sameDef(void) { return 0; }
int sameDef(void) { return 1; }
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
    ("2.1", 13), ("2.4", 4), ("2.6", 1), ("2.7", 1), ("3.1", 2), ("3.2", 1), ("4.1", 2), ("4.2", 1), ("4.10", 2), ("5.1", 2), ("6.1", 2), ("6.2", 1),
    ("7.1", 1), ("7.2", 1), ("7.3", 1), ("7.4", 2),
    ("8.1", 1), ("8.2", 3), ("8.6", 2), ("8.10", 1), ("8.11", 1), ("8.12", 2), ("8.14", 1), ("9.1", 1), ("9.2", 2), ("9.4", 2), ("11.8", 2), ("12.2", 2), ("12.3", 2), ("12.5", 2), ("13.1", 1), ("13.2", 2), ("13.4", 4), ("13.5", 1), ("13.6", 1), ("14.1", 1), ("14.3", 3),
    ("15.1", 6), ("15.2", 3), ("15.3", 2), ("15.4", 1),
    ("15.5", 3), ("15.6", 3), ("15.7", 2), ("16.2", 1), ("16.3", 6), ("16.4", 1), ("16.5", 1),
    ("16.6", 1), ("16.7", 2), ("17.1", 1), ("17.2", 1), ("17.4", 1), ("17.6", 1), ("17.8", 17), ("18.5", 3), ("18.6", 2), ("18.7", 1), ("19.2", 1),
    ("20.1", 1), ("20.2", 1), ("20.3", 1), ("20.4", 1), ("20.5", 2), ("20.7", 2),
    ("20.10", 4), ("20.11", 1),
    ("20.12", 1), ("20.13", 1),
    ("20.14", 1), ("21.1", 2), ("21.3", 4), ("21.4", 1), ("21.5", 1), ("21.6", 17),
    ("21.7", 1), ("21.8", 7), ("21.9", 1), ("21.10", 1),
    ("21.11", 1), ("21.12", 1), ("21.19", 1), ("21.20", 1), ("22.2", 1), ("22.5", 2), ("22.6", 1),
    ("CON36-C", 1), ("DCL16-C", 1), ("DCL37-C", 2), ("DCL41-C", 1), ("ENV33-C", 1), ("ENV34-C", 1),
    ("ERR33-C", 2), ("ERR34-C", 1), ("EXP30-C", 2), ("EXP33-C", 1), ("EXP34-C", 1), ("EXP37-C", 2), ("FIO30-C", 2), ("FIO34-C", 2), ("FIO46-C", 1), ("FLP30-C", 1), ("INT33-C", 2), ("INT34-C", 2),
    ("MEM30-C", 1), ("MEM34-C", 1),
    ("MSC17-C", 2), ("MSC24-C", 4),
    ("MSC30-C", 1), ("MSC37-C", 1), ("PRE06-C", 2), ("PRE11-C", 1), ("PRE31-C", 1),
  ]
  let ran = check("sample.c", src)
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
  for item in check("open.h", openHdr).findings:
    tally.inc(item.rule)
  for item in check("late.h", lateHdr).findings:
    tally.inc(item.rule)
  for quiet in [("guard.h", guardHdr), ("once.h", onceHdr)]:
    let clean = check(quiet[0], quiet[1])
    if clean.findings.len != 0 or recursive(clean.funcs).len != 0 or
        unusedTags(clean.tags).len != 0 or dupDefs(clean.funcs).len != 0 or
        samePrefix(clean.funcs).len != 0:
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
  matrixAgrees()
  echo "self-test ok"

proc main() =
  var advisory = false
  var roots: seq[string] = @[]
  for arg in commandLineParams():
    if arg == "--help" or arg == "-h":
      echo "cite " & citeVersion
      echo "cite [--advisory] [--matrix] [--self-test] [--version] [files or directories]"
      echo "Cites guideline numbers a parse can see. --matrix lists what is not decided."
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
    elif arg.startsWith("-"):
      quit("unknown option " & arg, 2)
    else:
      roots.add(arg)
  if roots.len == 0:
    roots.add(".")
  var findings: seq[Finding] = @[]
  var funcs: seq[FuncBody] = @[]
  var tags: seq[TagRef] = @[]
  var count = 0
  for root in roots:
    for path in filesOf(root):
      inc count
      let ran = check(path, readFile(path))
      findings.add(ran.findings)
      funcs.add(ran.funcs)
      tags.add(ran.tags)
  findings.add(recursive(funcs))
  findings.add(unusedTags(tags))
  findings.add(dupDefs(funcs))
  findings.add(samePrefix(funcs))
  var required: seq[Finding] = @[]
  var advice: seq[Finding] = @[]
  for item in findings:
    if item.required: required.add(item) else: advice.add(item)
  let shown = if advisory: required & advice else: required
  for item in shown:
    if item.line == 0:
      echo item.path, ": ", item.rule, ": ", item.text
    else:
      echo item.path, ":", item.line, ": ", item.rule, ": ", item.text
  echo ""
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
