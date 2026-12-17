# cite

cite is a free, local checker for C and for spaced C. You point it at a file or a directory. It reads the source and prints the MISRA C and CERT C rule numbers that text can show, each with a file, a line, and a short note.

Spaced C is the form offside uses in `.sc` files. A trailing colon and an indent stand where ordinary C has braces, and a newline stands where ordinary C has a semicolon. Cite puts the braces and semicolons back in memory, then checks that text. The line numbers stay the lines you wrote.

Every rule cite claims to know is either checked, or named as not decided. A quiet run means the checked rules were quiet. `cite --matrix` lists the rest. Silence is not a proof.

This is alpha software, version 0.2.0-alpha.4. The checked set is still growing. A green run is not a qualification, and it is not a stand-in for a checker you rent.

Since 0.2.0-alpha.3, cite also sees a cast between an object pointer and a floating type, subtraction of two pointers whose object types differ, arithmetic on a pointer written in the file, and an external name that appears in only one of the files passed. The straight-line checks for a constant condition, a shift, a divisor of zero, and a write through the pointer from `getenv` follow more of that line. The part those rows still cannot see stays on `cite --matrix`.

## What it can do now

Cite can judge the rules that are visible in the source itself.

It can see the shape of the program: a missing final `else`, a `switch` with no `default`, a function that should return a value and does not, a call that throws a result away, two functions or objects that share one external name, a cast that drops `const`, a shift by a literal that cannot fit, an octal constant, a header with no include guard. CERT rules of the same kind are cited too, including a `printf` whose format is not a string literal, `atoi`, `rand`, and a use of a pointer after `free` on the same straight line.

It can see a slice of a harder rule and say so. A division by the literal `0` is cited. A division by some other expression stays on the matrix, because the value is not known. The same split is used for a null pointer written as `0` on one straight line, a repeated name, and a cast whose types are written in the file.

It can read spaced C and ordinary C in one run. A `.c` or `.h` file is left as it is. A `.sc` file is restored first, and a finding still points at the spaced line.

It can show its own limit. `cite --matrix` prints every rule that was not fully judged. A partial rule appears there as well, next to the part that was checked.

## What it is for

The first program this is aimed at is the offside converter, both the ordinary C that implements it and the spaced C it reads and writes. The same binary runs on any other C tree.

The benefit for someone writing C is a citation at the line, with a rule number, before a commercial checker or an audit. You can fix the ones the source already shows, and you can see which rules were not in the run.

The benefit for someone writing spaced C is the same report on the file they edit. Cite does not ask you to check a generated `.c` file and then guess which spaced line it came from. The restoration is only in memory. `--witness` prints the surrounding lines. `--map` can print the spaced line that corresponds to a host line. `--diff-emit` compares that restoration with `offside emit`, so the two programs can be kept in step. That comparison is not a guideline.

The benefit of the matrix is that a clean log cannot be mistaken for full MISRA C or full CERT C. The rules that need a value, another file that was not passed, or a model of memory stay listed.

```mermaid
flowchart TD
  edit["Edit a .c file or a .sc file"]
  run["Run cite on that tree"]
  hit{"Any citation?"}
  fix["Change the cited line"]
  quiet["Checked rules were quiet"]
  matrix["Read cite --matrix for the rules not judged"]
  edit --> run --> hit
  hit -->|yes| fix --> run
  hit -->|no| quiet --> matrix
```

Ordinary C and spaced C take the same path. The difference is only where the line number points.

```mermaid
flowchart LR
  host["host .c or .h"]
  spaced["spaced .sc"]
  walk["one walk of the tokens"]
  cite["citation: file, line, rule number"]
  host --> walk
  spaced --> restore["braces restored in memory, spaced lines kept"]
  restore --> walk
  walk --> cite
```

## How a run works

1. Read each file. For spaced C, restore braces and semicolons and keep the original line numbers.
2. Walk the tokens: names, calls, casts, switches, loops, macros, and the files named on the command line.
3. When a pattern matches a rule the walk can see, print a citation. Required MISRA rows and CERT rows are on by default, and the process exits 1 when any of them appear. Advisory MISRA rows print with `--advisory`.
4. When the rule needs a value, a whole program, or a name this run cannot see, do not invent a finding. Leave the rule on the matrix. If the walk saw the shape and still could not decide, count it as a near miss.

Each checked rule has a counted case in `cite --self-test`. A new rule is added only when that test can fire it.

```mermaid
flowchart TD
  rule["A MISRA or CERT rule cite knows"]
  see{"What can this source show?"}
  full["Print a citation"]
  slice["Print the visible slice"]
  rest["Keep the rest on the matrix"]
  named["Name the rule on the matrix and print nothing"]
  near["Count a near miss when the shape was seen and still not decided"]
  rule --> see
  see -->|the whole rule| full
  see -->|only a slice| slice --> rest
  see -->|a value, another file, or memory| named
  see -->|the shape, but not a decision| near
```

## What is planned

The aim is one checker that can be aimed at full MISRA C and full CERT C, still free and still local, still honest about what it did not judge.

The plan is to keep deciding the rules a parse can see, one at a time. The list that remains should shrink to the rules that truly need values, linkage, or a model of memory: overflow, a null that is not written as `0`, a use after `free` that is not on one straight line, argument types, and bounds.

That later model is the kind of work already sold by commercial checkers, and done in part by Frama-C, Infer, and GCC's analyzer. Cite does not ship those programs and does not call them. When a slice of such a rule can be seen in the source, it becomes a row here. The rest stays named.

MISRA wording is paid, so cite prints the number. CERT text is public, so CERT rows can carry a short paraphrase of our own.

## A citation

```
widget.c:40: 15.7: else if chain has no final else
```

The line is a file, a line number, a guideline number, and a short paraphrase. CERT paraphrases are cite's own. The MISRA wording is paid, so the program prints the number.

Required rows and CERT citations print by default. When any of them are present, the process exits 1. Advisory MISRA rows print only with `--advisory`, and a run that has nothing but advisory rows exits 0.

At the end, cite prints a count for each number it saw, then a total:

```
files 11  required 4  advisory 1
```

## Obtain a binary

Alpha versions are published as GitHub prereleases. Each file is the program. There is no archive to unpack.

| File | Machine |
| --- | --- |
| `cite-linux-x64` | Linux x64 |
| `cite-windows-x64.exe` | Windows x64 |
| `cite-macos-arm64` | macOS Apple silicon, when a runner accepts the job |

GitHub has been unable to start the macOS build. A prerelease without that file was built from the Linux and Windows runs.

On Linux and macOS, mark the file executable:

```sh
chmod +x cite-linux-x64
./cite-linux-x64 --version
```

`cite --version` prints the same number as the release, without the leading `v`.

## Build from source

Nim 2.4 is enough.

```sh
make
build/cite --version
make test
```

`make test` runs `build/cite --self-test`. The test fails when a checked guideline has no counted case, or when the printed matrix and the rule table disagree.

```sh
build/cite path/to/src
build/cite --matrix
build/cite --advisory path/to/src
```

Host `.c` and `.h` are unchanged. A `.sc` file is restored as described above, and the line numbers stay the spaced lines.

```sh
build/cite --witness path/to/src
build/cite --diff-emit path/to/file.sc
build/cite --map file.map path/to/emitted.c
```

A run also prints `near ID count` when a partial row saw the case it does not decide.

## The matrix

Every guideline cite claims to know is in one of two places.

A checked row is one the parse can judge. It has a counted case in the self-test.

A row that is not decided needs values, linkage, or a whole program. `cite --matrix` prints it. A clean run does not cover it.

A few rows are in both places. The parse can see a slice of the guideline, and the rest stays on the matrix.

## Version

The number is `citeVersion` in `src/cite.nim`. While cite is alpha, it has the form `0.2.0-alpha.N`.

A push to `master` runs the self-test on Linux and Windows. A tag `v0.2.0-alpha.N` does the same and, when the tag matches `cite --version`, publishes a prerelease. macOS is built in that same tag run when a runner accepts the job, and its executable is added to the prerelease. A tag that does not say alpha, beta, or rc is published as a release. This project is not there yet.
