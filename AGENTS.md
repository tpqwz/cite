# cite

`cite` is a native checker that reports guideline numbers a C parse can see. The aim is a matrix an author can trust: every MISRA C guideline and every CERT C guideline is either checked, or listed as not decided. A quiet run means the checked rows were quiet. Read `cite --matrix` for the rest. Silence is not a proof.

The program is Nim. It compiles to one binary, `build/cite`. Other C projects run that binary on their own tree. The first corpus is the offside native converter in `../c/src`.

## Purpose

Offside's C sources are held to SEI CERT C. The author asked whether they can also be held to MISRA C, then asked for a checker that can grow until both standards are covered. Commercial checkers (Perforce QAC, AbsInt Astrée and RuleChecker, Cppcheck Premium) already sell that coverage. The free programs that decide the rest belong in the same aim: Frama-C Eva, Infer Pulse, GCC `-fanalyzer`, CBMC, Cppcheck, clang-tidy, and Splint. cite does not vendor them. A check of theirs that this parse can decide becomes a row. A check that needs a value or memory model stays on the matrix.

`cite` exists so the decidable rows stay free, local, and honest, and so the rows that need an execution model are named instead of skipped in silence.

## The contract

A finding is a citation: file, line, guideline number, and a short paraphrase. CERT paraphrases are ours. The MISRA wording is paid and is not carried in this repo. Print the number.

Two outcomes exist for every guideline we claim to know:

- **Checked.** The parse can see a violation. The row has a case in `--self-test`.
- **Not decided.** The guideline needs values, linkage, or a whole program. It appears under `cite --matrix`. Leaving it off the matrix is how a clean run becomes a lie.

Adding a row is the procedure under "How to add a row". `checkedIds` in `src/rules.nim` is the list `--matrix` prints. A partial check stays on both lists. `partialIds` names those rows. 2.1, 2.2, 5.1, 5.2, 5.7, 6.1, 6.2, 7.2, 7.4, 8.1, 8.3, 8.6, 8.12, 9.1, 9.2, 9.4, 9.5, 11.1, 11.8, 11.9, 12.2, 12.5, 13.1, 13.2, 13.5, 14.1, 14.3, 16.7, 17.4, 18.5, 18.6, 21.19, 21.20, 22.2, 22.5, 22.6, DCL31-C, DCL38-C, DCL40-C, ENV30-C, ERR33-C, ENV34-C, EXP30-C, EXP33-C, EXP34-C, EXP37-C, FIO30-C, FIO34-C, FIO46-C, FLP30-C, INT33-C, INT34-C, MEM30-C, MEM34-C, PRE31-C, STR31-C, and STR38-C stay in both.

Advisory MISRA rows (2.4, 2.6, 2.7, 4.2, 8.11, 12.3, 13.4, 15.1, 15.4, 15.5, 17.8, 18.5, 19.2, 20.5, 20.10) are checked and counted. They print only with `--advisory`. Required rows and CERT citations print by default. The process exits 1 when any default finding exists.

## What is checked

The meanings of the checked rows. The ids that count are `checkedIds`, printed by `cite --matrix`.

MISRA C:2012 numbers the parse can see:

- 2.1 a statement after a jump in the same block, before a label. `return`, `goto`, `break`, `continue`, `exit`, `abort`, `_Exit`, `_exit`, and `quick_exit` are jumps, and so is an `if` / `else` whose every path is one. A goto label is an entry. A `#if` branch clears the trail, because the walk cannot choose a side. Code that is dead only because of a value stays not decided. 2.2 a statement `name = name`. `obj.field = field` and `name = name + 1` are quiet. Any other dead store stays not decided.
- 2.4 a struct, union, or enum tag declared with `{` or `;` and not named again across the files on the command line. A use such as `struct dirent *` is quiet. 2.6 an unused label. 2.7 a simple parameter whose name never occurs in the body. A nested declarator, a bare typedef, and a K&R name are not judged.
- 3.1 a `/*` or `//` inside a comment. The comment's own opener is quiet, and so is a marker inside a string. 3.2 a `//` comment whose line ends in a backslash that joins the next line.
- 4.1 a hex escape that ends its literal, or an octal escape of more than three digits. `\n`, `\0`, and a hex escape ended by a non-hex character are quiet.
- 4.2 a trigraph, the three characters `??` and one of `= ( / ) ' < ! > -`. The scan is the raw file, so a trigraph in a string or a comment still counts.
- 4.10 and CERT PRE06-C a header with no include guard and no `#pragma once`. The guard has to be the first token and it has to cover the file. An empty header is quiet.
- 5.1 external function names that share their first 31 characters and then differ. A static function, a difference in case, and an identical name stay quiet. An object, a macro, and the C90 six-character limit stay not decided. 5.2 the same object name declared twice in one block. A parameter, a file-scope object, a tag, and a name repeated only across a preprocessor line stay quiet. 5.7 two definitions of one tag in the same file. A forward declaration stays quiet. A tag defined again in another file stays not decided.
- 6.1 a bit-field whose written type is plain `int`, `char`, `short`, `long`, `float`, `double`, or an enum. `unsigned`, `signed int`, and `_Bool` are quiet. A colon in `? :` is quiet. A typedef and a macro stay not decided. 6.2 a named bit-field of `signed`, `signed int`, or plain `int` whose width is the literal `1`. `unsigned`, `_Bool`, and any other width are quiet. A typedef width stays not decided.
- 7.1 an octal constant. A lone `0`, a hex constant, and a float are quiet.
- 7.2 an unsuffixed octal or hex constant whose type is unsigned on both LP64 and LLP64. A `u` suffix, a decimal constant, and a value from `UINT_MAX` exclusive to `LLONG_MAX` are quiet. A long suffix in the 32-bit unsigned range stays not decided, because that range is unsigned only when `long` is 32 bits.
- 7.3 lowercase `L` suffix. The same tokens cite CERT DCL16-C.
- 7.4 a declaration `char *name = "..."`. `const char *`, `char const *`, and `char name[]` are quiet. `char * const` is cited, because the pointed-to char is mutable. A later assignment and a typedef for char stay not decided.
- 8.1 a file-scope function with no type word and no other name before it. `static name(void)` is cited. A typedef name stays quiet. An object and a declaration inside a function stay not decided. 8.2 an empty parameter list. A bare name is K&R only when declarations sit before the brace. `(void)`, a keyword type, and a typedef name plus a parameter are quiet. 8.3 two declarations in one file of the same function whose parameter counts differ. The same sites cite CERT DCL40-C. An empty `()`, a parameter type, and another file stay not decided. 8.6 an external function defined more than once in the files on the command line. `static` is quiet. An object, a tentative definition, and a K&R definition stay not decided. 8.10 the word `inline` with no `static` on that declaration. `static` inside the parameter list does not count. 8.11 an `extern` array whose outer bound is empty. A bound inside a parameter list is quiet. 8.12 an implicit enumerator whose value equals another in that list. An explicit repeat is quiet. A value that is not an integer literal, a list with a preprocessor line, and a colon before the brace stay not decided. 8.14 the word `restrict`.
- 9.1 the same uninitialized read as EXP33-C.
- 9.2 an array, struct, or union object initialized with a number. A brace, a string, a scalar, and a pointer stay quiet. A missing inner brace, a macro, and a typedef stay not decided. 9.4 the same `.name` or simple `[index]` designator repeated in one brace initializer. A nested brace is another object. A positional overlap stays not decided. 9.5 an array with an empty bound whose initializer uses a designator. An explicit bound and a positional list stay quiet. A macro bound stays not decided.
- 11.1 a cast to a function pointer, or a cast of a function named in this file to some other type. A declaration and `sizeof` stay quiet. A function named only in another file stays not decided. 11.8 a cast that removes `const` or `volatile` from the pointed-to type of a name, or of `a->field` and `a->field[i]` when that field is a pointer to a qualified type. `sizeof` is quiet. A cast of a call, and a typedef that hides the qualifier, stay not decided. 11.9 integer `0` cast to a pointer, or compared or assigned to a simple pointer name. `NULL` and `nullptr` are quiet. A typedef that hides the pointer stays not decided.
- 12.2 a shift whose count is a negative literal or a literal of 64 or more. The same shift cites CERT INT34-C. A count in 0..63, and a shift written in a macro, stay not decided.
- 12.3 the comma operator. An argument comma, an initializer comma, and `for (int i = 0, j = 0;;)` are quiet. `for (i = 0, j = 0;;)` and `(1, 2)` are the operator. A typedef name before the declarator counts as a for-init declaration.
- 12.5 `sizeof` of a parameter whose declarator contains `[]`. `sizeof` of a pointer parameter, of a local array, and of `a[0]` are quiet. An array parameter whose brackets are hidden by a typedef, and a K&R definition, stay not decided.
- 13.1 a brace initializer that increments or assigns. `.name =` and `[0] =` are designators. A call, a volatile read, and an initializer that is not a brace list stay not decided. 13.2 an assignment `i = i++` or `i = ++i`, or a call argument that increments a name also used in that call. The same sites cite CERT EXP30-C. `i = i + 1`, `f(i, i)`, and a `for` increment are quiet. A side effect through a pointer, a call, a volatile, or a comparison stays not decided. 13.4 an assignment whose result is used. `a = b`, a declaration initializer, an enumerator, a for-init, and a for-increment are quiet. `==`, `!=`, `<=`, and `>=` are quiet. 13.5 the right operand of `&&` or `||` increments or assigns. A call on that side stays not decided. 13.6 a parenthesized `sizeof` operand that increments, assigns, or calls.
- 14.1 a `for` whose init writes `float` or `double` on the counter. A pointer to one of those is quiet. A typedef, and a counter declared outside the `for`, stay not decided. The same `for` cites CERT FLP30-C. 14.3 the controlling expression of `if`, `while`, `switch`, or `for` is a numeric literal. `for (;;)` has no expression and is quiet. An expression that folds to a constant stays not decided.
- 15.2 a `goto` whose label is missing or earlier in the function. 15.3 a `goto` whose label is in a block that does not enclose the `goto`. 15.4 a loop with more than one `break` or outward `goto`. A `break` inside a nested loop or a `switch` belongs to that statement.
- 15.6 the body of `if`, `else`, `for`, `while`, or `do` is not a brace block. `else if` is accepted. The inner `if` is checked on its own. A `while` that closes a `do` is not treated as a loop body.
- 15.7 an `if` / `else if` chain with no final `else`. A plain `if`, and an `if` with only an `else`, are quiet.
- 16.2 a `case` or `default` whose closest compound is not the switch body. A label of a nested `switch` stays with that switch. 16.3 a switch clause that has statements and does not end in `break`. A brace block is followed to its last statement. `return`, `goto`, `continue`, and `exit` still count, including when every path of an `if` / `else` is one of those. 16.4 a switch with no `default`. 16.5 a `default` that is neither first nor last. 16.6 a switch with fewer than two labels. CERT MSC17-C is the fall-through only: the last label, a jump, an `if` whose every path jumps, and a comment that says fall are quiet.
- 16.7 a `switch` whose loosest operator is `==`, `!=`, `<`, `>`, `<=`, `>=`, `&&`, `||`, or `!`. An identifier stays not decided. A comparison under `+`, `?`, or bitwise `&` stays not decided.
- 17.1 `<stdarg.h>` and `va_list` / `va_start` / `va_arg` / `va_end` / `va_copy`.
- 17.2 a function on a cycle of direct calls. Function pointers are not followed. Two functions are the same only when their names match exactly.
- 17.4 a `return` with no expression in a function that returns a value. A `return;` in a void function is quiet. A character constant between `return` and `;` is an expression. A path with no `return` keyword stays not decided.
- 17.6 the word `static` between `[` and `]`.
- 17.8 a simple parameter that is assigned or incremented. `==`, `*p =`, `p->x =`, and `p[i] =` are quiet.
- 18.5 three or more `*` before a declarator name. `const` may sit between the stars. A typedef, a macro, and parentheses around the star stay not decided. 18.6 `return &` of a non-static local or a parameter. A static local, a member, and an element are quiet. An address stored and returned later stays not decided. 18.7 the last member of a struct is an incomplete array, written `name[]`. `name[4]` is quiet.
- 19.2 the word `union`.
- 20.1 `#include` after other code. 20.2 a header name containing `'`, `"`, `\`, `/*`, or `//`. 20.3 an `#include` that is not `<name>` or `"name"`. 20.4 a macro whose name is a keyword. 20.5 `#undef`. 20.7 a function-like macro parameter used in the replacement and not wrapped in parentheses. An operand of `#` or `##` is quiet. 20.10 `#` or `##` in a macro replacement. A hash inside a string or a comment on that line is quiet. 20.11 a parameter that follows `#` and is immediately followed by `##`. 20.12 a parameter used both as a `#` or `##` operand and plainly elsewhere. 20.13 a `#` line that is not a preprocessing directive. A digit after `#` is a line marker and is quiet. 20.14 a conditional inclusion that is not opened and closed in the same file.
- 21.1 `#define` or `#undef` of a reserved identifier. 21.3 and Directive 4.12 allocation. 21.4 `setjmp`. 21.5 signals. 21.6 `stdio` calls and `<stdio.h>`. 21.7 `ato*`. 21.8 `abort`, `exit`, `getenv`, `system`. 21.9 `qsort` and `bsearch`. 21.10 time. 21.11 `<tgmath.h>`. 21.12 `fenv`. 21.19 a store of `getenv`, `setlocale`, `localeconv`, or `strerror` into a simple `char *` whose pointee is not const. `const char *` is quiet. `char * const` is cited. A store through `*` or `.`, and `asctime` or `ctime`, stay not decided. 21.20 a pointer stored from `getenv`, `setlocale`, `localeconv`, `strerror`, `asctime`, `ctime`, `gmtime`, or `localtime`, used after another call of that same function. The same sites cite CERT ENV34-C. A use inside a call, and a use after a conditional, stay not decided.
- 22.2 the same `free` of an argument that starts with `&` as MEM34-C. 22.5 `*fp`, `fp->`, or `fp[` when `fp` is a simple `FILE *`. A typedef and a `FILE **` stay not decided.
- 22.6 a use of `fp` after `fclose(fp)` on the same straight line. The same sites cite CERT FIO46-C. `fp = NULL` clears it. `fclose` of a member or a cast, a nested brace, another call, and a conditional stay not decided.

CERT C, same standard of evidence:

- CON36-C `cnd_wait` or `cnd_timedwait` outside a `for`, `while`, or `do`. The same call inside one of those loops is quiet.
- DCL31-C a name used in a block before its declaration in that block. A nested brace and a file-scope name stay not decided. DCL37-C a macro or function we define whose name is reserved (`_Upper`, `__foo`, or a file-scope `_name`). DCL38-C a struct member written `name[]` that is not last, or that is the only member. `name[4]`, and a last `name[]` after another member, are quiet. A typedef and a macro stay not decided. DCL40-C the same disagreeing declarations as 8.3.
- DCL41-C a declaration before the first `case` in a `switch`. The type words we recognize are in `declWords` in `src/check.nim`. A typedef we have never seen is not decided.
- ENV30-C a write through `*p` or `p[i]` after `p` was stored from `getenv`, `setlocale`, `localeconv`, or `strerror` on this straight line. A write after a conditional, and a write through a member, stay not decided. ENV33-C `system`.
- ENV34-C the same sites as 21.20.
- ERR33-C the return value of an allocation or a file call is thrown away. Assignment and `return` count as using the value. A value that is stored and never tested is not decided. `printf` and `scanf` are not in this row.
- ERR34-C `atof`, `atoi`, `atol`, `atoll`.
- EXP30-C the same sites as 13.2.
- EXP33-C a scalar local with no initializer, read on the same straight line. The same read cites MISRA 9.1. `s.x =`, `&x`, an array, and a typedef stay quiet. A nested brace, a call, and a conditional clear the trail.
- EXP34-C `*p`, `p->`, or `p[` after `p = 0`, `p = NULL`, or `p = nullptr` on the same straight line. A nested brace, a call, and a conditional clear the trail. A null from a cast or a call stays not decided.
- EXP37-C a call whose argument count differs from the definition in the same file. `(void)` is zero. An empty `()` is not a count. A variadic definition is cited when fewer arguments are passed than the fixed parameters. A prototype, a function in another file, and the argument types stay not decided.
- FIO30-C a `printf` or `scanf` family call whose format argument is not a string literal. Adjacent literals, a wide prefix (`L`, `u`, `U`, `u8`), and parentheses count as one literal. A literal built from user data, and a call through a pointer, stay not decided.
- FIO34-C `getc`, `getchar`, or `fgetc` stored into a `char` this function declares, including `signed char`, `unsigned char`, a one-index array, and a dereference of `char *`. A typedef, a declaration in another file, a call through a pointer, and a store into the pointer itself stay not decided.
- FIO46-C the same sites as 22.6.
- FLP30-C the same `for` as 14.1.
- INT33-C a `/` or `%` whose divisor is an integer literal zero. Any other divisor stays not decided.
- INT34-C the same shift as 12.2.
- MEM30-C a use of `p` after `free(p)` on the same straight line. `p = NULL` clears it. `free(p->x)`, `realloc`, a nested brace, another call, and a conditional stay not decided.
- MEM34-C `free` of an argument that starts with `&`. `free(p)`, `buf_free(&buf)`, a cast, and `&*` stay quiet.
- MSC24-C the obsolescent calls listed in `certCallRows` in `src/rules.nim`, including `fopen`.
- MSC30-C `rand`.
- MSC37-C a non-void function with no `return`. `void` and `void *` are told apart. A function that always exits through another call is still cited. `_Noreturn` is not seen.
- PRE11-C a macro whose replacement ends with `;`. A semicolon inside a string or a character constant is quiet.
- PRE31-C a same-file function-like macro whose parameter is used plainly more than once, invoked with an argument that increments, assigns, or calls. `==`, `!=`, `<=`, and `>=` are quiet. `sizeof` is quiet. A macro defined in another file stays not decided.
- STR31-C `strcpy` or `strcat` of a string literal into a `char` array whose bound is a smaller decimal literal. The characters of the literal are kept beside the `"` token. A source that is not a literal, and a bound that is not a literal, stay not decided and are counted as a near miss. STR38-C a narrow string function called with a wide string literal, or a wide string function called with a narrow string literal. `L`, `u`, `U`, and `u8` mark a wide literal. A string that is not a literal stays not decided.

On the offside native sources the live citations have been `fclose` with an ignored return, `fopen` as MSC24-C, and the reserved macros `_DARWIN_C_SOURCE` and `_POSIX_C_SOURCE`. The brace, switch, and missing-return rows have been clean there.

## What is not decided

Overflow, a shift count that may fit the operand, a null other than a literal on one straight line, an uninitialized read off that line, a use after free off that line, an address of an automatic copied into another object, free of a non-allocated pointer that is not written as `&`, allocation size, string bounds, argument types, an argument count for a function this file does not define, an unsequenced side effect other than `i = i++` or a repeated argument, errno, and signal safety need a value analysis. They are listed by `cite --matrix`. That list is the public face of the gap.

Closing it means integer, pointer, and floating-point domains, an entry point, and stubs for the C library and the operating system. That is the shape of Astrée, and of three free programs: Frama-C Eva (division by zero, an invalid shift, overflow, an uninitialized read, a dangling pointer, an out-of-bounds access), Infer Pulse (a null dereference, use after free, a leak), and GCC `-fanalyzer` (the same bugs along a path). The literal slices of division, shift, a straight-line null, `i = i++`, an uninitialized read, a use after `free`, a direct `return &` of an automatic, `free` of `&`, a bare `return` in a non-void function, a use after `fclose`, a pointer used after a second `getenv`, a bit-field of plain `int` or `char`, a signed bit-field of width `1`, a repeated designator, a non-const `char *` stored from `getenv` or `strerror`, an argument count against a function defined in the same file, a number used to initialize an aggregate, a dereference of `FILE *`, a file-scope function with no type, a cast that strips `const` from a visible pointer, a self-assignment, an unsized array with a designator, a cast to or from a function pointer, an integer zero used as a pointer, and a wide or narrow string literal passed to the other kind of function, a repeated name in one block, a tag defined twice in one file, two declarations of one function that disagree, a use before the declaration, and a write through the pointer from `getenv` are rows here. The rest of each alarm stays listed. Those programs are not shipped. VAST and MLIR carry a Clang AST into an IR. They do not contain these guidelines. A new front end is not the next row.

The hope is that `cite` grows until the not-decided list is only the guidelines that truly need that model, and that each decided row stays backed by a test. The hope is not a green run that an auditor would mistake for a qualification.

## Layout

- `src/lex.nim` turns a translation unit into tokens. Comments and character constants are not tokens. A string literal is a token whose text is `"`, and its contents are not kept. A preprocessor directive, including a backslash-newline, is one token. A `.sc` file, and any source with a trailing colon that opens an indented block, is spaced C: that colon becomes `{` and a newline that ends a statement becomes `;`. The line numbers stay the spaced lines. A label, `case`, `default`, and host C keep their colons. `--diff-emit` compares that restoration with `offside emit` and is not a guideline. `--map` reads `host-line spaced-line` pairs and prints the spaced line for a host file. `--witness` prints the smallest brace-bounded fragment around a citation. A run prints `near ID count` when a partial row saw its residue and did not cite. The null atom of EXP34-C is one straight-line lattice. A `#if` keeps a fact, or a repeated name, only when every side agrees.
- `src/rules.nim` is the table. A library ban is a row. A CERT citation on the same call is a row in `certCallRows`. A guideline we know and do not check is a row in `undecidedRows`. `checkedIds` is what `--matrix` prints. `partialIds` names a row that is both checked and not decided.
- `src/check.nim` walks the tokens: calls, discarded returns, brace bodies, switches, recursion.
- `src/cite.nim` is the command, the self-test, and the printed matrix.
- `Makefile` builds `build/cite` with Nim. `make test` runs `--self-test`.

`build/` is gitignored. Nim 2.4 is enough. The binary is about 235 KB.

The version is `citeVersion` in `src/cite.nim`. `cite --version` prints it.

```
make
build/cite --version
build/cite --self-test
build/cite --matrix
build/cite path/to/src
build/cite --advisory path/to/src
```

From the offside checkout, `make -C c cite` builds this tree and runs it on `c/src`. Offside gitignores this directory. This repo is the source of truth. It is https://github.com/tpqwz/cite. Push only when the author asks. A tag `v` plus `citeVersion` publishes a prerelease. Linux and Windows are required. macOS is included when a runner accepts the job. The tag has to match `cite --version`.

## How to add a row

1. Put the detection in `rules.nim` or `check.nim`.
2. Add the id to `checkedIds`. Give it a count in the sample inside `selfTest`. The test fails when that count is wrong, when the id is missing, when a rule-table id is off `checkedIds`, or when a checked id is still in `undecidedRows`.
3. Leave the id in `undecidedRows` only when the check is partial, and add it to `partialIds`. A full check comes off `undecidedRows`. 2.1, 2.2, 5.1, 5.2, 5.7, 6.1, 6.2, 7.2, 7.4, 8.1, 8.3, 8.6, 8.12, 9.1, 9.2, 9.4, 9.5, 11.1, 11.8, 11.9, 12.2, 12.5, 13.1, 13.2, 13.5, 14.1, 14.3, 16.7, 17.4, 18.5, 18.6, 21.19, 21.20, 22.2, 22.5, 22.6, DCL31-C, DCL38-C, DCL40-C, ENV30-C, ERR33-C, ENV34-C, EXP30-C, EXP33-C, EXP34-C, EXP37-C, FIO30-C, FIO34-C, FIO46-C, FLP30-C, INT33-C, INT34-C, MEM30-C, MEM34-C, PRE31-C, STR31-C, and STR38-C stay in both.
4. Run `make test`, then `build/cite ../c/src`, and read the new citations before calling the row done.

A row that fires on the offside sources is a result to report. A row that stays quiet there is done only when the self-test shows it can fire.

## Hopes

The author wants one checker that can be aimed at full MISRA C and full CERT C without renting the report. The path is this matrix, grown one decided row at a time, with the undecided rows left in the open.

CERT is the side that can carry real wording, because the SEI text is public. MISRA stays numbers until the author supplies the document. Both standards belong in the same binary. A project that only wants the citations runs `cite` on a directory.

The further hope is that the not-decided list shrinks for the rules a deeper analysis can actually settle, and that `cite` never prints a clean bill for a rule it did not judge. The offside converter is the program the author wants to be able to defend. `cite` is how that defense stays visible.
