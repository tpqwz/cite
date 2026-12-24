## The decidable MISRA C:2012 rows.
## A new library ban is a row here. Rules that need values are not rows.

type
  Rule* = object
    id*: string
    extra*: string
    what*: string
  CertCite* = object
    id*: string
    detail*: string

const
  callRows = [
    ("malloc", "21.3", "Dir 4.12", "allocation"),
    ("calloc", "21.3", "Dir 4.12", "allocation"),
    ("realloc", "21.3", "Dir 4.12", "allocation"),
    ("aligned_alloc", "21.3", "Dir 4.12", "allocation"),
    ("free", "21.3", "Dir 4.12", "allocation"),
    ("setjmp", "21.4", "", "setjmp"),
    ("longjmp", "21.4", "", "setjmp"),
    ("signal", "21.5", "", "signal"),
    ("raise", "21.5", "", "signal"),
    ("abort", "21.8", "", "stdlib process"),
    ("exit", "21.8", "", "stdlib process"),
    ("_Exit", "21.8", "", "stdlib process"),
    ("quick_exit", "21.8", "", "stdlib process"),
    ("getenv", "21.8", "", "stdlib process"),
    ("system", "21.8", "", "stdlib process"),
    ("bsearch", "21.9", "", "bsearch or qsort"),
    ("qsort", "21.9", "", "bsearch or qsort"),
    ("atof", "21.7", "", "ato* conversion"),
    ("atoi", "21.7", "", "ato* conversion"),
    ("atol", "21.7", "", "ato* conversion"),
    ("atoll", "21.7", "", "ato* conversion"),
    ("va_start", "17.1", "", "stdarg"),
    ("va_arg", "17.1", "", "stdarg"),
    ("va_end", "17.1", "", "stdarg"),
    ("va_copy", "17.1", "", "stdarg"),
    ("fopen", "21.6", "", "stdio"),
    ("freopen", "21.6", "", "stdio"),
    ("fclose", "21.6", "", "stdio"),
    ("fflush", "21.6", "", "stdio"),
    ("fread", "21.6", "", "stdio"),
    ("fwrite", "21.6", "", "stdio"),
    ("fseek", "21.6", "", "stdio"),
    ("ftell", "21.6", "", "stdio"),
    ("rewind", "21.6", "", "stdio"),
    ("fgetpos", "21.6", "", "stdio"),
    ("fsetpos", "21.6", "", "stdio"),
    ("clearerr", "21.6", "", "stdio"),
    ("feof", "21.6", "", "stdio"),
    ("ferror", "21.6", "", "stdio"),
    ("remove", "21.6", "", "stdio"),
    ("rename", "21.6", "", "stdio"),
    ("tmpfile", "21.6", "", "stdio"),
    ("tmpnam", "21.6", "", "stdio"),
    ("setvbuf", "21.6", "", "stdio"),
    ("setbuf", "21.6", "", "stdio"),
    ("fprintf", "21.6", "", "stdio"),
    ("printf", "21.6", "", "stdio"),
    ("sprintf", "21.6", "", "stdio"),
    ("snprintf", "21.6", "", "stdio"),
    ("vfprintf", "21.6", "", "stdio"),
    ("vprintf", "21.6", "", "stdio"),
    ("vsprintf", "21.6", "", "stdio"),
    ("vsnprintf", "21.6", "", "stdio"),
    ("fscanf", "21.6", "", "stdio"),
    ("scanf", "21.6", "", "stdio"),
    ("sscanf", "21.6", "", "stdio"),
    ("vfscanf", "21.6", "", "stdio"),
    ("vscanf", "21.6", "", "stdio"),
    ("vsscanf", "21.6", "", "stdio"),
    ("fgetc", "21.6", "", "stdio"),
    ("fgets", "21.6", "", "stdio"),
    ("fputc", "21.6", "", "stdio"),
    ("fputs", "21.6", "", "stdio"),
    ("getc", "21.6", "", "stdio"),
    ("getchar", "21.6", "", "stdio"),
    ("gets", "21.6", "", "stdio"),
    ("putc", "21.6", "", "stdio"),
    ("putchar", "21.6", "", "stdio"),
    ("puts", "21.6", "", "stdio"),
    ("ungetc", "21.6", "", "stdio"),
    ("perror", "21.6", "", "stdio"),
    ("clock", "21.10", "", "time"),
    ("difftime", "21.10", "", "time"),
    ("mktime", "21.10", "", "time"),
    ("time", "21.10", "", "time"),
    ("asctime", "21.10", "", "time"),
    ("ctime", "21.10", "", "time"),
    ("gmtime", "21.10", "", "time"),
    ("localtime", "21.10", "", "time"),
    ("strftime", "21.10", "", "time"),
    ("feclearexcept", "21.12", "", "fenv"),
    ("fegetexceptflag", "21.12", "", "fenv"),
    ("feraiseexcept", "21.12", "", "fenv"),
    ("fesetexceptflag", "21.12", "", "fenv"),
    ("fetestexcept", "21.12", "", "fenv"),
    ("fegetround", "21.12", "", "fenv"),
    ("fesetround", "21.12", "", "fenv"),
    ("fegetenv", "21.12", "", "fenv"),
    ("feholdexcept", "21.12", "", "fenv"),
    ("fesetenv", "21.12", "", "fenv"),
    ("feupdateenv", "21.12", "", "fenv"),
  ]
  headerRows = [
    ("stdarg.h", "17.1", "stdarg"),
    ("setjmp.h", "21.4", "setjmp"),
    ("signal.h", "21.5", "signal"),
    ("stdio.h", "21.6", "stdio"),
    ("tgmath.h", "21.11", "tgmath"),
    ("time.h", "21.10", "time"),
    ("fenv.h", "21.12", "fenv"),
  ]
  useRows = [
    ("va_list", "17.1", "stdarg"),
  ]
  ## Same fact as a MISRA row, also a CERT rule whose text is public.
  certCallRows = [
    ("system", "ENV33-C", "calls system"),
    ("atof", "ERR34-C", "string to number without an error return"),
    ("atoi", "ERR34-C", "string to number without an error return"),
    ("atol", "ERR34-C", "string to number without an error return"),
    ("atoll", "ERR34-C", "string to number without an error return"),
    ("atof", "MSC24-C", "obsolescent function"),
    ("atoi", "MSC24-C", "obsolescent function"),
    ("atol", "MSC24-C", "obsolescent function"),
    ("atoll", "MSC24-C", "obsolescent function"),
    ("asctime", "MSC24-C", "obsolescent function"),
    ("ctime", "MSC24-C", "obsolescent function"),
    ("fopen", "MSC24-C", "obsolescent function"),
    ("freopen", "MSC24-C", "obsolescent function"),
    ("rewind", "MSC24-C", "obsolescent function"),
    ("setbuf", "MSC24-C", "obsolescent function"),
    ("gets", "MSC24-C", "obsolescent function"),
    ("rand", "MSC30-C", "rand"),
  ]
  ## Guidelines that need values, linkage, or a whole program. Listed so a
  ## clean run cannot be read as a proof.
  undecidedRows = [
    ("2.1", "code unreachable only because of a value, a preprocessor branch, or a jump that is itself unreachable, is not seen"),
    ("2.2", "a dead store other than a name assigned to itself is not seen"),
    ("5.1", "an object, a macro, and the C90 six-character case-insensitive limit, are not seen"),
    ("5.2", "a member of an anonymous struct joined into the enclosing struct, a file-scope object, a function declarator, and a name repeated across a preprocessor line, are not seen"),
    ("5.3", "a member, a typedef used before its declaration, a typedef from a closed nested brace, a name from another file, a bare K&R name in the parameter list, are not seen"),
    ("5.4", "a macro defined in a file that was not passed is not seen"),
    ("5.5", "a macro from another file, a difference in case, and the C90 six-character limit, are not seen"),
    ("5.6", "a file that was not passed is not seen"),
    ("5.7", "a tag defined again in another file is not seen"),
    ("5.8", "a typedef used before its declaration, a static object, and a file that was not passed, are not seen"),
    ("5.9", "a block-scope static, a typedef used before its declaration, and a file that was not passed, are not seen"),
    ("6.1", "a typedef or a macro used as the bit-field type is not seen"),
    ("6.2", "a typedef width, an unnamed field, and a width that is not the literal 1, are not seen"),
    ("7.2", "a constant whose unsigned type depends on the width of long is not seen"),
    ("7.4", "a pointer typedef of two or more stars, an array typedef, a typedef used before its declaration, a declarator after a comma in a for, and a function or array declarator, are not seen"),
    ("8.1", "an object and a declaration inside a function are not seen"),
    ("8.3", "a parameter type, an empty (), and a declaration in another file, are not seen"),
    ("8.6", "a typedef used before its declaration, an object definition, a tentative definition, a K&R definition, and a definition in a file that was not passed, are not seen"),
    ("8.7", "one file on the command line, and a different object of the same name in another file, are not seen"),
    ("8.12", "an enumerator value that is not an integer literal, a list that contains a preprocessor line, or a colon before the brace, is not seen"),
    ("9.1", "a read in a nested brace, in a call, or after a conditional, and a typedef or an array, are not seen"),
    ("9.2", "a missing inner brace, a macro initializer, a typedef, and a pointer to an array are not seen"),
    ("9.4", "a positional overlap, and a designator that is not .name or a simple index, are not seen"),
    ("9.5", "an array bound written as a macro, and a designator that is not .name or [index] =, are not seen"),
    ("11.1", "a conversion without a cast, and a function named only in another file, are not seen"),
    ("11.3", "a typedef, void *, a call, a member, and a name declared in another file, are not seen"),
    ("11.4", "a typedef, a call, a pointer to void, and a name declared in another file, are not seen"),
    ("11.6", "a typedef, a call, a member, and a name declared in another file, are not seen"),
    ("11.7", "an integer, a pointer to void, a typedef, a call, and a member, are not seen"),
    ("11.5", "a typedef, a call, a member, and a name declared in another file, are not seen"),
    ("11.8", "a dot while a pointer remains, three stars before the name, and four stars on the declarator, are not seen"),
    ("11.9", "a parenthesized array, a typedef used before its declaration, NULL, nullptr, and an expression other than parentheses around an integer zero, are not seen"),
    ("13.1", "a call, a volatile read, and an initializer that is not a brace list, are not seen"),
    ("13.2", "a side effect through a pointer, a call, a volatile, a comparison, or a modification outside an assignment or a call argument, is not seen"),
    ("13.5", "a parenthesized name this file does not declare as a function, and a call hidden by a macro, are not seen"),
    ("14.1", "a loop counter whose floating type is not written in the for-init is not seen"),
    ("12.2", "a shift count in 0..63, a count written as a sum or a product, a known count inside a call or if parentheses, a count that is not known on this straight line, or a shift written in a macro, is not seen"),
    ("12.5", "an array parameter whose brackets are hidden by a typedef, and a K&R definition, are not seen"),
    ("14.3", "a shift of a negative value or by a count outside 0..63, ++, --, a ~ or ! whose operand is not a known value, ~=, a compound assignment of a name that is not known, an assignment whose left side is not one name, && or || with an unknown side, an increment, or a call, and a bare assignment after && or ||, any other fold, a / or % by zero, negation that does not fit in int64, and a known name inside a nested brace, are not seen"),
    ("14.4", "a name, a call, and a member used as the controlling expression are not seen"),
    ("16.7", "a switch expression whose boolean type is not the top-level operator is not seen"),
    ("17.4", "a path that leaves a non-void function without a return keyword is not seen"),
    ("17.7", "a call through a pointer, and a function defined in a file that was not passed, are not seen"),
    ("18.2", "subtraction of pointers of the same type, or of an unknown type, is not seen"),
    ("18.4", "more than five subscripts, a third member, a typedef, a call, sizeof, an operator past the three-hop walk back to the pointer, a parenthesized 1 - &name used as an operand, a parenthesized 1 - &obj.member used as an operand, a later operator after ++ or -- glued to &, a qualifier between a star and the name, a function-pointer cast, a cast of a character constant, a member after more than five subscripts, a member declared in another file, an address on the right of - or -= whose other operand is not a known non-pointer, an address of a member on the left of - whose other operand is not a known non-pointer, and a call after &, are not seen"),
    ("18.5", "a call, a typedef in the condition or the increment of a for, a level that differs across #if, and a macro are not seen"),
    ("18.6", "a store other than p = &name, p = &(name), p = (&name), p = (int *)&name, p = &name.member, p = &name.mid.member, p = &array[index], p = &array[index].member, p = &array[index].mid.member, p = &name.member[index], p = &name.mid.member[index], p = &name.member[index].member, p = &name.member[index].mid.member, p = &name.member[index].member[index], p = &name.member[index].member[index].member, p = &name.member[index].member[index].mid.member, or q = p, more than five subscripts, a third member, a third member after a subscript of a member, a third member after the later subscript, an arrow, a pointer element, a parameter array, a nested brace, a call, a conditional, a function declarator, a parameter of a function type, a copy inside a for, and a pointer-to-array used as an array, are not seen"),
    ("18.8", "a bound whose name this file does not declare is not seen"),
    ("20.8", "a name that is not an object-like macro defined in this file, a function-like macro, a multi-character constant, an unknown escape, a name on a skipped side, a defined test whose two values disagree, two unknown defined tests, and a negative shift, a count outside 0..63, a division by zero, or an overflow on an evaluated side, are not seen"),
    ("21.19", "a store through a pointer or a member, including a star written before the parentheses and (*name) =, a copy after a conditional, and a typedef used before its declaration, are not seen"),
    ("21.20", "a use inside a call, in a nested brace, or after a conditional, is not seen"),
    ("22.2", "free of a cast, of a call, or of an expression that does not start with &, is not seen"),
    ("22.5", "a FILE pointer hidden by a typedef, and a pointer to a FILE pointer, are not seen"),
    ("22.6", "fclose of a member or a cast, and a use in a nested brace or after another call or a conditional, are not seen"),
    ("1.1", "needs values, which are not modelled"),
    ("1.2", "needs types, which are not modelled"),
    ("1.3", "needs values, which are not modelled"),
    ("1.4", "not written yet; the parse can decide this"),
    ("2.3", "not written yet; the parse can decide this"),
    ("2.5", "not written yet; the parse can decide this"),
    ("8.4", "needs the whole program or linkage"),
    ("8.5", "needs the whole program or linkage"),
    ("8.8", "not written yet; the parse can decide this"),
    ("8.9", "needs the whole program or linkage"),
    ("8.13", "needs types, which are not modelled"),
    ("9.3", "not written yet; the parse can decide this"),
    ("10.1", "needs types, which are not modelled"),
    ("10.2", "needs types, which are not modelled"),
    ("10.3", "needs types, which are not modelled"),
    ("10.4", "needs types, which are not modelled"),
    ("10.5", "needs types, which are not modelled"),
    ("10.6", "needs types, which are not modelled"),
    ("10.7", "needs types, which are not modelled"),
    ("10.8", "needs types, which are not modelled"),
    ("11.2", "needs types, which are not modelled"),
    ("12.1", "not written yet; the parse can decide this"),
    ("12.4", "needs values, which are not modelled"),
    ("13.3", "not written yet; the parse can decide this"),
    ("14.2", "not written yet; the parse can decide this"),
    ("16.1", "not written yet; the parse can decide this"),
    ("17.3", "not written yet; the parse can decide this"),
    ("17.5", "needs types, which are not modelled"),
    ("18.1", "needs values, which are not modelled"),
    ("18.3", "needs types, which are not modelled"),
    ("19.1", "needs values, which are not modelled"),
    ("20.6", "not written yet; the parse can decide this"),
    ("20.9", "not written yet; the parse can decide this"),
    ("21.2", "not written yet; the parse can decide this"),
    ("21.13", "needs types, which are not modelled"),
    ("21.14", "needs types, which are not modelled"),
    ("21.15", "needs types, which are not modelled"),
    ("21.16", "needs types, which are not modelled"),
    ("21.17", "needs values, which are not modelled"),
    ("21.18", "needs values, which are not modelled"),
    ("22.1", "needs values, which are not modelled"),
    ("22.3", "needs values, which are not modelled"),
    ("22.4", "needs values, which are not modelled"),
    ("22.7", "needs values, which are not modelled"),
    ("22.8", "needs values, which are not modelled"),
    ("22.9", "needs values, which are not modelled"),
    ("22.10", "needs values, which are not modelled"),
    ("Dir 1.1", "a process or documentation matter, not a source property"),
    ("Dir 2.1", "a process or documentation matter, not a source property"),
    ("Dir 3.1", "a process or documentation matter, not a source property"),
    ("Dir 4.1", "needs values, which are not modelled"),
    ("Dir 4.2", "not written yet; the parse can decide this"),
    ("Dir 4.3", "not written yet; the parse can decide this"),
    ("Dir 4.4", "not written yet; the parse can decide this"),
    ("Dir 4.5", "not written yet; the parse can decide this"),
    ("Dir 4.6", "not written yet; the parse can decide this"),
    ("Dir 4.7", "needs values, which are not modelled"),
    ("Dir 4.8", "needs the whole program or linkage"),
    ("Dir 4.9", "not written yet; the parse can decide this"),
    ("Dir 4.11", "needs values, which are not modelled"),
    ("Dir 4.12", "the allocation functions are named by 21.3; the rest is not decided"),
    ("Dir 4.13", "needs values, which are not modelled"),
    ("Dir 4.14", "needs values, which are not modelled"),
    ("ARR30-C", "pointer and index bounds"),
    ("ARR32-C", "variable-length array size"),
    ("ARR38-C", "library function argument bounds"),
    ("CON37-C", "signal in a multithreaded program"),
    ("DCL30-C", "storage duration"),
    ("DCL31-C", "a use in a nested brace, and a file-scope use, are not seen"),
    ("DCL36-C", "conflicting linkage"),
    ("DCL38-C", "a flexible array hidden by a typedef or a macro is not seen"),
    ("DCL39-C", "padding leaked across a trust boundary"),
    ("DCL40-C", "an incompatible type, and a declaration in another file, are not seen"),
    ("ENV30-C", "a write after a conditional, and a fourth member, are not seen"),
    ("ENV31-C", "environment pointer invalidated"),
    ("ENV32-C", "exit handlers return normally"),
    ("ENV34-C", "a use inside a call, in a nested brace, or after a conditional, is not seen"),
    ("ERR30-C", "errno is thread and call sensitive"),
    ("ERR32-C", "indeterminate errno"),
    ("ERR33-C", "unchecked library errors"),
    ("EXP30-C", "a side effect through a pointer, a call, a volatile, a comparison, or a modification outside an assignment or a call argument, is not seen"),
    ("EXP32-C", "volatile accessed through a nonvolatile type"),
    ("EXP33-C", "a read in a nested brace, in a call, or after a conditional, and a typedef or an array, are not seen"),
    ("EXP34-C", "a null from a cast or a call, and a dereference in a nested brace or after a call or a conditional, are not seen"),
    ("EXP35-C", "temporary lifetime"),
    ("EXP37-C", "an argument type, a call through a pointer, and a function defined in another file, are not seen"),
    ("FIO30-C", "a literal format may be built from user data, and a call through a pointer is not seen"),
    ("FIO39-C", "flush between input and output"),
    ("FIO34-C", "a store through an unseen type, and a copy after a conditional, a call, or a nested brace, are not seen"),
    ("FIO46-C", "fclose of a member or a cast, and a use in a nested brace or after another call or a conditional, are not seen"),
    ("FIO40-C", "reset a string after fgets fails"),
    ("FLP30-C", "a loop counter whose floating type is not written in the for-init is not seen"),
    ("FLP32-C", "floating exceptions"),
    ("INT30-C", "unsigned wrap"),
    ("INT32-C", "signed overflow"),
    ("INT33-C", "a divisor inside a call, sizeof, or if / while / for / switch parentheses, a divisor after a conditional keyword, and any other divisor, are not seen"),
    ("INT34-C", "a shift count in 0..63, a count that is not known on this straight line, or a shift written in a macro, is not seen"),
    ("INT35-C", "integer precision"),
    ("INT36-C", "a conversion without a cast, a typedef, a call, and a member, are not seen"),
    ("MEM30-C", "free of a member or a cast, realloc, and a use in a nested brace or after another call or a conditional, are not seen"),
    ("MEM31-C", "free only what was allocated"),
    ("MEM34-C", "free of a cast, of a call, or of an expression that does not start with &, is not seen"),
    ("MEM35-C", "allocation size"),
    ("MEM36-C", "realloc alignment"),
    ("MSC32-C", "how a generator is seeded"),
    ("MSC33-C", "asctime argument range"),
    ("MSC38-C", "a predefined identifier that may be a macro"),
    ("PRE31-C", "a macro defined in another file is not seen"),
    ("SIG30-C", "async-signal-safe calls inside a handler"),
    ("STR31-C", "a destination whose bound is not a literal, and a source that is not a string literal, are not seen"),
    ("STR32-C", "wide and narrow strings"),
    ("STR34-C", "character converted to unsigned char"),
    ("STR38-C", "a string that is not a literal is not seen"),
    ("PRE30-C", "universal character name built by ##"),
    ("PRE32-C", "a macro defined in another file, and a library function not named here, are not seen"),
    ("EXP36-C", "pointer cast to a more strictly aligned type"),
    ("EXP39-C", "access through a pointer of an incompatible type"),
    ("EXP40-C", "modifying a constant object"),
    ("EXP42-C", "comparing padding bytes"),
    ("EXP43-C", "restrict-qualified pointers that alias"),
    ("EXP44-C", "a _Generic controlling expression, and an unparenthesized operand, are not seen"),
    ("EXP45-C", "an assignment inside a larger condition, and a while or for condition, are not seen"),
    ("EXP46-C", "bitwise operator on a boolean-like operand"),
    ("EXP47-C", "va_arg with the wrong type"),
    ("INT31-C", "integer conversion that loses or misreads data"),
    ("FLP34-C", "floating-point conversion out of range"),
    ("FLP36-C", "integer to floating-point precision"),
    ("FLP37-C", "comparing floating-point values by object representation"),
    ("ARR36-C", "subtracting or comparing pointers into different arrays"),
    ("ARR37-C", "pointer arithmetic on a pointer to a non-array object"),
    ("ARR39-C", "pointer arithmetic with an already scaled integer"),
    ("STR30-C", "modifying a string literal"),
    ("STR37-C", "character-handling argument not representable as unsigned char"),
    ("MEM33-C", "structure with a flexible array member copied or allocated statically"),
    ("FIO32-C", "file operation applied to a device"),
    ("FIO37-C", "fgets or fgetws result assumed nonempty"),
    ("FIO38-C", "copy of a FILE object"),
    ("FIO41-C", "stream macro argument with a side effect"),
    ("FIO42-C", "file left open"),
    ("FIO44-C", "fsetpos value not from fgetpos"),
    ("FIO45-C", "race between check and use of a file"),
    ("FIO47-C", "invalid format string"),
    ("SIG31-C", "shared object accessed in a signal handler"),
    ("SIG34-C", "signal called inside an interruptible handler"),
    ("SIG35-C", "return from a computational-exception handler"),
    ("CON30-C", "thread-specific storage cleanup"),
    ("CON31-C", "mutex destroyed while locked"),
    ("CON32-C", "bit-field data race"),
    ("CON33-C", "race inside a library function"),
    ("CON34-C", "shared object with the wrong storage duration"),
    ("CON35-C", "lock order and deadlock"),
    ("CON38-C", "condition variable safety and liveness"),
    ("CON39-C", "thread joined or detached twice"),
    ("CON40-C", "atomic variable referenced twice in one expression"),
    ("CON41-C", "function that can fail spuriously, not in a loop"),
    ("CON43-C", "data race"),
    ("MSC39-C", "va_arg on an indeterminate va_list"),
    ("MSC40-C", "constraint violation"),
    ("MSC41-C", "hard-coded sensitive data"),
  ]
  ## What --matrix prints as checked. Every rule-table id belongs here.
  ## --self-test fails when one is missing or has no counted case.
  checkedIds* = [
    "2.1", "2.2", "2.4", "2.6", "2.7", "3.1", "3.2", "4.1", "4.2", "4.10", "5.1", "5.2", "5.3", "5.4", "5.5", "5.6", "5.7", "5.8", "5.9", "6.1", "6.2", "7.1", "7.2", "7.3", "7.4", "8.1", "8.2", "8.3", "8.6", "8.7", "8.10", "8.11", "8.12", "8.14", "9.1", "9.2", "9.4", "9.5", "11.1", "11.3", "11.4", "11.5", "11.6", "11.7", "11.8", "11.9",
    "12.2", "12.3", "12.5",
    "13.1", "13.2", "13.4", "13.5", "13.6",
    "14.1", "14.3", "14.4",
    "15.1", "15.2", "15.3", "15.4", "15.5", "15.6", "15.7",
    "16.2", "16.3", "16.4", "16.5", "16.6", "16.7", "17.1", "17.2", "17.4", "17.6", "17.7", "17.8",
    "18.2", "18.4", "18.5", "18.6", "18.7", "18.8", "19.2",
    "20.1", "20.2", "20.3", "20.4", "20.5", "20.7", "20.8", "20.10", "20.11", "20.12", "20.13", "20.14",
    "21.1", "21.3", "21.4", "21.5", "21.6", "21.7", "21.8", "21.9", "21.10",
    "21.11", "21.12", "21.19", "21.20", "22.2", "22.5", "22.6",
    "CON36-C", "DCL16-C", "DCL31-C", "DCL37-C", "DCL38-C", "DCL40-C", "DCL41-C", "ENV30-C", "ENV33-C", "ENV34-C", "ERR33-C", "ERR34-C",
    "EXP30-C", "EXP33-C", "EXP34-C", "EXP37-C", "EXP44-C", "EXP45-C", "FIO30-C", "FIO34-C", "FIO46-C", "FLP30-C", "INT33-C", "INT34-C", "INT36-C",
    "MEM30-C", "MEM34-C", "MSC17-C", "MSC24-C", "MSC30-C", "MSC37-C", "PRE06-C", "PRE11-C", "PRE31-C", "PRE32-C", "STR31-C", "STR38-C",
  ]
  ## Checked for a slice, still not decided for the rest of the guideline.
  partialIds* = ["2.1", "2.2", "5.1", "5.2", "5.3", "5.4", "5.5", "5.6", "5.7", "5.8", "5.9", "6.1", "6.2", "7.2", "7.4", "8.1", "8.3", "8.6", "8.7", "8.12", "9.1", "9.2", "9.4", "9.5", "11.1", "11.3", "11.4", "11.5", "11.6", "11.7", "11.8", "11.9", "12.2", "12.5", "13.1", "13.2", "13.5", "14.1", "14.3", "14.4", "16.7", "17.4", "17.7", "18.2", "18.4", "18.5", "18.6", "18.8", "20.8", "21.19", "21.20", "22.2", "22.5", "22.6", "DCL31-C", "DCL38-C", "DCL40-C", "ENV30-C", "ERR33-C", "ENV34-C", "EXP30-C", "EXP33-C", "EXP34-C", "EXP37-C", "EXP44-C", "EXP45-C", "FIO30-C", "FIO34-C", "FIO46-C", "FLP30-C", "INT33-C", "INT34-C", "INT36-C", "MEM30-C", "MEM34-C", "PRE31-C", "PRE32-C", "STR31-C", "STR38-C"]
  keywordList = [
    "auto", "break", "case", "char", "const", "continue", "default", "do",
    "double", "else", "enum", "extern", "float", "for", "goto", "if", "inline",
    "int", "long", "register", "restrict", "return", "short", "signed", "sizeof",
    "static", "struct", "switch", "typedef", "union", "unsigned", "void",
    "volatile", "while", "_Alignas", "_Alignof", "_Atomic", "_Bool", "_Complex",
    "_Generic", "_Imaginary", "_Noreturn", "_Static_assert", "_Thread_local",
    "bool", "true", "false", "nullptr", "static_assert", "thread_local",
    "alignas", "alignof", "typeof", "typeof_unqual",
  ]

import std/options
import std/sets
import std/tables

var callTable = initTable[string, Rule]()
var headerTable = initTable[string, Rule]()
var useTable = initTable[string, Rule]()
var certCalls = initTable[string, seq[CertCite]]()
var keywords = initHashSet[string]()

for row in callRows:
  callTable[row[0]] = Rule(id: row[1], extra: row[2], what: row[3])
for row in headerRows:
  headerTable[row[0]] = Rule(id: row[1], extra: "", what: row[2])
for row in useRows:
  useTable[row[0]] = Rule(id: row[1], extra: "", what: row[2])
for name in keywordList:
  keywords.incl(name)
for row in certCallRows:
  certCalls.mgetOrPut(row[0], @[]).add CertCite(id: row[1], detail: row[2])

proc callRule*(name: string): Option[Rule] =
  if name in callTable: some(callTable[name]) else: none(Rule)

proc headerRule*(base: string): Option[Rule] =
  if base in headerTable: some(headerTable[base]) else: none(Rule)

proc useRule*(name: string): Option[Rule] =
  if name in useTable: some(useTable[name]) else: none(Rule)

proc isKeyword*(name: string): bool =
  name in keywords

proc certForCall*(name: string): seq[CertCite] =
  certCalls.getOrDefault(name)

const err33Names = [
  "malloc", "calloc", "realloc", "aligned_alloc",
  "fopen", "freopen", "fclose", "fflush", "fread", "fwrite",
  "fseek", "ftell", "fgetpos", "fsetpos", "remove", "rename",
  "tmpfile", "setvbuf",
]
var err33 = initHashSet[string]()
for name in err33Names:
  err33.incl(name)

proc ignoresResult*(name: string): bool =
  ## ERR33-C, the part a parse can see: the return value is not used.
  ## An assigned result that is never tested still needs values.
  name in err33

proc reservedName*(name: string): bool =
  ## Always reserved: underscore then uppercase, or two leading underscores.
  ## File-scope names with one leading underscore are also reserved. cite
  ## only applies this to macros and functions it defines, which are file scope.
  if name.len >= 2 and name[0] == '_' and (name[1] == '_' or name[1] in {'A' .. 'Z'}):
    return true
  name.len >= 1 and name[0] == '_'

proc undecided*(): seq[(string, string)] =
  for row in undecidedRows:
    result.add (row[0], row[1])

proc ruledIds*(): seq[string] =
  ## Ids the tables can emit. The matrix has to name each one.
  var seen = initHashSet[string]()
  for row in callRows:
    if row[1] notin seen:
      seen.incl(row[1])
      result.add(row[1])
  for row in headerRows:
    if row[1] notin seen:
      seen.incl(row[1])
      result.add(row[1])
  for row in useRows:
    if row[1] notin seen:
      seen.incl(row[1])
      result.add(row[1])
  for row in certCallRows:
    if row[1] notin seen:
      seen.incl(row[1])
      result.add(row[1])
