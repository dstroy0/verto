/-! The names, the marks and the texts of the languages, written by harness.py lng prove from name.tsv, mark.tsv,
<language>_text.tsv and python_chain.tsv of src/lng. -/

namespace LngText

/-- The words that no variable has, since one of the languages uses each of them. -/
def reserved : List String := [
  "auto", "break", "case", "char", "const", "continue", "default", "do",
  "double", "else", "enum", "extern", "float", "for", "goto", "if",
  "inline", "int", "long", "register", "restrict", "return", "short", "signed",
  "sizeof", "static", "struct", "switch", "typedef", "union", "unsigned", "void",
  "volatile", "while", "and", "as", "assert", "async", "await", "class",
  "def", "del", "elif", "except", "finally", "from", "global", "import",
  "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise",
  "try", "with", "yield", "match", "type", "print", "printf", "fputs",
  "puts", "fprintf", "putchar", "main", "stdin", "stdout", "stderr", "uint32_t",
  "int32_t", "uint64_t", "asm", "typeof", "unix", "linux", "range", "None",
  "True", "False", "EOF", "NULL", "BUFSIZ", "ctypes", "math", "abs",
  "exit", "abort", "int64_t", "sys", "os", "typing", "memset", "chain",
  "U32", "I32", "U64", "I64", "fractions", "calloc"]

/-- The names that Python gives a value before a program starts. -/
def given_ : List String := [
  "aiter", "all", "anext", "any", "ascii", "bin", "bool", "breakpoint",
  "bytearray", "bytes", "callable", "chr", "classmethod", "compile", "complex", "copyright",
  "credits", "delattr", "dict", "dir", "divmod", "enumerate", "eval", "exec",
  "filter", "format", "frozenset", "getattr", "globals", "hasattr", "hash", "help",
  "hex", "id", "input", "isinstance", "issubclass", "iter", "len", "license",
  "list", "locals", "map", "max", "memoryview", "min", "next", "object",
  "oct", "open", "ord", "property", "quit", "repr", "reversed", "round",
  "set", "setattr", "slice", "sorted", "staticmethod", "str", "sum", "super",
  "tuple", "vars", "zip", "Ellipsis", "NotImplemented", "StopIteration", "StopAsyncIteration", "KeyboardInterrupt",
  "SystemExit", "GeneratorExit", "BaseExceptionGroup", "ExceptionGroup"]

/-- The functions of the library of C (7.1.3), and those that gcc knows with no header. -/
def library : List String := [
  "remove", "rename", "tmpfile", "tmpnam", "fclose", "fflush", "fopen", "freopen",
  "setbuf", "setvbuf", "fscanf", "scanf", "snprintf", "sprintf", "sscanf", "vprintf",
  "fgetc", "fgets", "fputc", "getc", "getchar", "gets", "putc", "ungetc",
  "fread", "fwrite", "fgetpos", "fseek", "fsetpos", "ftell", "rewind", "clearerr",
  "feof", "ferror", "perror", "getline", "malloc", "calloc", "realloc", "free",
  "rand", "srand", "atoi", "labs", "div", "pow", "sqrt", "exp",
  "log", "sin", "cos", "tan", "floor", "ceil", "round", "fabs",
  "index", "signal", "raise", "strlen", "memcpy", "memset", "memcmp", "strcmp",
  "gamma", "y0", "y1", "yn", "j0", "j1", "jn", "ffs",
  "cabs", "cacos", "cacosh", "carg", "casin", "casinh", "catan", "catanh",
  "ccos", "ccosh", "cexp", "cimag", "clog", "conj", "cpow", "cproj",
  "creal", "csin", "csinh", "csqrt", "ctan", "ctanh", "isalnum", "isalpha",
  "isblank", "iscntrl", "isdigit", "isgraph", "islower", "isprint", "ispunct", "isspace",
  "isupper", "isxdigit", "tolower", "toupper", "feclearexcept", "fegetenv", "fegetexceptflag", "fegetround",
  "feholdexcept", "feraiseexcept", "fesetenv", "fesetexceptflag", "fesetround", "fetestexcept", "feupdateenv", "imaxabs",
  "imaxdiv", "strtoimax", "strtoumax", "wcstoimax", "wcstoumax", "localeconv", "setlocale", "longjmp",
  "fprintf", "fputs", "printf", "putchar", "puts", "vfprintf", "vfscanf", "vscanf",
  "vsnprintf", "vsprintf", "vsscanf", "abort", "abs", "aligned_alloc", "at_quick_exit", "atexit",
  "atof", "atol", "atoll", "bsearch", "exit", "getenv", "ldiv", "llabs",
  "lldiv", "mblen", "mbstowcs", "mbtowc", "qsort", "quick_exit", "strtod", "strtof",
  "strtol", "strtold", "strtoll", "strtoul", "strtoull", "system", "wcstombs", "wctomb",
  "memchr", "memmove", "strcat", "strchr", "strcoll", "strcpy", "strcspn", "strerror",
  "strncat", "strncmp", "strncpy", "strpbrk", "strrchr", "strspn", "strstr", "strtok",
  "strxfrm", "call_once", "cnd_broadcast", "cnd_destroy", "cnd_init", "cnd_signal", "cnd_timedwait", "cnd_wait",
  "mtx_destroy", "mtx_init", "mtx_lock", "mtx_timedlock", "mtx_trylock", "mtx_unlock", "thrd_create", "thrd_current",
  "thrd_detach", "thrd_equal", "thrd_exit", "thrd_join", "thrd_sleep", "thrd_yield", "tss_create", "tss_delete",
  "tss_get", "tss_set", "asctime", "clock", "ctime", "difftime", "gmtime", "localtime",
  "mktime", "strftime", "time", "timespec_get", "c16rtomb", "c32rtomb", "mbrtoc16", "mbrtoc32",
  "btowc", "fgetwc", "fgetws", "fputwc", "fputws", "fwide", "fwprintf", "fwscanf",
  "getwc", "getwchar", "mbrlen", "mbrtowc", "mbsinit", "mbsrtowcs", "putwc", "putwchar",
  "swprintf", "swscanf", "ungetwc", "vfwprintf", "vfwscanf", "vswprintf", "vswscanf", "vwprintf",
  "vwscanf", "wcrtomb", "wcscat", "wcschr", "wcscmp", "wcscoll", "wcscpy", "wcscspn",
  "wcsftime", "wcslen", "wcsncat", "wcsncmp", "wcsncpy", "wcspbrk", "wcsrchr", "wcsrtombs",
  "wcsspn", "wcsstr", "wcstod", "wcstof", "wcstok", "wcstol", "wcstold", "wcstoll",
  "wcstoul", "wcstoull", "wcsxfrm", "wctob", "wmemchr", "wmemcmp", "wmemcpy", "wmemmove",
  "wmemset", "wprintf", "wscanf", "iswalnum", "iswalpha", "iswblank", "iswcntrl", "iswctype",
  "iswdigit", "iswgraph", "iswlower", "iswprint", "iswpunct", "iswspace", "iswupper", "iswxdigit",
  "towctrans", "towlower", "towupper", "wctrans", "wctype", "acos", "asin", "atan",
  "atan2", "acosh", "asinh", "atanh", "cosh", "sinh", "tanh", "exp2",
  "expm1", "frexp", "ilogb", "ldexp", "log10", "log1p", "log2", "logb",
  "modf", "scalbn", "scalbln", "cbrt", "hypot", "erf", "erfc", "lgamma",
  "tgamma", "nearbyint", "rint", "lrint", "llrint", "lround", "llround", "trunc",
  "fmod", "remainder", "remquo", "copysign", "nan", "nextafter", "nexttoward", "fdim",
  "fmax", "fmin", "fma"]

/-- The functions of its mathematics, which have two more forms each. -/
def mathematics : List String := [
  "acos", "asin", "atan", "atan2", "cos", "sin", "tan", "acosh",
  "asinh", "atanh", "cosh", "sinh", "tanh", "exp", "exp2", "expm1",
  "frexp", "ilogb", "ldexp", "log", "log10", "log1p", "log2", "logb",
  "modf", "scalbn", "scalbln", "cbrt", "fabs", "hypot", "pow", "sqrt",
  "erf", "erfc", "lgamma", "tgamma", "ceil", "floor", "nearbyint", "rint",
  "lrint", "llrint", "round", "lround", "llround", "trunc", "fmod", "remainder",
  "remquo", "copysign", "nan", "nextafter", "nexttoward", "fdim", "fmax", "fmin",
  "fma"]

/-- The starts of the names that the headers of C define. -/
def headed : List String := [
  "INT", "UINT", "SEEK_", "L_", "TMP_", "FILE", "FOPEN_", "PTRDIFF_",
  "SIZE_", "WCHAR_", "WINT_", "SIG_", "PRI", "SCN", "EXIT_", "RAND_",
  "MB_"]

/-- The marks of more than one character, the longest first. -/
def marks : List (List Char) :=
  ["<<=", ">>=", "...", "//=", "**=", "&&", "||", "<<", ">>", "<=", ">=", "==", "!=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^=", "->", "++", "--", "//", "**", ":="].map String.toList

/-- How tight each mark holds its two sides in each language, the tightest highest. -/
def levels : List (String × List (String × Nat)) := [
  ("c", [("&&", 2), ("||", 1), ("<<", 8), (">>", 8), ("<=", 7), (">=", 7), ("==", 6), ("!=", 6), ("<", 7), (">", 7), ("|", 3), ("^", 4), ("&", 5), ("+", 9), ("-", 9), ("*", 10), ("%", 10), ("/", 10)]),
  ("python", [("<<", 8), (">>", 8), ("<=", 4), (">=", 4), ("==", 4), ("!=", 4), ("//", 10), ("or", 1), ("and", 2), ("<", 4), (">", 4), ("|", 5), ("^", 6), ("&", 7), ("+", 9), ("-", 9), ("*", 10), ("%", 10), ("/", 10)])]

/-- The texts of each language, by their parts. -/
def texts : List (String × List (String × String)) := [
  ("c", [
    ("block", "0"),
    ("head", "int main(void)"),
    ("show_word", "printf(\"%u\\n\", right);"),
    ("show_signed_word", "printf(\"%d\\n\", right);"),
    ("show_wide", "printf(\"%llu\\n\", right);"),
    ("show_signed_wide", "printf(\"%lld\\n\", right);"),
    ("to_word", "(uint32_t)left"),
    ("to_signed_word", "(int32_t)left"),
    ("to_wide", "(uint64_t)left"),
    ("to_signed_wide", "(int64_t)left")
  ]),
  ("python", [
    ("block", "1"),
    ("head", ""),
    ("show_word", "print(right)"),
    ("show_signed_word", "print(right)"),
    ("show_wide", "print(right)"),
    ("show_signed_wide", "print(right)"),
    ("to_word", "left & 0xffffffff"),
    ("to_signed_word", "ctypes.c_int32(left).value"),
    ("to_wide", "left & 0xffffffffffffffff"),
    ("to_signed_wide", "ctypes.c_int64(left).value"),
    ("stops", "C11 gives some steps no value, and this program stops at each of them.")
  ])]

/-- The loop that runs a chain of calls. -/
def chainText : String := String.join [
  "def chain(call):" ++ "\n",
  "    waiting, answer = [call], None" ++ "\n",
  "    while waiting:" ++ "\n",
  "        try:" ++ "\n",
  "            waiting.append(waiting[-1].send(answer))" ++ "\n",
  "            answer = None" ++ "\n",
  "        except StopIteration as end:" ++ "\n",
  "            waiting.pop()" ++ "\n",
  "            answer = end.value" ++ "\n",
  "    return answer" ++ "\n"]

end LngText
