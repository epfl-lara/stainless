/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package genc

import inox.collections.{toOrderedSet, OrderedMap, OrderedSet}

/** The names that the standard headers of C99 declare at file scope: their
 *  macros, functions, types and objects.
 *
 *  A program that includes a header cannot give another meaning to one of its
 *  names (C99 §7.1.3), so the generated code avoids the names of the headers
 *  that it includes (see `Scala2IR`).
 *
 *  The names that start with an underscore are left out: C reserves them all,
 *  whatever the headers. So are the names that a header may add to those of the
 *  standard, such as the error numbers of `errno.h` other than the three below.
 */
private[genc] object CLibrary:

  /** The names of the header `header`: none if it is not a standard header. */
  def names(header: String): Set[String] = headers.getOrElse(header, OrderedSet.empty)

  /** The names of `names`, separated by spaces. */
  private def words(names: String*): Set[String] = names.flatMap(_.split("\\s+")).filter(_.nonEmpty).toOrderedSet

  /** The functions of `names` for `double`, `float` and `long double`. */
  private def floating(names: String): Set[String] =
    for
      name <- words(names)
      suffix <- Seq("", "f", "l")
    yield name + suffix

  private val widths: Seq[String] = Seq("8", "16", "32", "64")

  private val assert: Set[String] = words("assert")

  private val complex: Set[String] = words("complex imaginary I") ++ floating(
    """cacos casin catan ccos csin ctan cacosh casinh catanh ccosh csinh ctanh cexp clog cabs cpow csqrt carg cimag
       conj cproj creal"""
  )

  private val ctype: Set[String] = words(
    "isalnum isalpha isblank iscntrl isdigit isgraph islower isprint ispunct isspace isupper isxdigit tolower toupper"
  )

  private val errno: Set[String] = words("errno EDOM EILSEQ ERANGE")

  private val fenv: Set[String] = words(
    """fenv_t fexcept_t FE_DIVBYZERO FE_INEXACT FE_INVALID FE_OVERFLOW FE_UNDERFLOW FE_ALL_EXCEPT FE_DOWNWARD
       FE_TONEAREST FE_TOWARDZERO FE_UPWARD FE_DFL_ENV feclearexcept fegetexceptflag feraiseexcept fesetexceptflag
       fetestexcept fegetround fesetround fegetenv feholdexcept fesetenv feupdateenv"""
  )

  private val float: Set[String] = words("FLT_ROUNDS FLT_EVAL_METHOD FLT_RADIX DECIMAL_DIG") ++ (
    for
      kind <- Seq("FLT", "DBL", "LDBL")
      name <- words("MANT_DIG DIG MIN_EXP MIN_10_EXP MAX_EXP MAX_10_EXP MAX EPSILON MIN")
    yield s"${kind}_$name"
  )

  private val stdint: Set[String] =
    val sized: Seq[String] =
      for
        width <- widths
        name <- words(
          s"""int${width}_t uint${width}_t INT${width}_MIN INT${width}_MAX UINT${width}_MAX INT${width}_C UINT${width}_C
              int_least${width}_t uint_least${width}_t INT_LEAST${width}_MIN INT_LEAST${width}_MAX
              UINT_LEAST${width}_MAX int_fast${width}_t uint_fast${width}_t INT_FAST${width}_MIN INT_FAST${width}_MAX
              UINT_FAST${width}_MAX"""
        )
      yield name
    sized.toOrderedSet ++ words(
      """intptr_t uintptr_t INTPTR_MIN INTPTR_MAX UINTPTR_MAX intmax_t uintmax_t INTMAX_MIN INTMAX_MAX UINTMAX_MAX
         INTMAX_C UINTMAX_C PTRDIFF_MIN PTRDIFF_MAX SIG_ATOMIC_MIN SIG_ATOMIC_MAX SIZE_MAX WCHAR_MIN WCHAR_MAX
         WINT_MIN WINT_MAX"""
    )

  /** The names of `inttypes.h`, which includes `stdint.h`. */
  private val inttypes: Set[String] =
    val sizes: Seq[String] = widths ++ widths.map("LEAST" + _) ++ widths.map("FAST" + _) ++ Seq("MAX", "PTR")
    val formats: Seq[String] =
      for
        (macroName, conversions) <- Seq("PRI" -> "diouxX", "SCN" -> "dioux")
        conversion <- conversions
        size <- sizes
      yield s"$macroName$conversion$size"
    stdint ++ formats ++ words("imaxdiv_t imaxabs imaxdiv strtoimax strtoumax wcstoimax wcstoumax")

  private val iso646: Set[String] = words("and and_eq bitand bitor compl not not_eq or or_eq xor xor_eq")

  private val limits: Set[String] = words(
    """CHAR_BIT SCHAR_MIN SCHAR_MAX UCHAR_MAX CHAR_MIN CHAR_MAX MB_LEN_MAX SHRT_MIN SHRT_MAX USHRT_MAX INT_MIN
       INT_MAX UINT_MAX LONG_MIN LONG_MAX ULONG_MAX LLONG_MIN LLONG_MAX ULLONG_MAX"""
  )

  private val locale: Set[String] = words(
    "NULL LC_ALL LC_COLLATE LC_CTYPE LC_MONETARY LC_NUMERIC LC_TIME setlocale localeconv"
  )

  private val math: Set[String] = words(
    """float_t double_t HUGE_VAL HUGE_VALF HUGE_VALL INFINITY NAN FP_INFINITE FP_NAN FP_NORMAL FP_SUBNORMAL FP_ZERO
       FP_FAST_FMA FP_FAST_FMAF FP_FAST_FMAL FP_ILOGB0 FP_ILOGBNAN MATH_ERRNO MATH_ERREXCEPT math_errhandling
       fpclassify isfinite isinf isnan isnormal signbit isgreater isgreaterequal isless islessequal islessgreater
       isunordered"""
  ) ++ floating(
    """acos asin atan atan2 cos sin tan acosh asinh atanh cosh sinh tanh exp exp2 expm1 frexp ilogb ldexp log log10
       log1p log2 logb modf scalbn scalbln cbrt fabs hypot pow sqrt erf erfc lgamma tgamma ceil floor nearbyint rint
       lrint llrint round lround llround trunc fmod remainder remquo copysign nan nextafter nexttoward fdim fmax fmin
       fma"""
  )

  private val setjmp: Set[String] = words("jmp_buf setjmp longjmp")

  private val signal: Set[String] = words(
    "sig_atomic_t SIG_DFL SIG_ERR SIG_IGN SIGABRT SIGFPE SIGILL SIGINT SIGSEGV SIGTERM signal raise"
  )

  private val stdarg: Set[String] = words("va_list va_arg va_copy va_end va_start")

  private val stdbool: Set[String] = words("bool true false")

  private val stddef: Set[String] = words("ptrdiff_t size_t wchar_t NULL offsetof")

  private val stdio: Set[String] = words(
    """size_t FILE fpos_t NULL BUFSIZ EOF FOPEN_MAX FILENAME_MAX L_tmpnam SEEK_CUR SEEK_END SEEK_SET TMP_MAX stderr
       stdin stdout remove rename tmpfile tmpnam fclose fflush fopen freopen setbuf setvbuf fprintf fscanf printf
       scanf snprintf sprintf sscanf vfprintf vfscanf vprintf vscanf vsnprintf vsprintf vsscanf fgetc fgets fputc
       fputs getc getchar gets putc putchar puts ungetc fread fwrite fgetpos fseek fsetpos ftell rewind clearerr
       feof ferror perror"""
  )

  private val stdlib: Set[String] = words(
    """size_t wchar_t div_t ldiv_t lldiv_t NULL EXIT_FAILURE EXIT_SUCCESS RAND_MAX MB_CUR_MAX atof atoi atol atoll
       strtod strtof strtold strtol strtoll strtoul strtoull rand srand calloc free malloc realloc abort atexit exit
       getenv system bsearch qsort abs labs llabs div ldiv lldiv mblen mbtowc wctomb mbstowcs wcstombs"""
  )

  private val string: Set[String] = words(
    """size_t NULL memcpy memmove strcpy strncpy strcat strncat memcmp strcmp strcoll strncmp strxfrm memchr strchr
       strcspn strpbrk strrchr strspn strstr strtok memset strerror strlen"""
  )

  private val time: Set[String] = words(
    """NULL CLOCKS_PER_SEC size_t clock_t time_t clock difftime mktime time asctime ctime gmtime localtime
       strftime"""
  )

  private val wchar: Set[String] = words(
    """wchar_t size_t mbstate_t wint_t NULL WCHAR_MAX WCHAR_MIN WEOF fwprintf fwscanf swprintf swscanf vfwprintf
       vfwscanf vswprintf vswscanf vwprintf vwscanf wprintf wscanf fgetwc fgetws fputwc fputws fwide getwc getwchar
       putwc putwchar ungetwc wcstod wcstof wcstold wcstol wcstoll wcstoul wcstoull wcscpy wcsncpy wmemcpy wmemmove
       wcscat wcsncat wcscmp wcscoll wcsncmp wcsxfrm wmemcmp wcschr wcscspn wcspbrk wcsrchr wcsspn wcsstr wcstok
       wmemchr wcslen wmemset wcsftime btowc wctob mbsinit mbrlen mbrtowc wcrtomb mbsrtowcs wcsrtombs"""
  )

  private val wctype: Set[String] = words(
    """wint_t wctrans_t wctype_t WEOF iswalnum iswalpha iswblank iswcntrl iswdigit iswgraph iswlower iswprint
       iswpunct iswspace iswupper iswxdigit iswctype wctype towlower towupper towctrans wctrans"""
  )

  private val headers: Map[String, Set[String]] = OrderedMap(
    "assert.h" -> assert,
    "complex.h" -> complex,
    "ctype.h" -> ctype,
    "errno.h" -> errno,
    "fenv.h" -> fenv,
    "float.h" -> float,
    "inttypes.h" -> inttypes,
    "iso646.h" -> iso646,
    "limits.h" -> limits,
    "locale.h" -> locale,
    "math.h" -> math,
    "setjmp.h" -> setjmp,
    "signal.h" -> signal,
    "stdarg.h" -> stdarg,
    "stdbool.h" -> stdbool,
    "stddef.h" -> stddef,
    "stdint.h" -> stdint,
    "stdio.h" -> stdio,
    "stdlib.h" -> stdlib,
    "string.h" -> string,
    // `tgmath.h` includes `math.h` and `complex.h`, and its macros have the names of their functions
    "tgmath.h" -> (math ++ complex),
    "time.h" -> time,
    "wchar.h" -> wchar,
    "wctype.h" -> wctype
  )
