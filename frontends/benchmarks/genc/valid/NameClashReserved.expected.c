/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "NameClashReserved.h"

/* ----------------------------------- includes ----- */

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>



/* ------------------------------- type aliases ----- */

typedef void* State;



/* ---------------------- data type definitions ----- */

typedef struct {
  int32_t EOF_1;
  int32_t size_t_1;
} NameClashReserved_FILE;



/* ---------------------- function declarations ----- */

static STAINLESS_FUNC_PURE int32_t NameClashReserved_register(int32_t typeof_1, int32_t nullptr_1);
static STAINLESS_FUNC_PURE int32_t NameClashReserved_remove(int32_t x);
static STAINLESS_FUNC_PURE int32_t NameClashReserved_strlen(int32_t NULL_1, int32_t INT_MAX_1);
static void* newState(void);
static 
void print(int32_t x);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);
static STAINLESS_FUNC_PURE int32_t rand(int32_t x);


/* ----------------------- function definitions ----- */

static STAINLESS_FUNC_PURE int32_t NameClashReserved_register(int32_t typeof_1, int32_t nullptr_1) {
    if (typeof_1 < nullptr_1) {
        return nullptr_1;
    } else {
        return typeof_1;
    }
}

static STAINLESS_FUNC_PURE int32_t NameClashReserved_remove(int32_t x) {
    if (0 <= x && x < 1000) {
        return x - 1;
    } else {
        return x;
    }
}

static STAINLESS_FUNC_PURE int32_t NameClashReserved_strlen(int32_t NULL_1, int32_t INT_MAX_1) {
    if (NULL_1 < INT_MAX_1) {
        return NULL_1;
    } else {
        return INT_MAX_1;
    }
}

void main(void) {
    State state = newState();
    NameClashReserved_FILE stdout_1 = (NameClashReserved_FILE) { .EOF_1 = 4, .size_t_1 = 5 };
    int32_t printf_1 = NameClashReserved_remove(3);
    println(printf_1);
    println(NameClashReserved_strlen(7, 9));
    println(NameClashReserved_register(7, 9));
    println(rand(3));
    println(stdout_1.EOF_1);
    println(stdout_1.size_t_1);
}

void* newState(void) {
  return NULL;
}


void print(int32_t x) {
  printf("%"PRIi32, x);
}
     


void print_1(char c) {
  printf("%c", c);
}
      

static void println(int32_t x) {
    print(x);
    println_1();
}

static void println_1(void) {
    print_1('\n');
}

static STAINLESS_FUNC_PURE int32_t rand(int32_t x) {
    if (0 <= x && x < 1000) {
        return x + 3;
    } else {
        return x;
    }
}
