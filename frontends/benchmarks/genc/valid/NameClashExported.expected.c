/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "NameClashExported.h"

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
  int32_t x;
  int32_t z;
} Helper_Point;



/* ---------------------- function declarations ----- */

static STAINLESS_FUNC_PURE int32_t Helper_half(int32_t x);
static STAINLESS_FUNC_PURE int64_t Helper_half_1(int64_t x);
static STAINLESS_FUNC_PURE int32_t Helper_step(int32_t x);
static STAINLESS_FUNC_PURE int32_t NameClashExported_half(int32_t x);
static STAINLESS_FUNC_PURE int32_t NameClashExported_twice(int32_t x);
static void* newState(void);
static 
void print(int32_t x);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);
static STAINLESS_FUNC_PURE int32_t twice(int32_t x);


/* ----------------------- function definitions ----- */

static STAINLESS_FUNC_PURE int32_t Helper_half(int32_t x) {
    return x / 2;
}

static STAINLESS_FUNC_PURE int64_t Helper_half_1(int64_t x) {
    return x / ((int64_t)2);
}

static STAINLESS_FUNC_PURE int32_t Helper_step(int32_t x) {
    if (0 <= x && x < 1000) {
        return x + 1;
    } else {
        return x;
    }
}

static STAINLESS_FUNC_PURE int32_t NameClashExported_half(int32_t x) {
    return x / 2 + 1;
}

static STAINLESS_FUNC_PURE int32_t NameClashExported_twice(int32_t x) {
    if (0 <= x && x < 1000) {
        return 2 * x + 1;
    } else {
        return x;
    }
}

void main(void) {
    State state = newState();
    Point exported = (Point) { .x = 1, .y = 2 };
    Helper_Point helper = (Helper_Point) { .x = 3, .z = 4 };
    println(exported.x);
    println(helper.x);
    println(helper.z);
    println(step(1));
    println(Helper_step(1));
    println(NameClashExported_twice(4));
    println(twice(4));
    println(NameClashExported_half(8));
    println(Helper_half(8));
    int32_t norm_0;
    if (Helper_half_1(1099511627776LL) == 549755813888LL) {
        norm_0 = 1;
    } else {
        norm_0 = 0;
    }
    int32_t norm_1 = norm_0;
    println(norm_1);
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

STAINLESS_FUNC_PURE int32_t step(int32_t x) {
    if (0 <= x && x < 1000) {
        return x + 2;
    } else {
        return x;
    }
}

static STAINLESS_FUNC_PURE int32_t twice(int32_t x) {
    if (0 <= x && x < 1000) {
        return x + x;
    } else {
        return x;
    }
}
