/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "TailRecFieldNamedAsParamSealed.h"

/* ----------------------------------- includes ----- */

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>



/* ------------------------------- type aliases ----- */

typedef void* State;


/* -------------------------------------- enums ----- */

typedef enum {
  tag_Found,
  tag_GaveUp
} enum_Result;


/* ---------------------- data type definitions ----- */

typedef struct {
  int32_t index;
} Found;

typedef struct {
  int32_t index;
  int32_t x;
} GaveUp;

typedef union {
  Found Found_v;
  GaveUp GaveUp_v;
} union_Result;

typedef struct {
  enum_Result tag;
  union_Result value;
} Result;



/* ---------------------- function declarations ----- */

static STAINLESS_FUNC_PURE int32_t code(Result r);
static void* newState(void);
static 
void print(int32_t x);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);
static STAINLESS_FUNC_PURE Result seek(int32_t x, int32_t index, int32_t target);


/* ----------------------- function definitions ----- */

static STAINLESS_FUNC_PURE int32_t code(Result r) {
    if (r.tag == tag_Found) {
        return r.value.Found_v.index;
    } else if ((r.value.GaveUp_v.index <= 100 && 0 <= r.value.GaveUp_v.x) && r.value.GaveUp_v.x <= 100) {
        return (1000 + 100 * r.value.GaveUp_v.x) + r.value.GaveUp_v.index;
    } else {
        return -1;
    }
}

void main(void) {
    State state = newState();
    println(code(seek(0, 0, 7)));
    println(code(seek(0, 0, 50)));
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

static STAINLESS_FUNC_PURE Result seek(int32_t x, int32_t index, int32_t target) {
    int32_t x_0 = x;
    int32_t index_0 = index;
    int32_t target_0 = target;
    while (true) {
        if (index_0 == target_0) {
            return (Result) { .tag = tag_Found, .value = (union_Result) { .Found_v = (Found) { .index = index_0 } } };
        } else if (x_0 >= 10 || index_0 >= 100) {
            return (Result) { .tag = tag_GaveUp, .value = (union_Result) { .GaveUp_v = (GaveUp) { .index = index_0, .x = x_0 } } };
        } else {
            int32_t x_0_0 = x_0 + 1;
            int32_t index_0_0 = index_0 + 1;
            int32_t target_0_0 = target_0;
            x_0 = x_0_0;
            index_0 = index_0_0;
            target_0 = target_0_0;
            continue;
        }
    }
}
