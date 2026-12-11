/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "TailRecFieldNamedAsParam.h"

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
  int32_t y;
} Pair;



/* ---------------------- function declarations ----- */

static STAINLESS_FUNC_PURE Pair count(int32_t x);
static void* newState(void);
static 
void print(int32_t x);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);


/* ----------------------- function definitions ----- */

static STAINLESS_FUNC_PURE Pair count(int32_t x) {
    int32_t x_0 = x;
    while (true) {
        if (x_0 >= 10) {
            return (Pair) { .x = x_0, .y = 0 };
        } else {
            int32_t x_0_0 = x_0 + 1;
            x_0 = x_0_0;
            continue;
        }
    }
}

void main(void) {
    State state = newState();
    Pair p = count(0);
    println(p.x + p.y);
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
