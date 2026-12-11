/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "TailRecFieldNamedAsParamArg.h"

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
  int32_t last;
} Acc_int32;



/* ---------------------- function declarations ----- */

static void* newState(void);
static 
void print(int32_t x);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);
static STAINLESS_FUNC_PURE Acc_int32 sum(int32_t x, Acc_int32 acc);


/* ----------------------- function definitions ----- */

void main(void) {
    State state = newState();
    Acc_int32 acc = sum(0, (Acc_int32) { .x = 0, .last = 0 });
    println(acc.x);
    println(acc.last);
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

static STAINLESS_FUNC_PURE Acc_int32 sum(int32_t x, Acc_int32 acc) {
    int32_t x_0 = x;
    Acc_int32 acc_0 = acc;
    while (true) {
        if (x_0 >= 10) {
            return acc_0;
        } else {
            int32_t x_0_0 = x_0 + 1;
            Acc_int32 acc_0_0 = (Acc_int32) { .x = (acc_0.x + x_0), .last = x_0 };
            x_0 = x_0_0;
            acc_0 = acc_0_0;
            continue;
        }
    }
}
