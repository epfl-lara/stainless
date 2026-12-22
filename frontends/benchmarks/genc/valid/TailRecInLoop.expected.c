/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "TailRecInLoop.h"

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
  int32_t (*data)[];
  int32_t length;
} array_int32;



/* ---------------------- function declarations ----- */

static STAINLESS_FUNC_PURE int32_t countZeros(array_int32 a, int32_t from, int32_t acc);
static void* newState(void);
static 
void print(int32_t x);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);


/* ----------------------- function definitions ----- */

static STAINLESS_FUNC_PURE int32_t countZeros(array_int32 a, int32_t from, int32_t acc) {
    array_int32 a_0 = a;
    int32_t from_0 = from;
    int32_t acc_0 = acc;
    while (true) {
        int32_t i = from_0;
        bool restart_0 = false;
        while (i < a_0.length) {
            if ((*a_0.data)[i] == 0) {
                array_int32 a_0_0 = a_0;
                int32_t from_0_0 = i + 1;
                int32_t acc_0_0 = acc_0 + 1;
                a_0 = a_0_0;
                from_0 = from_0_0;
                acc_0 = acc_0_0;
                restart_0 = true;
                break;
            }
            i = i + 1;
        }
        if (restart_0) {
            continue;
        }
        return acc_0;
    }
}

void main(void) {
    State state = newState();
    int32_t stainless_buffer_0[6] = { 1, 0, 0, 2, 0, 3 };
    array_int32 a = (array_int32) { .data = &stainless_buffer_0, .length = 6 };
    println(countZeros(a, 0, 0));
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
