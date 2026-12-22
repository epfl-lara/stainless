/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "ArrayFreshNames.h"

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

static STAINLESS_FUNC_PURE int32_t first(void);
static void* newState(void);
static 
void print(int32_t x);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);
static STAINLESS_FUNC_PURE int32_t size(int32_t stainless_length_0);
static STAINLESS_FUNC_PURE int32_t third(int32_t stainless_i_1, int32_t n);


/* ----------------------- function definitions ----- */

static STAINLESS_FUNC_PURE int32_t first(void) {
    int32_t stainless_buffer_0 = 1;
    int32_t stainless_buffer_1[3] = { 10, 20, 30 };
    array_int32 a = (array_int32) { .data = &stainless_buffer_1, .length = 3 };
    return (*a.data)[0] + stainless_buffer_0;
}

void main(void) {
    State state = newState();
    println(first());
    println(size(5));
    println(third(7, 5));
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

static STAINLESS_FUNC_PURE int32_t size(int32_t stainless_length_0) {
    if (stainless_length_0 >= 3) {
        int32_t stainless_length_1 = stainless_length_0;
        int32_t stainless_buffer_2[stainless_length_1 > 0 ? stainless_length_1 : 1];
        int32_t stainless_i_0;
        for (stainless_i_0 = 0; stainless_i_0 < stainless_length_1; ++stainless_i_0) {
            stainless_buffer_2[stainless_i_0] = 0;
        };
        array_int32 a = (array_int32) { .data = &stainless_buffer_2, .length = stainless_length_1 };
        return a.length;
    } else {
        return 0;
    }
}

static STAINLESS_FUNC_PURE int32_t third(int32_t stainless_i_1, int32_t n) {
    if (n >= 3) {
        int32_t stainless_length_2 = n;
        int32_t stainless_buffer_3[stainless_length_2 > 0 ? stainless_length_2 : 1];
        int32_t stainless_i_2;
        for (stainless_i_2 = 0; stainless_i_2 < stainless_length_2; ++stainless_i_2) {
            stainless_buffer_3[stainless_i_2] = stainless_i_1;
        };
        array_int32 a = (array_int32) { .data = &stainless_buffer_3, .length = stainless_length_2 };
        return (*a.data)[2];
    } else {
        return stainless_i_1;
    }
}
