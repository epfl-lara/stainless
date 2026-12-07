/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "LArrayGenC.h"

/* ----------------------------------- includes ----- */

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>





/* ---------------------- data type definitions ----- */

typedef struct {
  int32_t* data;
  int32_t length;
} array_int32;



/* ---------------------- function declarations ----- */

static STAINLESS_FUNC_PURE int32_t apply_int32(array_int32* thiss, int32_t i);
static STAINLESS_FUNC_PURE int32_t isize_int32(array_int32* thiss);
static 
void print(int32_t x);
static void printLArrays(int32_t n);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);
static void setLast(array_int32* a, int32_t v);
static void update_int32(array_int32* thiss, int32_t i, int32_t v);


/* ----------------------- function definitions ----- */

static STAINLESS_FUNC_PURE int32_t apply_int32(array_int32* thiss, int32_t i) {
    return thiss->data[i];
}

static STAINLESS_FUNC_PURE int32_t isize_int32(array_int32* thiss) {
    return thiss->length;
}

void main(void) {
    printLArrays(5);
}


void print(int32_t x) {
  printf("%"PRIi32, x);
}
     

static void printLArrays(int32_t n) {
    int32_t stainless_length_0 = n;
    int32_t stainless_buffer_0[stainless_length_0 > 0 ? stainless_length_0 : 1];
    int32_t stainless_i_0;
    for (stainless_i_0 = 0; stainless_i_0 < stainless_length_0; ++stainless_i_0) {
        stainless_buffer_0[stainless_i_0] = 7;
    };
    array_int32 norm_0 = (array_int32) { .data = stainless_buffer_0, .length = stainless_length_0 };
    array_int32 norm_1 = norm_0;
    array_int32 res = norm_1;
    array_int32* a = &res;
    println(isize_int32(a));
    println(apply_int32(a, 1));
    update_int32(a, 1, 3);
    println(apply_int32(a, 0));
    println(apply_int32(a, 1));
    setLast(a, 4);
    println(apply_int32(a, 1));
    println(apply_int32(a, n - 1));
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

static void setLast(array_int32* a, int32_t v) {
    update_int32(a, isize_int32(a) - 1, v);
}

static void update_int32(array_int32* thiss, int32_t i, int32_t v) {
    thiss->data[i] = v;
}
