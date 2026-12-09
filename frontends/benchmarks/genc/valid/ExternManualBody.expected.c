/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "ExternManualBody.h"

/* ----------------------------------- includes ----- */

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>







/* ---------------------- function declarations ----- */

static 
int32_t clamp(int32_t x);
static int32_t clampedHalf(int32_t x);
static 
int32_t half(int32_t x);
static 
void print(int32_t x);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);


/* ----------------------- function definitions ----- */


int32_t clamp(int32_t x) {
  return x > 1000 ? 1000 : x;
}


static int32_t clampedHalf(int32_t x) {
    return half(clamp(x));
}


int32_t half(int32_t x) {
  return x / 2;
}


void main(void) {
    println(clampedHalf(42));
    println(clampedHalf(5000));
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
