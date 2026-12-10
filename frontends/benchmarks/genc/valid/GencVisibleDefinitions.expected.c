/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "GencVisibleDefinitions.h"

/* ----------------------------------- includes ----- */

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>







/* ---------------------- function declarations ----- */

static STAINLESS_FUNC_PURE int32_t increment(int32_t x);
static STAINLESS_FUNC_PURE int32_t limit(int32_t* thiss);
static 
void print(int32_t x);
static void printCounter(void);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);
static STAINLESS_FUNC_PURE int32_t read(int32_t* thiss);
static void tick(int32_t* thiss);
static void tickTwice(int32_t* c);


/* ----------------------- function definitions ----- */

static STAINLESS_FUNC_PURE int32_t increment(int32_t x) {
    return x + 1;
}

static STAINLESS_FUNC_PURE int32_t limit(int32_t* thiss) {
    return 1000;
}

void main(void) {
    printCounter();
}


void print(int32_t x) {
  printf("%"PRIi32, x);
}
     

static void printCounter(void) {
    int32_t c = 0;
    tickTwice(&c);
    println(read(&c));
    tick(&c);
    println(read(&c));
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

static STAINLESS_FUNC_PURE int32_t read(int32_t* thiss) {
    return *thiss;
}

static void tick(int32_t* thiss) {
    int32_t norm_0;
    if ((*thiss) < limit(thiss)) {
        norm_0 = increment(*thiss);
    } else {
        norm_0 = *thiss;
    }
    *thiss = norm_0;
}

static void tickTwice(int32_t* c) {
    tick(c);
    tick(c);
}
