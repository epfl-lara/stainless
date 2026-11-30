/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "RequireWitness.h"

/* ----------------------------------- includes ----- */

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>





/* ---------------------- data type definitions ----- */

typedef struct {
  int32_t data[4];
} Buffer;



/* ---------------------- function declarations ----- */

static STAINLESS_FUNC_PURE int32_t first(Buffer* b);
static STAINLESS_FUNC_PURE int32_t next(int32_t x);
static 
void print(int32_t x);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);


/* ----------------------- function definitions ----- */

static STAINLESS_FUNC_PURE int32_t first(Buffer* b) {
    return b->data[0];
}

STAINLESS_FUNC_PURE int32_t identity(int32_t x) {
    assert((x >= 0));
    return x;
}

void main(void) {
    Buffer b = (Buffer) { .data = { 3, 0, 0, 0 } };
    println(identity(1));
    println(first(&b));
    println(next(4));
}

static STAINLESS_FUNC_PURE int32_t next(int32_t x) {
    return x + 1;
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
