/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "SwapFreshNames.h"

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

static int32_t countSwaps(array_int32 a);
static void* newState(void);
static 
void print(int32_t x);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);
static int32_t swapCells(int32_t* c1, int32_t* c2, int32_t* c3);
static int32_t swapEnds(array_int32 a);


/* ----------------------- function definitions ----- */

static int32_t countSwaps(array_int32 a) {
    int32_t tmp = 0;
    int32_t i = 0;
    int32_t j = a.length - 1;
    while (i < j) {
        int32_t tmp_1 = (*a.data)[i];
        (*a.data)[i] = (*a.data)[j];
        (*a.data)[j] = tmp_1;
        tmp = tmp + 1;
        i = i + 1;
        j = j - 1;
    }
    return tmp;
}

void main(void) {
    State state = newState();
    int32_t stainless_buffer_0[4] = { 1, 2, 3, 4 };
    array_int32 a = (array_int32) { .data = &stainless_buffer_0, .length = 4 };
    println(countSwaps(a));
    println((*a.data)[0]);
    println(swapEnds(a));
    println((*a.data)[0]);
    int32_t c1 = 5;
    int32_t c2 = 6;
    int32_t c3 = 7;
    println(swapCells(&c1, &c2, &c3));
    println(c1);
    println(c2);
    println(c3);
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

static int32_t swapCells(int32_t* c1, int32_t* c2, int32_t* c3) {
    int32_t tmp = *c1;
    int32_t tmp_1 = *c2;
    *c2 = *c1;
    *c1 = tmp_1;
    int32_t tmp_2 = *c3;
    *c3 = *c2;
    *c2 = tmp_2;
    return tmp;
}

static int32_t swapEnds(array_int32 a) {
    int32_t tmp = (*a.data)[0];
    int32_t tmp_1 = (*a.data)[0];
    (*a.data)[0] = (*a.data)[a.length - 1];
    (*a.data)[a.length - 1] = tmp_1;
    return tmp;
}
