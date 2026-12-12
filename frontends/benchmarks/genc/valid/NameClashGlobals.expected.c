/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "NameClashGlobals.h"

/* ----------------------------------- includes ----- */

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>



/* ------------------------------- type aliases ----- */

typedef void* State;





/* ---------------------- function declarations ----- */

static STAINLESS_FUNC_PURE int32_t Rect_area(int32_t w);
static STAINLESS_FUNC_PURE int32_t Square_area(int32_t s);
static STAINLESS_FUNC_PURE int32_t down(int32_t n);
static STAINLESS_FUNC_PURE int32_t down_move(int32_t* n, int32_t i);
static STAINLESS_FUNC_PURE int32_t helper(int32_t* n, int32_t* r, int32_t i);
static void miss(int32_t n);
static void* newState(void);
static 
void print(int32_t x);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);
static STAINLESS_FUNC_PURE int32_t run(int32_t n);
static STAINLESS_FUNC_PURE int32_t up(int32_t n);
static STAINLESS_FUNC_PURE int32_t up_move(int32_t* n, int32_t i);


/* --------------------------- global variables ----- */

static const int32_t A_limit = 10;
static const int32_t B_limit = 20;
int32_t Hits_count = 0;
int32_t Misses_count = 0;


/* ----------------------- function definitions ----- */

static STAINLESS_FUNC_PURE int32_t Rect_area(int32_t w) {
    return w;
}

static STAINLESS_FUNC_PURE int32_t Square_area(int32_t s) {
    return s;
}

static STAINLESS_FUNC_PURE int32_t down(int32_t n) {
    return down_move(&n, 1);
}

static STAINLESS_FUNC_PURE int32_t down_move(int32_t* n, int32_t i) {
    return (*n) - i;
}

static STAINLESS_FUNC_PURE int32_t helper(int32_t* n, int32_t* r, int32_t i) {
    return i + (*r);
}

void main(void) {
    State state = newState();
    int32_t limit = A_limit + B_limit;
    println(limit);
    int32_t area = Rect_area(2) + Square_area(3);
    println(area);
    Hits_count = 1;
    miss(2);
    println(Hits_count);
    println(Misses_count);
    println(run(1));
    println(up(5));
    println(down(5));
}

static void miss(int32_t n) {
    int32_t count = n + 1;
    Misses_count = Misses_count + count;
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

static STAINLESS_FUNC_PURE int32_t run(int32_t n) {
    int32_t helper_1 = n + 1;
    int32_t r = helper_1 + helper_1;
    return helper(&n, &r, 3);
}

static STAINLESS_FUNC_PURE int32_t up(int32_t n) {
    return up_move(&n, 1);
}

static STAINLESS_FUNC_PURE int32_t up_move(int32_t* n, int32_t i) {
    return i + (*n);
}
