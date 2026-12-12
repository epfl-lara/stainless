/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "NameClashClasses.h"

/* ----------------------------------- includes ----- */

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>



/* ------------------------------- type aliases ----- */

typedef void* State;


/* -------------------------------------- enums ----- */

typedef enum {
  tag_First,
  tag_Queue_Empty
} enum_Q;

typedef enum {
  tag_Push,
  tag_Stack_Empty
} enum_S;


/* ---------------------- data type definitions ----- */

typedef struct {
  int32_t x;
  int32_t y;
} C_P;

typedef struct {
  C_P value;
  int32_t count;
} Box_C_P;

typedef struct {
  int64_t a;
  int32_t b;
} D_P;

typedef struct {
  D_P value;
  int32_t count;
} Box_D_P;

typedef struct {
  D_P _1;
  C_P _2;
} Tuple_D_P_C_P;

typedef struct {
  C_P _1;
  D_P _2;
} Tuple_C_P_D_P;

typedef struct {
  int32_t top;
} Push;

typedef struct {
  int8_t extra;
} Stack_Empty;

typedef union {
  Push Push_v;
  Stack_Empty Stack_Empty_v;
} union_S;

typedef struct {
  enum_S tag;
  union_S value;
} S;

typedef struct {
  int32_t head;
} First;

typedef struct {
  int8_t extra;
} Queue_Empty;

typedef union {
  First First_v;
  Queue_Empty Queue_Empty_v;
} union_Q;

typedef struct {
  enum_Q tag;
  union_Q value;
} Q;



/* ---------------------- function declarations ----- */

static STAINLESS_FUNC_PURE C_P first_C_P(Box_C_P box);
static STAINLESS_FUNC_PURE D_P first_D_P(Box_D_P box);
static void* newState(void);
static 
void print(int32_t x);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);
static STAINLESS_FUNC_PURE int32_t queueSize(Q q);
static STAINLESS_FUNC_PURE int32_t stackSize(S s);
static STAINLESS_FUNC_PURE Tuple_D_P_C_P swap(Tuple_C_P_D_P pair);


/* ----------------------- function definitions ----- */

static STAINLESS_FUNC_PURE C_P first_C_P(Box_C_P box) {
    return box.value;
}

static STAINLESS_FUNC_PURE D_P first_D_P(Box_D_P box) {
    return box.value;
}

void main(void) {
    State state = newState();
    C_P c = (C_P) { .x = 1, .y = 2 };
    D_P d = (D_P) { .a = 1099511627776LL, .b = 7 };
    Box_C_P boxC = (Box_C_P) { .value = c, .count = 1 };
    Box_D_P boxD = (Box_D_P) { .value = d, .count = 2 };
    Tuple_D_P_C_P swapped = swap((Tuple_C_P_D_P) { ._1 = first_C_P(boxC), ._2 = first_D_P(boxD) });
    println(swapped._2.x);
    println(swapped._2.y);
    int32_t norm_0;
    if (swapped._1.a == 1099511627776LL) {
        norm_0 = 1;
    } else {
        norm_0 = 0;
    }
    int32_t norm_1 = norm_0;
    println(norm_1);
    println(swapped._1.b);
    println(stackSize((S) { .tag = tag_Stack_Empty, .value = (union_S) { .Stack_Empty_v = (Stack_Empty) { .extra = 0 } } }));
    println(stackSize((S) { .tag = tag_Push, .value = (union_S) { .Push_v = (Push) { .top = 4 } } }));
    println(queueSize((Q) { .tag = tag_Queue_Empty, .value = (union_Q) { .Queue_Empty_v = (Queue_Empty) { .extra = 0 } } }));
    println(queueSize((Q) { .tag = tag_First, .value = (union_Q) { .First_v = (First) { .head = 5 } } }));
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

static STAINLESS_FUNC_PURE int32_t queueSize(Q q) {
    if (q.tag == tag_First) {
        return 1;
    } else {
        return 0;
    }
}

static STAINLESS_FUNC_PURE int32_t stackSize(S s) {
    if (s.tag == tag_Stack_Empty) {
        return 0;
    } else {
        return 1;
    }
}

static STAINLESS_FUNC_PURE Tuple_D_P_C_P swap(Tuple_C_P_D_P pair) {
    return (Tuple_D_P_C_P) { ._1 = pair._2, ._2 = pair._1 };
}
