/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "DatatypeFreshNames.h"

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
  tag_Circle_0,
  tag_Square_0
} enum_Shape_0;


/* ---------------------- data type definitions ----- */

typedef struct {
  int32_t r;
} Circle;

typedef struct {
  int32_t s;
} Square;

typedef union {
  Circle Circle_v;
  Square Square_v;
} union_Shape_0;

typedef struct {
  enum_Shape_0 tag;
  union_Shape_0 value;
} Shape;

typedef struct {
  int32_t x;
  int32_t y;
} Point;

typedef struct {
  int32_t x;
  int32_t y;
} rhs;

typedef struct {
  int32_t (*data)[];
  int32_t length;
} array_int32_0;



/* ---------------------- function declarations ----- */

static STAINLESS_FUNC_PURE int32_t enum_Shape(Shape s);
static STAINLESS_FUNC_PURE bool equals_Point_0(Point lhs, Point rhs_0);
static STAINLESS_FUNC_PURE int32_t equals_Shape(Shape s, Shape t);
static STAINLESS_FUNC_PURE bool equals_Shape_0(Shape lhs, Shape rhs_0);
static STAINLESS_FUNC_PURE bool equals_rhs(rhs lhs, rhs rhs_0);
static void* newState(void);
static 
void print(int32_t x);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);
static STAINLESS_FUNC_PURE int32_t same(int32_t equals_Point, Point p, Point q);
static STAINLESS_FUNC_PURE int32_t sameRhs(rhs a, rhs b);
static STAINLESS_FUNC_PURE int32_t second(void);
static STAINLESS_FUNC_PURE int32_t size(int32_t tag_Circle, Shape s);
static STAINLESS_FUNC_PURE int32_t tag_Square(Shape s);
static STAINLESS_FUNC_PURE int32_t union_Shape(Shape s);


/* ----------------------- function definitions ----- */

static STAINLESS_FUNC_PURE int32_t enum_Shape(Shape s) {
    return tag_Square(s) + 1;
}

static STAINLESS_FUNC_PURE bool equals_Point_0(Point lhs, Point rhs_0) {
    return lhs.x == rhs_0.x && lhs.y == rhs_0.y;
}

static STAINLESS_FUNC_PURE int32_t equals_Shape(Shape s, Shape t) {
    if (equals_Shape_0(s, t)) {
        return 1;
    } else {
        return 0;
    }
}

static STAINLESS_FUNC_PURE bool equals_Shape_0(Shape lhs, Shape rhs_0) {
    return (lhs.tag == tag_Circle_0 && rhs_0.tag == tag_Circle_0) && lhs.value.Circle_v.r == rhs_0.value.Circle_v.r || (lhs.tag == tag_Square_0 && rhs_0.tag == tag_Square_0) && lhs.value.Square_v.s == rhs_0.value.Square_v.s;
}

static STAINLESS_FUNC_PURE bool equals_rhs(rhs lhs, rhs rhs_0) {
    return lhs.x == rhs_0.x && lhs.y == rhs_0.y;
}

void main(void) {
    State state = newState();
    println(size(5, (Shape) { .tag = tag_Circle_0, .value = (union_Shape_0) { .Circle_v = (Circle) { .r = 7 } } }));
    println(size(5, (Shape) { .tag = tag_Square_0, .value = (union_Shape_0) { .Square_v = (Square) { .s = 7 } } }));
    println(tag_Square((Shape) { .tag = tag_Square_0, .value = (union_Shape_0) { .Square_v = (Square) { .s = 7 } } }));
    println(enum_Shape((Shape) { .tag = tag_Circle_0, .value = (union_Shape_0) { .Circle_v = (Circle) { .r = 7 } } }));
    println(union_Shape((Shape) { .tag = tag_Square_0, .value = (union_Shape_0) { .Square_v = (Square) { .s = 7 } } }));
    println(same(5, (Point) { .x = 1, .y = 2 }, (Point) { .x = 1, .y = 2 }));
    println(equals_Shape((Shape) { .tag = tag_Circle_0, .value = (union_Shape_0) { .Circle_v = (Circle) { .r = 7 } } }, (Shape) { .tag = tag_Circle_0, .value = (union_Shape_0) { .Circle_v = (Circle) { .r = 7 } } }));
    println(equals_Shape((Shape) { .tag = tag_Circle_0, .value = (union_Shape_0) { .Circle_v = (Circle) { .r = 7 } } }, (Shape) { .tag = tag_Square_0, .value = (union_Shape_0) { .Square_v = (Square) { .s = 7 } } }));
    println(sameRhs((rhs) { .x = 1, .y = 2 }, (rhs) { .x = 1, .y = 2 }));
    println(second());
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

static STAINLESS_FUNC_PURE int32_t same(int32_t equals_Point, Point p, Point q) {
    if (equals_Point_0(p, q)) {
        return equals_Point;
    } else {
        return 0;
    }
}

static STAINLESS_FUNC_PURE int32_t sameRhs(rhs a, rhs b) {
    if (equals_rhs(a, b)) {
        return 1;
    } else {
        return 0;
    }
}

static STAINLESS_FUNC_PURE int32_t second(void) {
    int32_t array_int32 = 1;
    int32_t stainless_buffer_0[3] = { 10, 20, 30 };
    array_int32_0 a = (array_int32_0) { .data = &stainless_buffer_0, .length = 3 };
    return (*a.data)[array_int32];
}

static STAINLESS_FUNC_PURE int32_t size(int32_t tag_Circle, Shape s) {
    if (s.tag == tag_Circle_0) {
        return s.value.Circle_v.r;
    } else {
        return tag_Circle;
    }
}

static STAINLESS_FUNC_PURE int32_t tag_Square(Shape s) {
    if (s.tag == tag_Circle_0) {
        return 0;
    } else {
        return 1;
    }
}

static STAINLESS_FUNC_PURE int32_t union_Shape(Shape s) {
    return enum_Shape(s) + 1;
}
