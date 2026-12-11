/* --------------------------- GenC requirements ----- */

#include <limits.h>
#if (__STDC_VERSION__ < 199901L) || (CHAR_BIT != 8)
#error "Your compiler does not meet the minimum requirements of GenC. Please see"
#error "https://epfl-lara.github.io/stainless/genc.html#requirements for more details."
#endif

/* ---------------------------- include header ------- */

#include "TailRecFreshNames.h"

/* ----------------------------------- includes ----- */

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>



/* ------------------------------- type aliases ----- */

typedef void* State;





/* ---------------------- function declarations ----- */

static STAINLESS_FUNC_PURE int32_t countWithFunction(int32_t m);
static STAINLESS_FUNC_PURE int32_t countWithParameter(int32_t k, int32_t k_0);
static STAINLESS_FUNC_PURE int32_t m_0(int32_t v);
static void* newState(void);
static 
void print(int32_t x);
static 
void print_1(char c);
static void println(int32_t x);
static void println_1(void);
static STAINLESS_FUNC_PURE int32_t sumWithLocal(int32_t i, int32_t acc);
static STAINLESS_FUNC_PURE int32_t sumWithTemporary(int32_t j, int32_t acc);


/* ----------------------- function definitions ----- */

static STAINLESS_FUNC_PURE int32_t countWithFunction(int32_t m) {
    int32_t m_1 = m;
    while (true) {
        if (m_1 >= 10) {
            return m_1;
        } else {
            int32_t m_1_0 = m_0(m_1);
            m_1 = m_1_0;
            continue;
        }
    }
}

static STAINLESS_FUNC_PURE int32_t countWithParameter(int32_t k, int32_t k_0) {
    int32_t k_1 = k;
    int32_t k_0_0 = k_0;
    while (true) {
        if (k_1 >= 10) {
            return k_0_0;
        } else {
            int32_t k_1_0 = k_1 + 1;
            int32_t k_0_0_0 = k_0_0 + 2;
            k_1 = k_1_0;
            k_0_0 = k_0_0_0;
            continue;
        }
    }
}

static STAINLESS_FUNC_PURE int32_t m_0(int32_t v) {
    return v + 1;
}

void main(void) {
    State state = newState();
    println(sumWithLocal(0, 0));
    println(sumWithTemporary(0, 0));
    println(countWithParameter(0, 0));
    println(countWithFunction(0));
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

static STAINLESS_FUNC_PURE int32_t sumWithLocal(int32_t i, int32_t acc) {
    int32_t i_1 = i;
    int32_t acc_0 = acc;
    while (true) {
        if (i_1 >= 10) {
            return acc_0;
        } else {
            int32_t i_0 = acc_0 + i_1;
            int32_t i_1_0 = i_1 + 1;
            int32_t acc_0_0 = i_0;
            i_1 = i_1_0;
            acc_0 = acc_0_0;
            continue;
        }
    }
}

static STAINLESS_FUNC_PURE int32_t sumWithTemporary(int32_t j, int32_t acc) {
    int32_t j_0 = j;
    int32_t acc_1 = acc;
    while (true) {
        if (j_0 >= 10) {
            return acc_1;
        } else {
            int32_t j_0_0 = acc_1 + j_0;
            int32_t j_0_1 = j_0 + 1;
            int32_t acc_1_0 = j_0_0;
            j_0 = j_0_1;
            acc_1 = acc_1_0;
            continue;
        }
    }
}
