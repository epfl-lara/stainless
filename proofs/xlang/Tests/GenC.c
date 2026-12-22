/* Compare the compiled GenC operations with observations from Lean.
 * Include the generated source to make its static procedures accessible.
 */
#define main benchmark_main
#include "arrays.c"
#undef main

static int32_t read_value(void) {
  int32_t x;
  assert(scanf("%"SCNd32, &x) == 1);
  return x;
}

int main(void) {
  char name[32];
  unsigned runs = 0;
  while (scanf("%31s", name) == 1) {
    int32_t n = read_value();
    int32_t buffer[1024];
    assert(n >= 0 && n <= 1024);
    for (int32_t i = 0; i < n; ++i) buffer[i] = read_value();
    array_int32 a = { .data = &buffer, .length = n };
    if (!strcmp(name, "insertionSort")) insertionSort(a);
    else if (!strcmp(name, "reverse")) reverse(a);
    else if (!strcmp(name, "binarySearch")) {
      int32_t key = read_value();
      int32_t result = read_value();
      assert(binarySearch(a, key) == result);
    } else if (!strcmp(name, "sum")) {
      int32_t result = read_value();
      assert(sum(a) == result);
    } else assert(0);
    for (int32_t i = 0; i < n; ++i) assert(buffer[i] == read_value());
    ++runs;
  }
  printf("GenC agreed with Lean on %u runs\n", runs);
  return runs == 35 ? 0 : 1;
}
