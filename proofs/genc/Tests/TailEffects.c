#include "TailEffects.h"

int main(void) {
    for (int n = 0; n <= 15; n++) {
        int32_t value = 1;
        array_int32 a = { .data = &value, .length = 1 };
        int32_t expected = value;
        for (int i = n; i > 0; i--) {
            expected = expected * 2 + i;
        }
        update(n, a);
        assert(value == expected);
        for (int i = 2; i <= n; i += 2) {
            expected += i;
        }
        assert(single(n, a) == expected);
        assert(value == expected);
        expected += n * (n + 1) / 2;
        assert(nested(n, a) == expected);
        assert(value == expected);
    }
    return 0;
}
