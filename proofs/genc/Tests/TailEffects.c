#include "TailEffects.h"

int main(void) {
    for (int n = 0; n <= 15; n++) {
        int32_t buffer[1] = { 1 };
        array_int32 a = { .data = &buffer, .length = 1 };
        int32_t expected = buffer[0];
        for (int i = n; i > 0; i--) {
            expected = expected * 2 + i;
        }
        update(n, a);
        assert(buffer[0] == expected);
        for (int i = 2; i <= n; i += 2) {
            expected += i;
        }
        assert(single(n, a) == expected);
        assert(buffer[0] == expected);
        expected += n * (n + 1) / 2;
        assert(nested(n, a) == expected);
        assert(buffer[0] == expected);
    }
    return 0;
}
