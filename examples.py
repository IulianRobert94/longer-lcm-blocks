"""Direct checks of three illustrative pairs, independent of the general proof."""

from math import gcd, lcm


def block(n, k):
    return lcm(*range(n + 1, n + k + 1))


def check(k, extra, n, expected):
    m = n + k + 1
    a = block(n, k)
    b = block(m, k + extra)
    assert a > b and a // b == expected and a % b
    for length in range(k, k + extra):
        last = m + length + 1
        assert block(m, length + 1) == (
            block(m, length) * (last // gcd(last, lcm(*range(1, length + 1))))
        )
    print(f"[{n + 1}, {n + k}] vs [{m + 1}, {m + k + extra}], floor of ratio = {a // b}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check(100, 10, 3367, 11846)
    check(720, 25, 33800, 5050942203846)
    check(5000, 68, 371059, 78070437057962626186383820726391246770)
