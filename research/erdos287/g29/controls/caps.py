"""Find certified caps for the four near-equal G24 primes by Euclidean remainders."""

import math, sys
from functools import lru_cache

sys.set_int_max_str_digits(100000)
d = 1 + 2675 * 2**17000 * math.lcm(*range(1, 321))
p = (6170 * d + 1) // 6171
r = (10621 * d - 1) // 10620
s = (11186 * r + 1) // 11187
assert (
    6171 * p == 6170 * d + 1
    and 10620 * r + 1 == 10621 * d
    and 11187 * s == 11186 * r + 1
)


@lru_cache(None)
def data(K):
    D = math.lcm(*range(1, K + 1))
    E = math.lcm(*range(1, K // 2 + 1))
    P = D // E
    C = sum(D // j for j in range(1, K + 1))
    assert P * E == D
    return D, E, P, C


def cert(q, K):
    D, E, P, C = data(K)
    H = C // q
    A, B, u, v = P, C * pow(q, -1, P) % P, 0, 1
    while B:
        if v < 0 and H * (B - v * H) < P:
            assert ((-v) * C + B * q) % P == 0 and 0 < P < q
            return -v, B
        A, B, u, v = B, A % B, v, u - v * (A // B)


if __name__ == "__main__":
    for K in [
        14200,
        14300,
        14400,
        14450,
        14500,
        14520,
        14540,
        14560,
        14580,
        14600,
        14650,
        14700,
    ]:
        D, E, P, C = data(K)
        print(
            K,
            ((C // d) ** 3).bit_length() - P.bit_length(),
            [bool(cert(q, K)) for q in [p, d, r, s]],
        )
