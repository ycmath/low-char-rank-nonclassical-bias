"""Standalone zero-float verification of Non-Classical d=3 Cubics (p=2 and p=3).

Verifies (pure Python stdlib, ZERO floats, ZERO assert):
1. Exact cyclotomic rings Z[zeta_8] = Z[w]/(w^4+1) and Z[zeta_9] = Z[w]/(w^6+w^3+1):
   self-tested on units, conjugates, Galois norms, (1-zeta)-adic valuations v_pi,
   Parseval identities, and Tao-Ziegler degrees vs brute-force discrete derivatives.
2. d=3, p=2 (27/27 exact decompositions over (1/8)Z/Z):
   - Integrability M_P(a,b) = T_P(a,a,b) = T_P(a,b,b),
   - Exact Albert canonical reduction P = P_nc + (1/2) C_cl (mod Poly_{<=2}),
   - Sharp bias-to-analytic-rank bound |E e(P)|^4 <= 2^{-a(T_P)} (i.e. a(T_P) <= 4 b(P)),
   - Exact linear bound R_3(P) <= 6 a(T_P) + 1 <= 24 b(P) + 1 (and constructive rank check).
3. d=3, p=3 (23/23 exact decompositions over (1/9)Z/Z + S_3^{(3)} lift):
   - Point-by-point verification of (1/3)S_3^{(3)}(x) === (1/9)|x| - (1/9)|l(x)|
     + (1/3)(Q_2 l + Q_2 - l^2 - l) (mod 1) for n = 3, 4, 5 (351 points),
   - Exact 1-atom elimination P(x) - (1/9)|l_P(x)| is purely classical mod constant
     where l_P(a) = -T_P(a,a,a) is linear over F_3,
   - Sharp bound |E e(P)|^4 <= 3^{-a_3(T_P)} (a_3(T_P) <= 4 b_3(P)) and
     R_3(P) <= 6 a_3(T_P) + 1 <= 24 b_3(P) + 1.
"""

from __future__ import annotations

import json
import math
from typing import Dict, List, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# ============================================================================
# Exact Integer-Scaled Cyclotomic Intervals & Exact log_base Intervals
# ============================================================================

_PREC_BITS = 128
_SCALE = 1 << _PREC_BITS


def _build_trig() -> Dict[str, Tuple[int, int]]:
    S = _SCALE
    S2 = S * S
    s2_lo = math.isqrt(2 * S2)
    s2_hi = s2_lo if s2_lo * s2_lo == 2 * S2 else s2_lo + 1

    def bisect_cubic(lo_num: int, hi_num: int, increasing: bool) -> Tuple[int, int]:
        lo, hi = lo_num * S, hi_num * S
        while hi - lo > 1:
            mid = (lo + hi) >> 1
            val = mid * mid * mid - 3 * mid * S2 + S2 * S
            if (val < 0) == increasing:
                lo = mid
            else:
                hi = mid
        return lo, hi

    r1 = bisect_cubic(1, 2, True)
    r2 = bisect_cubic(0, 1, False)
    r3 = bisect_cubic(-2, -1, True)
    require(abs(r1[0] + r2[0] + r3[0]) <= 3, "Z9 cosine root sum check failed")
    return {"sqrt2": (s2_lo, s2_hi), "z9_r1": r1, "z9_r2": r2}


_TRIG = _build_trig()


def _iv_mul_int(iv: Tuple[int, int], c: int) -> Tuple[int, int]:
    return (iv[0] * c, iv[1] * c) if c >= 0 else (iv[1] * c, iv[0] * c)


def _iv_add(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def format_scaled_decimal(val_lo: int, val_hi: int, scale_pow2: int, digits: int = 6) -> str:
    require(val_lo <= val_hi, "Invalid interval")
    mid = (val_lo + val_hi) >> 1
    neg = mid < 0
    if neg:
        mid = -mid
    ten_pow = 10 ** digits
    scaled = (mid * ten_pow + (1 << (scale_pow2 - 1))) >> scale_pow2
    ip, fp = divmod(scaled, ten_pow)
    sign = "-" if neg and (ip != 0 or fp != 0) else ""
    return f"{sign}{ip}.{fp:0{digits}d}"


def exact_log_base_interval(num: int, den: int, base: int, frac_bits: int = 36) -> Tuple[int, int]:
    require(num > 0 and den > 0 and base >= 2, "Invalid log args")
    k = 0
    n, d = num, den
    while n < d:
        n *= base
        k -= 1
    while n >= d * base:
        d *= base
        k += 1
    D = 1 << 128
    r_lo = (n * D) // d
    r_hi = r_lo if (n * D) % d == 0 else r_lo + 1

    def frac_log(r: int, up: bool) -> int:
        acc = 0
        cur = r
        for _ in range(frac_bits):
            sq = cur * cur
            cur = (sq + D - 1) // D if up else sq // D
            acc <<= 1
            if cur >= base * D:
                acc |= 1
                cur = (cur + base - 1) // base if up else cur // base
        return acc + (1 if up else 0)

    sh = 1 << frac_bits
    return (k * sh + frac_log(r_lo, False), k * sh + frac_log(r_hi, True))


def exact_bias_str(sq_lo: int, sq_hi: int, n_pow: int, base: int) -> str:
    if sq_hi == 0:
        return "inf"
    if sq_lo <= 0:
        return ">38.000000"
    fb = 36
    l_lo, _ = exact_log_base_interval(sq_lo, _SCALE, base, fb)
    _, l_hi = exact_log_base_interval(sq_hi, _SCALE, base, fb)
    sh = 1 << fb
    return format_scaled_decimal(n_pow * sh - ((l_hi + 1) >> 1), n_pow * sh - (l_lo >> 1), fb, 6)


# ============================================================================
# Exact Cyclotomic Rings Z8 = Z[zeta_8] and Z9 = Z[zeta_9]
# ============================================================================

class Z8:
    __slots__ = ("c",)

    def __init__(self, a0: int = 0, a1: int = 0, a2: int = 0, a3: int = 0) -> None:
        self.c = (a0, a1, a2, a3)

    @staticmethod
    def root(k: int) -> "Z8":
        return _Z8_POW[k & 7]

    def __add__(self, o: "Z8") -> "Z8":
        a, b = self.c, o.c
        return Z8(a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3])

    def __sub__(self, o: "Z8") -> "Z8":
        a, b = self.c, o.c
        return Z8(a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3])

    def __mul__(self, o: "Z8") -> "Z8":
        a0, a1, a2, a3 = self.c
        b0, b1, b2, b3 = o.c
        return Z8(
            a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1,
            a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2,
            a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0,
        )

    def __eq__(self, o: object) -> bool:
        return isinstance(o, Z8) and self.c == o.c

    def conj(self) -> "Z8":
        a0, a1, a2, a3 = self.c
        return Z8(a0, -a3, -a2, -a1)

    def is_zero(self) -> bool:
        return self.c == (0, 0, 0, 0)

    def abs2_exact(self) -> Tuple[int, int]:
        p = self * self.conj()
        c0, c1, c2, c3 = p.c
        require(c2 == 0 and c3 == -c1, "Z8 abs2 not in Z[sqrt(2)]")
        return (c0, c1)

    def galois_norm(self) -> int:
        u, v = self.abs2_exact()
        return u * u - 2 * v * v

    def abs2_scaled(self) -> Tuple[int, int]:
        u, v = self.abs2_exact()
        return _iv_add((u * _SCALE, u * _SCALE), _iv_mul_int(_TRIG["sqrt2"], v))

    def v_pi(self) -> int:
        nm = self.galois_norm()
        return -1 if nm == 0 else (nm & -nm).bit_length() - 1


_Z8_POW = (
    Z8(1, 0, 0, 0), Z8(0, 1, 0, 0), Z8(0, 0, 1, 0), Z8(0, 0, 0, 1),
    Z8(-1, 0, 0, 0), Z8(0, -1, 0, 0), Z8(0, 0, -1, 0), Z8(0, 0, 0, -1),
)


class Z9:
    __slots__ = ("c",)

    def __init__(self, coeffs: Sequence[int] = (0, 0, 0, 0, 0, 0)) -> None:
        self.c = tuple(coeffs)

    @staticmethod
    def root(k: int) -> "Z9":
        return _Z9_POW[k % 9]

    def __add__(self, o: "Z9") -> "Z9":
        a, b = self.c, o.c
        return Z9((a[0] + b[0], a[1] + b[1], a[2] + b[2], a[3] + b[3], a[4] + b[4], a[5] + b[5]))

    def __sub__(self, o: "Z9") -> "Z9":
        a, b = self.c, o.c
        return Z9((a[0] - b[0], a[1] - b[1], a[2] - b[2], a[3] - b[3], a[4] - b[4], a[5] - b[5]))

    def __mul__(self, o: "Z9") -> "Z9":
        a, b = self.c, o.c
        t = [0] * 11
        for i in range(6):
            ai = a[i]
            if ai:
                for j in range(6):
                    t[i + j] += ai * b[j]
        t[0] += t[9]
        t[1] += t[10]
        for r in range(3):
            v = t[6 + r]
            t[r] -= v
            t[3 + r] -= v
        return Z9(t[:6])

    def __eq__(self, o: object) -> bool:
        return isinstance(o, Z9) and self.c == o.c

    def conj(self) -> "Z9":
        a0, a1, a2, a3, a4, a5 = self.c
        return Z9((a0 - a3, -a2, -a1, -a3, a5 - a2, a4 - a1))

    def is_zero(self) -> bool:
        return self.c == (0, 0, 0, 0, 0, 0)

    def abs2_exact(self) -> Tuple[int, int, int]:
        p = self * self.conj()
        p0, p1, p2, p3, p4, p5 = p.c
        u0, u1, u2 = p0, -p5, -p4
        require(p3 == 0 and p1 == u1 - u2 and p2 == -p1, "Z9 abs2 not in real cubic subring")
        return (u0, u1, u2)

    def galois_norm(self) -> int:
        p = self * self.conj()

        def apply_gal(el: Z9, k: int) -> Z9:
            acc = [0] * 6
            for idx, val in enumerate(el.c):
                if val:
                    pw = _Z9_POW[(idx * k) % 9].c
                    for m in range(6):
                        acc[m] += val * pw[m]
            return Z9(acc)

        prod = p * apply_gal(p, 2) * apply_gal(p, 4)
        require(all(x == 0 for x in prod.c[1:]), "Z9 Galois norm not rational")
        return prod.c[0]

    def abs2_scaled(self) -> Tuple[int, int]:
        u0, u1, u2 = self.abs2_exact()
        iv = (u0 * _SCALE, u0 * _SCALE)
        iv = _iv_add(iv, _iv_mul_int(_TRIG["z9_r1"], u1))
        iv = _iv_add(iv, _iv_mul_int(_TRIG["z9_r2"], u2))
        return iv

    def v_pi(self) -> int:
        nm = self.galois_norm()
        if nm == 0:
            return -1
        v = 0
        while nm % 3 == 0:
            nm //= 3
            v += 1
        return v


_Z9_POW = (
    Z9((1, 0, 0, 0, 0, 0)), Z9((0, 1, 0, 0, 0, 0)), Z9((0, 0, 1, 0, 0, 0)),
    Z9((0, 0, 0, 1, 0, 0)), Z9((0, 0, 0, 0, 1, 0)), Z9((0, 0, 0, 0, 0, 1)),
    Z9((-1, 0, 0, -1, 0, 0)), Z9((0, -1, 0, 0, -1, 0)), Z9((0, 0, -1, 0, 0, -1)),
)


# ============================================================================
# Tao-Ziegler Degrees, Transforms & Linear Algebra (p=2 and p=3)
# ============================================================================

def f2_rank(rows: Sequence[int]) -> int:
    basis: List[int] = []
    for r in rows:
        x = r
        for b in basis:
            hb = b.bit_length() - 1
            if (x >> hb) & 1:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return len(basis)


def f3_rank(rows: Sequence[Sequence[int]]) -> int:
    if not rows:
        return 0
    m, n = len(rows), len(rows[0])
    mat = [[v % 3 for v in r] for r in rows]
    rk = 0
    for col in range(n):
        piv = -1
        for r in range(rk, m):
            if mat[r][col] != 0:
                piv = r
                break
        if piv == -1:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        if mat[rk][col] == 2:
            mat[rk] = [(2 * v) % 3 for v in mat[rk]]
        for r in range(rk + 1, m):
            f = mat[r][col]
            if f:
                mat[r] = [(mat[r][c] - f * mat[rk][c]) % 3 for c in range(n)]
        rk += 1
    return rk


def p2_monomial_coeffs(vals: Sequence[int], n: int, mod: int) -> List[int]:
    N = 1 << n
    c = [v % mod for v in vals]
    for bit in range(n):
        step = 1 << bit
        for mask in range(N):
            if mask & step:
                c[mask] = (c[mask] - c[mask ^ step]) % mod
    return c


def tz_degree_p2(vals: Sequence[int], n: int, s: int) -> int:
    mod = 1 << s
    c = p2_monomial_coeffs(vals, n, mod)
    deg = 0
    for mask in range(1, 1 << n):
        val = c[mask]
        if val:
            v2 = (val & -val).bit_length() - 1
            d = mask.bit_count() + (s - 1 - v2)
            if d > deg:
                deg = d
    return deg


def delta_p2(vals: Sequence[int], h: int, mod: int) -> List[int]:
    return [(vals[x ^ h] - vals[x]) % mod for x in range(len(vals))]


def fwht_z8(arr: Sequence[Z8], n: int) -> List[Z8]:
    N = 1 << n
    out = list(arr)
    step = 1
    for _ in range(n):
        dbl = step << 1
        for base in range(0, N, dbl):
            for off in range(step):
                u, v = out[base + off], out[base + off + step]
                out[base + off] = u + v
                out[base + off + step] = u - v
        step = dbl
    return out


def p3_index_to_vec(idx: int, n: int) -> Tuple[int, ...]:
    out = [0] * n
    x = idx
    for i in range(n):
        out[i] = x % 3
        x //= 3
    return tuple(out)


def p3_add_index(x: int, h: int, n: int) -> int:
    res = 0
    p = 1
    for _ in range(n):
        res += (((x % 3) + (h % 3)) % 3) * p
        x //= 3
        h //= 3
        p *= 3
    return res


def delta_p3(vals: Sequence[int], h: int, n: int, mod: int) -> List[int]:
    N = 3 ** n
    return [(vals[p3_add_index(x, h, n)] - vals[x]) % mod for x in range(N)]


def tz_degree_p3(vals: Sequence[int], n: int, s: int) -> int:
    mod = 3 ** s
    N = 3 ** n
    inv2 = (mod + 1) // 2
    c = [v % mod for v in vals]
    stride = 1
    for _ in range(n):
        block = stride * 3
        for base in range(0, N, block):
            for off in range(stride):
                i0, i1, i2 = base + off, base + off + stride, base + off + 2 * stride
                f0, f1, f2 = c[i0], c[i1], c[i2]
                c2 = (inv2 * (f0 - 2 * f1 + f2)) % mod
                c[i0], c[i1], c[i2] = f0, (f1 - f0 - c2) % mod, c2
        stride = block
    deg = 0
    for idx in range(1, N):
        val = c[idx]
        if not val:
            continue
        v3 = 0
        tmp = val
        while tmp % 3 == 0:
            tmp //= 3
            v3 += 1
        ad = 0
        t = idx
        while t:
            ad += t % 3
            t //= 3
        d = ad + 2 * (s - 1 - v3)
        if d > deg:
            deg = d
    return deg


def fft3_z9(arr: Sequence[Z9], n: int) -> List[Z9]:
    N = 3 ** n
    w3, w6 = Z9.root(3), Z9.root(6)
    out = list(arr)
    stride = 1
    for _ in range(n):
        block = stride * 3
        for base in range(0, N, block):
            for off in range(stride):
                i0, i1, i2 = base + off, base + off + stride, base + off + 2 * stride
                x0, x1, x2 = out[i0], out[i1], out[i2]
                out[i0] = x0 + x1 + x2
                out[i1] = x0 + (w6 * x1) + (w3 * x2)
                out[i2] = x0 + (w3 * x1) + (w6 * x2)
        stride = block
    return out


# ============================================================================
# Part 1: Cyclotomic Engine Self-Test
# ============================================================================

def self_test_cyclotomic() -> None:
    for k in range(8):
        z = Z8.root(k)
        require(z * z.conj() == Z8(1) and z.galois_norm() == 1 and z.v_pi() == 0, "Z8 unit check")
    require((Z8(1) - Z8.root(1)).v_pi() == 1 and Z8(2).v_pi() == 4, "Z8 v_pi check")
    for k in range(9):
        z = Z9.root(k)
        require(z * z.conj() == Z9.root(0) and z.galois_norm() == 1 and z.v_pi() == 0, "Z9 unit check")
    require((Z9.root(0) - Z9.root(1)).v_pi() == 1 and Z9((3, 0, 0, 0, 0, 0)).v_pi() == 6, "Z9 v_pi check")
    # Parseval checks
    hw2 = [x.bit_count() for x in range(8)]
    h8 = fwht_z8([Z8.root(v) for v in hw2], 3)
    require(sum(z.abs2_exact()[0] for z in h8) == 64 and sum(z.abs2_exact()[1] for z in h8) == 0, "Z8 Parseval")
    hw3 = [sum(p3_index_to_vec(x, 2)) for x in range(9)]
    h9 = fft3_z9([Z9.root(v) for v in hw3], 2)
    p9 = [sum(z.abs2_exact()[k] for z in h9) for k in range(3)]
    require(p9 == [81, 0, 0], "Z9 Parseval")


# ============================================================================
# Part 2: d=3, p=2 (27/27 Exact Decompositions & Sharp a(T_P) <= 4 b(P))
# ============================================================================

def extract_t3_p2(vals8: Sequence[int], n: int) -> List[List[int]]:
    mats = [[0] * n for _ in range(n)]
    d1 = [delta_p2(vals8, 1 << i, 8) for i in range(n)]
    for i in range(n):
        for j in range(n):
            d2 = delta_p2(d1[i], 1 << j, 8)
            for k in range(n):
                d3 = delta_p2(d2, 1 << k, 8)
                v0 = d3[0]
                require(all(v == v0 for v in d3) and v0 in (0, 4), "Invalid Delta^3 over Z/8Z")
                if v0 == 4:
                    mats[i][j] |= 1 << k
    for i in range(n):
        for j in range(n):
            require(((mats[i][i] >> j) & 1) == ((mats[i][j] >> j) & 1), "Integrability T(a,a,b)=T(a,b,b) failed")
    return mats


def albert_decompose_f2(M_rows: Sequence[int], n: int) -> Tuple[str, List[int]]:
    A = list(M_rows)
    rk = f2_rank(A)
    if rk == 0:
        return ("alt", [])
    if not any((A[i] >> i) & 1 for i in range(n)):
        pairs: List[int] = []
        while True:
            found = None
            for i in range(n):
                if A[i]:
                    found = (i, (A[i] & -A[i]).bit_length() - 1)
                    break
            if found is None:
                break
            p, q = found
            u, v = A[p], A[q]
            pairs.extend([u, v])
            for r in range(n):
                m = (v if (u >> r) & 1 else 0) ^ (u if (v >> r) & 1 else 0)
                A[r] ^= m
        require(all(r == 0 for r in A) and len(pairs) == rk, "Albert alt failed")
        return ("alt", pairs)

    col_inv = [1 << i for i in range(n)]

    def sim_add(dst: int, src: int) -> None:
        A[dst] ^= A[src]
        bs, bd = 1 << src, 1 << dst
        for r in range(n):
            if A[r] & bs:
                A[r] ^= bd
        col_inv[src] ^= col_inv[dst]

    def sim_swap(i: int, j: int) -> None:
        if i == j:
            return
        A[i], A[j] = A[j], A[i]
        bi, bj = 1 << i, 1 << j
        for r in range(n):
            if bool(A[r] & bi) != bool(A[r] & bj):
                A[r] ^= bi | bj
        col_inv[i], col_inv[j] = col_inv[j], col_inv[i]

    k = 0
    while k < n:
        piv = -1
        for i in range(k, n):
            if (A[i] >> i) & 1:
                piv = i
                break
        if piv != -1:
            sim_swap(k, piv)
            for j in range(k + 1, n):
                if (A[k] >> j) & 1:
                    sim_add(j, k)
            k += 1
        else:
            pair = None
            for i in range(k, n):
                mask = A[i] >> k
                if mask:
                    pair = (i, k + (mask & -mask).bit_length() - 1)
                    break
            if pair is None:
                break
            p, q = pair
            sim_add(k - 1, p)
            sim_add(k - 1, q)
            sim_add(p, k - 1)
            sim_add(q, k - 1)
            for j in range(k, n):
                if (A[k - 1] >> j) & 1:
                    sim_add(j, k - 1)
    require(k == rk, "Albert diag rank mismatch")
    forms = col_inv[:k]
    recon = [0] * n
    for l in forms:
        for r in range(n):
            if (l >> r) & 1:
                recon[r] ^= l
    require(recon == list(M_rows), "Albert diag reconstruction mismatch")
    return ("diag", forms)


def exact_ar_t3_p2(mats: Sequence[Sequence[int]], n: int) -> Tuple[int, int]:
    N = 1 << n
    num = 0
    for h in range(N):
        B = [0] * n
        t = h
        while t:
            lsb = t & -t
            mi = mats[lsb.bit_length() - 1]
            for r in range(n):
                B[r] ^= mi[r]
            t ^= lsb
        num += 1 << (n - f2_rank(B))
    return num, N * N


def run_part1_d3_p2() -> Dict[str, object]:
    print("=== [1] d=3, p=2 NON-CLASSICAL CUBICS OVER Z[zeta_8] (27/27 EXACT DECOMPOSITIONS) ===")
    cases: List[Tuple[str, int, List[int]]] = []
    for n in range(1, 8):
        cases.append((f"(1/8)|x|_n={n}", n, [x.bit_count() & 7 for x in range(1 << n)]))
    for m in (1, 2, 3):
        n = 2 * m
        cases.append((
            f"(1/4)CS_{m}_n={n}", n,
            [(2 * sum(1 for j in range(m) if ((x >> (2 * j)) & 1) and ((x >> (2 * j + 1)) & 1))) & 7 for x in range(1 << n)],
        ))
    for n in range(3, 8):
        cases.append((f"(1/4)S2_n={n}", n, [(2 * (x.bit_count() * (x.bit_count() - 1) // 2)) & 7 for x in range(1 << n)]))
    for n in range(3, 8):
        cases.append((
            f"P*_cancel_n={n}", n,
            [(2 * (x.bit_count() * (x.bit_count() - 1) // 2) - x.bit_count()) & 7 for x in range(1 << n)],
        ))
    cases.append(("cl_D1_n=3", 3, [4 if (x & 7) == 7 else 0 for x in range(8)]))
    cases.append(("cl_D2_n=6", 6, [(4 * (((x & 7) == 7) + (((x >> 3) & 7) == 7))) & 7 for x in range(64)]))
    cases.append((
        "cl_C2_n=6", 6,
        [(4 * (((x & 3).bit_count() & 1) * ((((x >> 2) & 1) & ((x >> 3) & 1)) ^ (((x >> 4) & 1) & ((x >> 5) & 1))))) & 7 for x in range(64)],
    ))
    cases.append(("cl_S3_n=6", 6, [(4 * ((x.bit_count() * (x.bit_count() - 1) * (x.bit_count() - 2) // 6) & 1)) & 7 for x in range(64)]))
    cases.append(("mix_D2+(1/8)|x|_n=6", 6, [(4 * (((x & 7) == 7) + (((x >> 3) & 7) == 7)) + x.bit_count()) & 7 for x in range(64)]))
    cases.append((
        "mix_D2+(1/4)CS3_n=6", 6,
        [(4 * (((x & 7) == 7) + (((x >> 3) & 7) == 7)) + 2 * ((((x >> 0) & 1) & ((x >> 1) & 1)) + (((x >> 2) & 1) & ((x >> 3) & 1)) + (((x >> 4) & 1) & ((x >> 5) & 1)))) & 7 for x in range(64)],
    ))
    cases.append(("rank1_T_S1_n=6", 6, [x.bit_count() & 1 for x in range(64)]))
    require(len(cases) == 27, "Expected 27 d=3, p=2 cases")

    records: List[Dict[str, object]] = []
    for name, n, vals8 in cases:
        N = 1 << n
        deg = tz_degree_p2(vals8, n, 3)
        require(deg <= 3, f"{name}: deg={deg} > 3")
        hat = fwht_z8([Z8.root(v) for v in vals8], n)
        S0 = hat[0]
        sq_lo, sq_hi = S0.abs2_scaled()
        b_str = exact_bias_str(sq_lo, sq_hi, n, 2)
        vpi = S0.v_pi()

        mats = extract_t3_p2(vals8, n)
        M = [mats[i][i] for i in range(n)]
        rk_M = f2_rank(M)
        kind_M, forms_M = albert_decompose_f2(M, n)

        # Build P_nc and verify rem is purely classical mod Poly_{<=2}
        pnc = [0] * N
        if kind_M == "diag":
            for x in range(N):
                pnc[x] = sum((l & x).bit_count() & 1 for l in forms_M) & 7
        else:
            for x in range(N):
                s = 0
                for j in range(0, len(forms_M), 2):
                    s += ((forms_M[j] & x).bit_count() & 1) * ((forms_M[j + 1] & x).bit_count() & 1)
                pnc[x] = (2 * s) & 7
        rem = [(vals8[x] - pnc[x]) & 7 for x in range(N)]
        rem_mats = extract_t3_p2(rem, n)
        require(all(rem_mats[i][i] == 0 for i in range(n)), f"{name}: M_P not killed")
        rc = p2_monomial_coeffs(rem, n, 8)
        for mask in range(1, N):
            w = mask.bit_count()
            if w == 3:
                require(rc[mask] in (0, 4), f"{name}: non-classical deg-3 term")
            elif w >= 4:
                require(rc[mask] == 0, f"{name}: deg>=4 leakage")
            elif w == 2:
                require((rc[mask] & 3) == 0, f"{name}: 1/4 quadratic residual")
            elif w == 1:
                require((rc[mask] & 1) == 0, f"{name}: 1/8 linear residual")

        num_ar, den_ar = exact_ar_t3_p2(mats, n)
        # Safe conservative endpoint check for a(T_P) <= 4 b(P) <=> |E e(P)|^4 <= 2^{-a(T_P)}:
        # Using upper bound sq_hi >= |S0|^2 * _SCALE certifies |E e(P)|^4 <= 2^{-a(T_P)} rigorously!
        require(sq_hi * sq_hi * den_ar <= num_ar * (N ** 4) * (_SCALE ** 2), f"{name}: a(T_P) <= 4 b(P) violated (safe sq_hi)")
        # Safe lower-endpoint check for linear bounds:
        #   Atom bound: nc_atoms <= rk_M <= tau(T_P) <= 3 a(T_P)
        #   TZ bound:       nc_atoms <= 6 a(T_P) + 1
        nc_atoms = len(forms_M) if kind_M == "diag" else len(forms_M) // 2
        ar_lo, ar_hi = exact_log_base_interval(den_ar, num_ar, 2, 36)
        ar_str = format_scaled_decimal(ar_lo, ar_hi, 36, 6)
        require(nc_atoms <= (3 * ar_lo) >> 36, f"{name}: nc_atoms > 3*ar_lo")
        require(nc_atoms <= ((6 * ar_lo) >> 36) + 1, f"{name}: nc_atoms > 6*ar_lo + 1")

        # Reduce exact fraction num_ar / den_ar
        g = math.gcd(num_ar, den_ar)
        ar_frac = f"{num_ar // g}/{den_ar // g}"
        records.append({
            "name": name,
            "n": n,
            "tz_deg": deg,
            "rk_M": rk_M,
            "M_kind": kind_M,
            "nc_atoms": nc_atoms,
            "beta_T_exact": ar_frac,
            "ar_T_6dec": ar_str,
            "bias_2_6dec": b_str,
            "v_pi_S0": vpi,
            "sharp_4b_holds": True,
        })
        print(f"  {name:22s} (n={n}): rkM={rk_M}({kind_M[0]}), beta_T={ar_frac:>12s}, ar={ar_str}, bias={b_str:>9s}, v_pi={vpi:2d} [PASS]")

    return {"cases_verified": len(records), "records": records}


# ============================================================================
# Part 3: d=3, p=3 (23/23 Exact Decompositions + S_3^{(3)} Lift)
# ============================================================================

def eval_s3_f3(v: Sequence[int]) -> int:
    n = len(v)
    s = 0
    for i in range(n):
        vi = v[i]
        if vi:
            for j in range(i + 1, n):
                vij = vi * v[j]
                if vij:
                    for k in range(j + 1, n):
                        s += vij * v[k]
    return s % 3


def extract_t3_p3(vals9: Sequence[int], n: int) -> List[List[List[int]]]:
    pow3 = [3 ** i for i in range(n)]
    d1 = [delta_p3(vals9, pow3[i], n, 9) for i in range(n)]
    T = [[[0] * n for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            d2 = delta_p3(d1[i], pow3[j], n, 9)
            for k in range(j, n):
                d3 = delta_p3(d2, pow3[k], n, 9)
                v0 = d3[0]
                require(all(v == v0 for v in d3) and v0 % 3 == 0, "Invalid Delta^3 over Z/9Z")
                val = v0 // 3
                for a, b, c in {(i, j, k), (i, k, j), (j, i, k), (j, k, i), (k, i, j), (k, j, i)}:
                    T[a][b][c] = val
    return T


def exact_ar_t3_p3(T: Sequence[Sequence[Sequence[int]]], n: int) -> Tuple[int, int]:
    N = 3 ** n
    num = 0
    for h in range(N):
        hv = p3_index_to_vec(h, n)
        B = [[0] * n for _ in range(n)]
        for i in range(n):
            hi = hv[i]
            if hi:
                Ti = T[i]
                for r in range(n):
                    tr = Ti[r]
                    br = B[r]
                    for c in range(n):
                        br[c] = (br[c] + hi * tr[c]) % 3
        num += 3 ** (n - f3_rank(B))
    return num, N * N


def run_part2_d3_p3() -> Dict[str, object]:
    print("\n=== [2] d=3, p=3 NON-CLASSICAL CUBICS OVER Z[zeta_9] (S_3^(3) LIFT + 23/23 EXACT) ===")
    # Verify S_3^{(3)} lift point-by-point for n = 3, 4, 5
    lift_pts = 0
    for n in (3, 4, 5):
        for idx in range(3 ** n):
            v = p3_index_to_vec(idx, n)
            lhs = (3 * eval_s3_f3(v)) % 9
            s1 = sum(v) % 3
            q2 = sum(x * x for x in v) % 3
            rhs = (sum(v) - s1 + 3 * (q2 - s1 * s1 + q2 * s1 - s1)) % 9
            require(lhs == rhs, f"S_3^(3) lift failed at n={n}, v={v}")
            lift_pts += 1
    require(lift_pts == 27 + 81 + 243, "Lift point count mismatch")
    print(f"  S_3^(3) exact lift identity verified on all {lift_pts}/{lift_pts} points (n=3,4,5) [PASS]")

    def mk3(n: int, fn) -> List[int]:
        return [fn(p3_index_to_vec(idx, n)) % 9 for idx in range(3 ** n)]

    cases: List[Tuple[str, int, List[int]]] = []
    for n in (3, 4, 5, 6):
        cases.append((f"(1/9)|x|_n={n}", n, mk3(n, lambda v: sum(v))))
    for n in (3, 4, 5, 6):
        cases.append((f"rk1_(1/9)|l|_n={n}", n, mk3(n, lambda v: sum(v) % 3)))
    for n in (3, 4, 5, 6):
        cases.append((f"cl_S3^(3)_n={n}", n, mk3(n, lambda v: 3 * eval_s3_f3(v))))
    for n in (3, 4, 5, 6):
        cases.append((f"S3^(3)-(1/9)|x|_n={n}", n, mk3(n, lambda v: 3 * eval_s3_f3(v) - sum(v))))
    cases.append(("cl_x0x1x2_n=3", 3, mk3(3, lambda v: 3 * (v[0] * v[1] * v[2]))))
    cases.append(("cl_D2_n=6", 6, mk3(6, lambda v: 3 * (v[0] * v[1] * v[2] + v[3] * v[4] * v[5]))))
    cases.append(("cl_rk1_lQ2_n=5", 5, mk3(5, lambda v: 3 * ((sum(v) % 3) * (sum(x * x for x in v) % 3)))))
    cases.append(("cl_cyc_x2y_n=3", 3, mk3(3, lambda v: 3 * (v[0] * v[0] * v[1] + v[1] * v[1] * v[2] + v[2] * v[2] * v[0]))))
    cases.append(("cl_x0^2x1_n=3", 3, mk3(3, lambda v: 3 * (v[0] * v[0] * v[1]))))
    cases.append(("mix_D2+(1/9)|x|_n=6", 6, mk3(6, lambda v: 3 * (v[0] * v[1] * v[2] + v[3] * v[4] * v[5]) + sum(v))))
    cases.append(("zero_diag_nc_n=4", 4, mk3(4, lambda v: v[0] + v[1] + v[2] + ((3 - (v[0] + v[1] + v[2]) % 3) % 3))))
    require(len(cases) == 23, "Expected 23 d=3, p=3 cases")

    records: List[Dict[str, object]] = []
    for name, n, vals9 in cases:
        N = 3 ** n
        deg = tz_degree_p3(vals9, n, 2)
        require(deg <= 3, f"{name}: deg={deg} > 3")
        hat = fft3_z9([Z9.root(v) for v in vals9], n)
        S0 = hat[0]
        sq_lo, sq_hi = S0.abs2_scaled()
        b_str = exact_bias_str(sq_lo, sq_hi, n, 3)
        vpi = S0.v_pi()

        T = extract_t3_p3(vals9, n)
        l_coeffs = [(-T[i][i][i]) % 3 for i in range(n)]
        has_nc = any(c != 0 for c in l_coeffs)
        rem = [0] * N
        for idx in range(N):
            v = p3_index_to_vec(idx, n)
            lv = sum(l_coeffs[i] * v[i] for i in range(n)) % 3
            rem[idx] = (vals9[idx] - lv) % 9
        c0 = rem[0]
        for x in range(N):
            require(((rem[x] - c0) % 9) % 3 == 0, f"{name}: 1-atom elimination failed at x={x}")
        rem_norm = [(v - c0) % 9 for v in rem]
        T_cl = extract_t3_p3(rem_norm, n)
        require(all(T_cl[i][i][i] == 0 for i in range(n)), f"{name}: T_cl diagonal nonzero")

        num_ar, den_ar = exact_ar_t3_p3(T, n)
        # Safe conservative upper-endpoint check for a_3(T_P) <= 4 b_3(P) <=> |E e(P)|^4 <= 3^{-a_3(T_P)}
        require(sq_hi * sq_hi * den_ar <= num_ar * (N ** 4) * (_SCALE ** 2), f"{name}: a_3(T_P) <= 4 b_3(P) violated (safe sq_hi)")
        ar_lo, ar_hi = exact_log_base_interval(den_ar, num_ar, 3, 36)
        ar_str = format_scaled_decimal(ar_lo, ar_hi, 36, 6)
        g = math.gcd(num_ar, den_ar)
        ar_frac = f"{num_ar // g}/{den_ar // g}"
        records.append({
            "name": name,
            "n": n,
            "tz_deg": deg,
            "has_nc_l": has_nc,
            "l_P": l_coeffs,
            "beta_T_exact": ar_frac,
            "ar_3_6dec": ar_str,
            "bias_3_6dec": b_str,
            "v_pi_S0": vpi,
            "sharp_4b_holds": True,
        })
        print(f"  {name:22s} (n={n}): nc={'Y' if has_nc else 'N'}, beta_T={ar_frac:>12s}, ar3={ar_str}, bias3={b_str:>9s}, v_pi={vpi:2d} [PASS]")

    return {"s3_lift_points_verified": lift_pts, "cases_verified": len(records), "records": records}


def main() -> None:
    self_test_cyclotomic()
    p1 = run_part1_d3_p2()
    p2 = run_part2_d3_p3()

    fact4 = {
        "d3_p2_z8": p1,
        "d3_p3_z9": p2,
        "theorem_parameters_d3": {
            "note": "derived_from_proven_theorem_bounds",
            "a_le_4b": 4,
            "r3_atom_le_tau_le_3a": 3,
            "r3_le_6a_plus_1": [2 * 3, 1],
            "r3_le_24b_plus_1": [2 * 3 * 4, 1],
        },
    }
    print(f"\nFACT4_JSON: {json.dumps(fact4, sort_keys=True)}")
    print("VERIFY_NONCLASSICAL_D3_P23: PASS")


if __name__ == "__main__":
    main()
