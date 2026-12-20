"""Standalone zero-float verification of the Weyl Collision-Defect Spectral Bridge.

Verifies (pure Python stdlib, ZERO floats, ZERO assert):
1. Binary Cubic Derivative Spectral & Collision-Defect Bridge (Theorem B4):
       2^{-AR(T_C)} == E_h [A(f_h)^{-2}] == E_h [(1 + Delta_min(T_{D_{f_h} H}) / N^3)^{-2}]
   verified to EXACT Fraction equality across ALL 20 nonzero n <= 7 alternating orbits
   (1,816 derivatives) + Golay g_22 (1,024 derivatives) + Golay G_24 (2,048 derivatives)
   = 4,888/4,888 derivatives!
   Also verifies combined original-phase lower bound:
       log_2 A(C) >= max{(1/2) AR(T_C), (1/4) max_h rk T_C(h)}
   in exact rational power form: A(C)^2 * 2^{-AR(T_C)} >= 1 AND A(C)^4 >= 2^{max_rk}.
2. Full-4-Depth Quartic Derivative Spectral Bridge (d=4, p=2):
       2^{-a(T_P)} == E_{h1, h2} [A(e(Delta_{h1} Delta_{h2} P))^{-2}]
   verified via exact Z[i] DFT across 8 canonical full-4-depth n = 4 non-classical quartics
   (2,048 quadratic derivatives, verifying exact flat spectrum A(e(Q))^2 == 2^r on every slice!).
   Also verifies ternary d=3, p=3 derivative spectral bridge 3^{-a_3(T_P)} == E_h [A(e(Delta_h P))^{-2}]
   via exact Z[zeta_3] DFT on canonical ternary non-classical cubics!
3. Two Exact Separation Witnesses:
   - Separation I: P_m(t, y, x) = (1/2) t (y + Q_m(x)) for m = 1, 2, 3:
     M(f_m) = 1/2 (fixed max bias), A(f_m) = 1 + 2^m (unbounded spectral mass),
     Delta_min = N^3 * 2^m, while qw_lin = 1, SR(T_{P_m}) = 3, R_3(P_m) = 1.
   - Separation II: f_C(x, y) = (-1)^{x . y + C(x)} for m = 3, 4 (C = 0 vs C = x_0 x_1 x_2):
     identical full Fourier magnitude spectrum |hat f_C(u, v)| == 2^{-m} everywhere
     (A(f_C) = 2^m, M(f_C) = 2^{-m}), yet AR(T_0) = 0 vs AR(T_C) = 5 - log_2 11 > 0!
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import json
import math
from typing import Dict, List, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# ============================================================================
# Exact F_2 Linear Algebra, FWHT, Orbit Builders & Golay Codes
# ============================================================================

def rank_f2(rows: Sequence[int]) -> int:
    basis: List[int] = []
    for x in rows:
        for b in basis:
            hb = b & -b
            if x & hb:
                x ^= b
        if x:
            basis.append(x)
    return len(basis)


def rref_f2(rows: Sequence[int], ncols: int) -> List[int]:
    mat = [r for r in rows if r]
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, len(mat)):
            if (mat[i] >> c) & 1:
                piv = i
                break
        if piv == -1:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        for i in range(len(mat)):
            if i != r and ((mat[i] >> c) & 1):
                mat[i] ^= mat[r]
        r += 1
        if r == len(mat):
            break
    return mat[:r]


def fwht_int(vec: Sequence[int]) -> List[int]:
    a = list(vec)
    n = len(a)
    h = 1
    while h < n:
        for i in range(0, n, h << 1):
            for j in range(i, i + h):
                x, y = a[j], a[j + h]
                a[j] = x + y
                a[j + h] = x - y
        h <<= 1
    return a


def build_20_orbits() -> List[Tuple[str, int, List[Tuple[int, int, int]]]]:
    b_c20_5 = [149697, 952322, 639108, 639048, 542736, 755936, 354560, 698880, 52224, 1044480]
    has_0 = [b for b in b_c20_5 if b & 1]
    no_0 = [b for b in b_c20_5 if not (b & 1)]
    c0_b = no_0 + [b ^ has_0[0] for b in has_0[1:]]
    h_cws = []
    for mask in (5, 9, 16, 34, 64, 130, 256):
        cw = 0
        for bit, bv in enumerate(c0_b):
            if (mask >> bit) & 1:
                cw ^= bv
        h_cws.append(cw)
    g2_edges = []
    for i in range(7):
        for j in range(i + 1, 7):
            uij = h_cws[i] & h_cws[j]
            for k in range(j + 1, 7):
                if (uij & h_cws[k]).bit_count() & 1:
                    g2_edges.append((i, j, k))
    return [
        ("O_3.1", 3, [(0, 1, 2)]),
        ("O_4.1", 4, [(0, 1, 2)]),
        ("O_5.1", 5, [(0, 1, 2)]),
        ("O_5.2", 5, [(0, 1, 4), (0, 2, 3)]),
        ("O_6.1", 6, [(0, 1, 2)]),
        ("O_6.2", 6, [(0, 1, 4), (0, 2, 3)]),
        ("O_6.3", 6, [(0, 2, 4), (0, 2, 5), (0, 3, 5), (1, 2, 5), (1, 3, 4)]),
        ("O_6.4", 6, [(0, 4, 5), (1, 2, 3)]),
        ("O_6.5", 6, [(0, 1, 5), (0, 2, 4), (1, 2, 3)]),
        ("O_7.1", 7, [(0, 1, 2)]),
        ("O_7.2", 7, [(0, 1, 2), (0, 3, 4), (0, 5, 6)]),
        ("O_7.3", 7, [(0, 1, 4), (0, 2, 3)]),
        ("O_7.4", 7, [(0, 2, 4), (0, 2, 5), (0, 3, 5), (1, 2, 5), (1, 3, 4)]),
        ("O_7.5", 7, [(0, 4, 5), (1, 2, 3)]),
        ("O_7.6", 7, [(0, 1, 5), (0, 2, 4), (1, 2, 3)]),
        ("O_7.7", 7, [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (1, 4, 6), (2, 3, 6), (2, 4, 5)]),
        ("O_7.8", 7, [(0, 2, 4), (0, 2, 5), (0, 3, 5), (1, 2, 5), (1, 3, 4), (0, 1, 6)]),
        ("O_7.9", 7, [(0, 1, 2), (1, 2, 3), (2, 3, 4), (3, 4, 5), (4, 5, 6)]),
        ("O_7.10", 7, g2_edges),
        ("O_7.11", 7, [(0, 1, 2), (3, 4, 5), (0, 3, 6), (1, 4, 6)]),
    ]


def gen_golay_24_basis() -> List[int]:
    qr11 = {0, 1, 3, 4, 5, 9}
    gens = [(1 << 0) | ((((1 << 12) - 1) ^ 1) << 12)]
    for i in range(11):
        rb = 1
        for j in range(11):
            if ((j - i) % 11) in qr11:
                rb |= 1 << (1 + j)
        gens.append((1 << (1 + i)) | (rb << 12))
    return rref_f2(gens, 24)


def gen_golay_22_basis(b24: Sequence[int]) -> List[int]:
    cws = [0]
    for b in b24:
        cws += [x ^ b for x in cws]
    sub22 = [c >> 2 for c in cws if (c & 1) == ((c >> 1) & 1)]
    return rref_f2(sub22, 22)


def cubic_from_self_dual_puncture(basis: Sequence[int], p: int = 0) -> Tuple[int, List[Tuple[int, int, int]]]:
    has_p = [b for b in basis if (b >> p) & 1]
    no_p = [b for b in basis if not ((b >> p) & 1)]
    piv = has_p[0]
    cp = no_p + [b ^ piv for b in has_p[1:]]
    n = len(cp)
    edges = []
    for i in range(n):
        for j in range(i + 1, n):
            uij = cp[i] & cp[j]
            for k in range(j + 1, n):
                if (uij & cp[k]).bit_count() & 1:
                    edges.append((i, j, k))
    return n, edges


def alt_tensor_mode1_ranks(n: int, edges: Sequence[Tuple[int, int, int]]) -> List[int]:
    s1 = [[0] * n for _ in range(n)]
    cnt: Counter[Tuple[int, int, int]] = Counter()
    for i, j, k in edges:
        cnt[tuple(sorted((i, j, k)))] ^= 1
    for (i, j, k), v in cnt.items():
        if v:
            s1[i][j] ^= 1 << k
            s1[j][i] ^= 1 << k
            s1[i][k] ^= 1 << j
            s1[k][i] ^= 1 << j
            s1[j][k] ^= 1 << i
            s1[k][j] ^= 1 << i
    N = 1 << n
    rows = [[0] * n for _ in range(N)]
    for bit in range(n):
        step = 1 << bit
        sb = s1[bit]
        for x in range(step):
            prev = rows[x]
            rows[x | step] = [prev[j] ^ sb[j] for j in range(n)]
    return [rank_f2(r) for r in rows]


def pure_cubic_tt(n: int, edges: Sequence[Tuple[int, int, int]]) -> List[int]:
    N = 1 << n
    f = [0] * N
    for i, j, k in edges:
        m = (1 << i) | (1 << j) | (1 << k)
        for x in range(N):
            if (x & m) == m:
                f[x] ^= 1
    return f


# ============================================================================
# Part 1: Binary Cubic Bridge across 20 Orbits + Golay g_22 + Golay G_24 (4,888 derivs)
# ============================================================================

def run_part1_binary_cubic_bridge() -> Dict[str, object]:
    print("=== [1] BINARY CUBIC COLLISION-DEFECT BRIDGE (20 ORBITS + GOLAY g_22 + G_24: 4,888 DERIVS) ===")
    b24 = gen_golay_24_basis()
    n24, e24 = cubic_from_self_dual_puncture(b24, 0)
    b22 = gen_golay_22_basis(b24)
    n22, e22 = cubic_from_self_dual_puncture(b22, 0)

    items = build_20_orbits() + [("Golay_g22", n22, e22), ("Golay_G24", n24, e24)]
    records: List[Dict[str, object]] = []
    total_derivs = 0

    for name, n, edges in items:
        N = 1 << n
        N3 = N * N * N
        rks = alt_tensor_mode1_ranks(n, edges)
        max_rk = max(rks)
        bias_T = Fraction(sum(1 << (n - r) for r in rks), N * N)

        f_tt = pure_cubic_tt(n, edges)
        w_C = fwht_int([-1 if v else 1 for v in f_tt])
        A_C = Fraction(sum(abs(v) for v in w_C), N)

        # Combined original-phase lower bound: log_2 A(C) >= max{AR/2, max_rk/4}
        require(A_C * A_C * bias_T >= 1, f"A(C)^2 >= 2^AR failed on {name}")
        require((A_C ** 4) >= (1 << max_rk), f"A(C)^4 >= 2^max_rk failed on {name}")
        cmp_v = (1 << max_rk) * bias_T * bias_T
        tighter = "AR/2" if cmp_v < 1 else ("max_rk/4" if cmp_v > 1 else "TIE")

        # Exact derivative spectral loop over ALL h in F_2^n
        sum_inv = Fraction(0)
        for h in range(N):
            fh = [-1 if (f_tt[x] ^ f_tt[x ^ h]) else 1 for x in range(N)]
            wh = fwht_int(fh)
            A_fh = Fraction(sum(abs(v) for v in wh), N)
            require(A_fh * A_fh == Fraction(1 << rks[h]), f"A(f_h)^2 != 2^rk at {name}, h={h}")
            delta_h = N3 * (A_fh - 1)
            require(delta_h.denominator == 1 and delta_h >= 0, f"Invalid Delta_min at {name}, h={h}")
            term = Fraction(1, 1) / ((Fraction(1, 1) + delta_h * Fraction(1, N3)) ** 2)
            require(term == Fraction(1, 1 << rks[h]), "Derivative bridge term mismatch")
            sum_inv += term
        require(sum_inv * Fraction(1, N) == bias_T, f"Binary cubic bridge mismatch on {name}")
        total_derivs += N

        records.append({
            "name": name,
            "n": n,
            "derivatives": N,
            "bias_T": f"{bias_T.numerator}/{bias_T.denominator}",
            "A_C": f"{A_C.numerator}/{A_C.denominator}",
            "max_rk": max_rk,
            "tighter_orig_bound": tighter,
            "bridge_exact": True,
        })
        print(f"  {name:9s} (n={n:2d}, {N:4d} derivs): 2^(-AR) == E_h[(1+Delta_min/N^3)^(-2)] == {str(bias_T):>12s} | tighter: {tighter}")

    require(total_derivs == 4888, f"Expected 4888 derivatives, got {total_derivs}")
    print(f"  TOTAL BINARY CUBIC DERIVATIVES VERIFIED EXACT: {total_derivs}/4,888 [PASS]")
    return {"total_derivatives_verified": total_derivs, "cubics_verified": len(records), "records": records}


# ============================================================================
# Part 2: Full-4-Depth Quartic (8 cases, n=4) & Ternary Cubic Derivative Bridge
# ============================================================================

def build_8_canonical_quartics_n4() -> List[Tuple[str, List[int]]]:
    """8 canonical full-4-depth degree-4 polynomials on F_2^4 -> (1/16)Z/Z."""
    N = 16
    out: List[Tuple[str, List[int]]] = []
    # 1. Pure S_4 (classical)
    out.append(("cl_S4", [8 * (1 if x == 15 else 0) for x in range(N)]))
    # 2. Pure depth-3 (1/16)|x|
    out.append(("d3_hw", [x.bit_count() & 15 for x in range(N)]))
    # 3. Pure depth-2 (1/8) S_2
    out.append(("d2_S2", [(2 * math.comb(x.bit_count(), 2)) & 15 for x in range(N)]))
    # 4. Pure depth-1 (1/4) S_3
    out.append(("d1_S3", [(4 * math.comb(x.bit_count(), 3)) & 15 for x in range(N)]))
    # 5. Full 4-depth symmetric mix S_4 + (1/4)S_3 + (1/8)S_2 + (1/16)|x|
    out.append(("all4_sym", [(8 * (x == 15) + 4 * math.comb(x.bit_count(), 3) + 2 * math.comb(x.bit_count(), 2) + x.bit_count()) & 15 for x in range(N)]))
    # 6. Full 4-depth asymmetric A: CCCZ + (1/4)x0x1x2 + (1/8)x0x3 + (1/16)(x1+3*x2)
    out.append(("all4_asymA", [
        (8 * (x == 15) + 4 * ((x & 7) == 7) + 2 * (((x & 1) & ((x >> 3) & 1))) + ((x >> 1) & 1) + 3 * ((x >> 2) & 1)) & 15
        for x in range(N)
    ]))
    # 7. Full 4-depth asymmetric B: (1/4)|Q_bent| + (1/8)(x0x2+x1x3) + (1/16)(x0+5*x3)
    out.append(("all4_asymB", [
        (4 * ((((x & 1) & ((x >> 1) & 1)) ^ (((x >> 2) & 1) & ((x >> 3) & 1)))) + 2 * (((x & 1) & ((x >> 2) & 1)) + (((x >> 1) & 1) & ((x >> 3) & 1))) + (x & 1) + 5 * ((x >> 3) & 1)) & 15
        for x in range(N)
    ]))
    # 8. Full 4-depth asymmetric C: CCCZ + (1/4)(x0x1x3 + x1x2x3) + (1/8)(3*x0x1 + 5*x2x3) + (1/16)(7*x0 + 9*x1 + 11*x2 + 13*x3)
    out.append(("all4_asymC", [
        (8 * (x == 15) + 4 * (((x & 11) == 11) + ((x & 14) == 14)) + 2 * (3 * ((x & 3) == 3) + 5 * ((x & 12) == 12)) + 7 * (x & 1) + 9 * ((x >> 1) & 1) + 11 * ((x >> 2) & 1) + 13 * ((x >> 3) & 1)) & 15
        for x in range(N)
    ]))
    return out


def delta_p2(vals: Sequence[int], h: int, mod: int) -> List[int]:
    return [(vals[x ^ h] - vals[x]) % mod for x in range(len(vals))]


def extract_ar_t4_p2(vals16: Sequence[int], n: int) -> Fraction:
    N = 1 << n
    d1 = [delta_p2(vals16, 1 << i, 16) for i in range(n)]
    T = [[[0] * n for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            d2 = delta_p2(d1[i], 1 << j, 16)
            for k in range(j, n):
                d3 = delta_p2(d2, 1 << k, 16)
                for l in range(k, n):
                    d4 = delta_p2(d3, 1 << l, 16)
                    v0 = d4[0]
                    require(all(v == v0 for v in d4) and v0 in (0, 8), "Bad Delta^4")
                    if v0 == 8:
                        for a, b, c, d in {
                            (i, j, k, l), (i, j, l, k), (i, k, j, l), (i, k, l, j), (i, l, j, k), (i, l, k, j),
                            (j, i, k, l), (j, i, l, k), (j, k, i, l), (j, k, l, i), (j, l, i, k), (j, l, k, i),
                            (k, i, j, l), (k, i, l, j), (k, j, i, l), (k, j, l, i), (k, l, i, j), (k, l, j, i),
                            (l, i, j, k), (l, i, k, j), (l, j, i, k), (l, j, k, i), (l, k, i, j), (l, k, j, i),
                        }:
                            T[a][b][c] |= 1 << d
    num = 0
    for a in range(N):
        Ta = [[0] * n for _ in range(n)]
        t = a
        while t:
            lsb = t & -t
            Ti = T[lsb.bit_length() - 1]
            for j in range(n):
                for k in range(n):
                    Ta[j][k] ^= Ti[j][k]
            t ^= lsb
        for b in range(N):
            B = [0] * n
            t2 = b
            while t2:
                lsb2 = t2 & -t2
                taj = Ta[lsb2.bit_length() - 1]
                for k in range(n):
                    B[k] ^= taj[k]
                t2 ^= lsb2
            num += 1 << (n - rank_f2(B))
    return Fraction(num, N ** 3)


def run_part2_quartic_and_ternary_bridge() -> Dict[str, object]:
    print("\n=== [2] FULL-4-DEPTH QUARTIC (8/8, n=4) & TERNARY CUBIC DERIVATIVE SPECTRAL BRIDGE ===")
    n4 = 4
    N4 = 16
    q_recs: List[Dict[str, object]] = []
    for name, vals in build_8_canonical_quartics_n4():
        beta_exact = extract_ar_t4_p2(vals, n4)
        acc = Fraction(0)
        for h1 in range(N4):
            for h2 in range(N4):
                d0 = (vals[h1 ^ h2] - vals[h1] - vals[h2] + vals[0]) & 15
                q4 = []
                for x in range(N4):
                    d = ((vals[x ^ h1 ^ h2] - vals[x ^ h1] - vals[x ^ h2] + vals[x]) - d0) & 15
                    require((d & 3) == 0, "Delta^2 P - const not in (1/4)Z/Z")
                    q4.append(d >> 2)
                nz: List[int] = []
                for xi in range(N4):
                    re = im = 0
                    for x in range(N4):
                        sgn = -1 if ((xi & x).bit_count() & 1) else 1
                        v = q4[x]
                        if v == 0:
                            re += sgn
                        elif v == 1:
                            im += sgn
                        elif v == 2:
                            re -= sgn
                        else:
                            im -= sgn
                    m2 = re * re + im * im
                    if m2:
                        nz.append(m2)
                cnt = len(nz)
                require(cnt >= 1 and all(m2 == nz[0] for m2 in nz) and cnt * nz[0] == N4 * N4, "Flat Z[i] spectrum failed")
                acc += Fraction(1, cnt)
        rhs = acc * Fraction(1, N4 * N4)
        require(rhs == beta_exact, f"Quartic derivative bridge mismatch on {name}: {rhs} != {beta_exact}")
        q_recs.append({
            "name": name,
            "beta_T4": f"{beta_exact.numerator}/{beta_exact.denominator}",
            "derivatives_checked": N4 * N4,
            "bridge_exact": True,
        })
        print(f"  Quartic {name:11s} (n=4, 256 derivs): 2^(-a(T_P)) == E[A(Delta^2 P)^(-2)] == {beta_exact} [EXACT PASS]")

    # Ternary d=3, p=3 derivative spectral bridge on n=3 via exact Z[zeta_3] DFT
    n3 = 3
    N3 = 27
    vecs3 = [(i % 3, (i // 3) % 3, (i // 9) % 3) for i in range(N3)]

    def add3(a: int, b: int) -> int:
        va, vb = vecs3[a], vecs3[b]
        return ((va[0] + vb[0]) % 3) + 3 * ((va[1] + vb[1]) % 3) + 9 * ((va[2] + vb[2]) % 3)

    def rank_f3(mat: List[List[int]]) -> int:
        A = [[x % 3 for x in r] for r in mat]
        rk = 0
        for c in range(3):
            piv = -1
            for i in range(rk, 3):
                if A[i][c]:
                    piv = i
                    break
            if piv == -1:
                continue
            A[rk], A[piv] = A[piv], A[rk]
            if A[rk][c] == 2:
                A[rk] = [(2 * x) % 3 for x in A[rk]]
            for i in range(rk + 1, 3):
                f = A[i][c]
                if f:
                    A[i] = [(A[i][j] - f * A[rk][j]) % 3 for j in range(3)]
            rk += 1
        return rk

    ternary_cases = [
        ("p3_(1/9)|x|", [sum(vecs3[x]) % 9 for x in range(N3)]),
        ("p3_cl_x0x1x2", [(3 * vecs3[x][0] * vecs3[x][1] * vecs3[x][2]) % 9 for x in range(N3)]),
        ("p3_cyc_x2y", [(3 * (vecs3[x][0] ** 2 * vecs3[x][1] + vecs3[x][1] ** 2 * vecs3[x][2] + vecs3[x][2] ** 2 * vecs3[x][0])) % 9 for x in range(N3)]),
    ]
    t3_recs: List[Dict[str, object]] = []
    for tname, vals9 in ternary_cases:
        # Compute 3^{-a_3(T_P)} directly from Delta^3
        T3 = [[[0] * 3 for _ in range(3)] for _ in range(3)]
        e_idx = (1, 3, 9)
        for i in range(3):
            for j in range(3):
                for k in range(3):
                    # Delta_{ei} Delta_{ej} Delta_{ek} P(0) mod 9
                    d = (
                        vals9[add3(add3(e_idx[i], e_idx[j]), e_idx[k])]
                        - vals9[add3(e_idx[i], e_idx[j])]
                        - vals9[add3(e_idx[i], e_idx[k])]
                        - vals9[add3(e_idx[j], e_idx[k])]
                        + vals9[e_idx[i]] + vals9[e_idx[j]] + vals9[e_idx[k]] - vals9[0]
                    ) % 9
                    require(d % 3 == 0, "Bad ternary Delta^3")
                    T3[i][j][k] = d // 3
        num3 = 0
        for h in range(N3):
            hv = vecs3[h]
            B = [[(hv[0] * T3[0][r][c] + hv[1] * T3[1][r][c] + hv[2] * T3[2][r][c]) % 3 for c in range(3)] for r in range(3)]
            num3 += 3 ** (3 - rank_f3(B))
        beta3 = Fraction(num3, N3 * N3)

        # Exact Z[zeta_3] DFT on Delta_h P - const (takes values in {0, 3, 6} mod 9 -> {0, 1, 2} mod 3)
        acc3 = Fraction(0)
        for h in range(N3):
            d0 = (vals9[h] - vals9[0]) % 9
            q3 = []
            for x in range(N3):
                dv = ((vals9[add3(x, h)] - vals9[x]) - d0) % 9
                require(dv % 3 == 0, "Delta_h P - const not in (1/3)Z/Z")
                q3.append(dv // 3)
            nz3: List[int] = []
            for xi in range(N3):
                vx = vecs3[xi]
                c0 = c1 = c2 = 0
                for x in range(N3):
                    vx2 = vecs3[x]
                    ph = (q3[x] - (vx[0] * vx2[0] + vx[1] * vx2[1] + vx[2] * vx2[2])) % 3
                    if ph == 0:
                        c0 += 1
                    elif ph == 1:
                        c1 += 1
                    else:
                        c2 += 1
                # |c0 + c1 w + c2 w^2|^2 = c0^2 + c1^2 + c2^2 - c0*c1 - c1*c2 - c2*c0
                m2 = c0 * c0 + c1 * c1 + c2 * c2 - c0 * c1 - c1 * c2 - c2 * c0
                if m2:
                    nz3.append(m2)
            cnt3 = len(nz3)
            require(cnt3 >= 1 and all(m2 == nz3[0] for m2 in nz3) and cnt3 * nz3[0] == N3 * N3, "Flat Z[zeta_3] spectrum failed")
            acc3 += Fraction(1, cnt3)
        require(acc3 * Fraction(1, N3) == beta3, f"Ternary derivative bridge mismatch on {tname}")
        t3_recs.append({"name": tname, "beta_T3": f"{beta3.numerator}/{beta3.denominator}", "bridge_exact": True})
        print(f"  Ternary {tname:13s} (n=3, 27 derivs): 3^(-a_3(T_P)) == E_h[A(Delta_h P)^(-2)] == {beta3} [EXACT PASS]")

    return {
        "quartic_n4_cases": len(q_recs),
        "quartic_n4_records": q_recs,
        "ternary_n3_cases": len(t3_recs),
        "ternary_n3_records": t3_recs,
    }


# ============================================================================
# Part 3: Two Exact Separation Witnesses (t(y+Q_m)/2 & x.y + C(x))
# ============================================================================

def run_part3_separations() -> Dict[str, object]:
    print("\n=== [3] TWO EXACT SEPARATION WITNESSES: t(y+Q_m(x))/2 & x.y + C(x) ===")
    # Separation I: P_m(t, y, x) = (1/2) t (y + Q_m(x)) on n = 2m + 2 vars (Q_m = sum_{i=0}^{m-1} x_{2i} x_{2i+1})
    sep1: List[Dict[str, object]] = []
    for m in (1, 2, 3):
        n = 2 * m + 2
        N = 1 << n
        # bit 0 = t, bit 1 = y, bits 2..2m+1 = x
        psi = [0] * N
        for z in range(N):
            t = z & 1
            y = (z >> 1) & 1
            qm = 0
            for i in range(m):
                qm ^= ((z >> (2 + 2 * i)) & 1) & ((z >> (3 + 2 * i)) & 1)
            psi[z] = -1 if (t & (y ^ qm)) else 1
        w = fwht_int(psi)
        M_f = Fraction(max(abs(v) for v in w), N)
        A_f = Fraction(sum(abs(v) for v in w), N)
        delta_min = (N ** 3) * (A_f - 1)
        require(M_f == Fraction(1, 2), f"Sep I M(f_{m}) != 1/2: {M_f}")
        require(A_f == Fraction(1 + (1 << m)), f"Sep I A(f_{m}) != 1+2^m: {A_f}")
        require(delta_min == Fraction((N ** 3) * (1 << m)), "Sep I Delta_min mismatch")
        # Verify non-classical encoding Q'(t, y, x) = t/4 + (y + Q_m(x))/2 (mod 1) -> mod 4 in {0,1,2,3}:
        # Check map Q'(z) in {0,1,2,3} -> P_m(z) in {0,1} is well-defined directly on evaluated psi!
        pm_bits = [1 if v == -1 else 0 for v in psi]
        q_to_p: Dict[int, int] = {}
        for z in range(N):
            t = z & 1
            y = (z >> 1) & 1
            qm = 0
            for i in range(m):
                qm ^= ((z >> (2 + 2 * i)) & 1) & ((z >> (3 + 2 * i)) & 1)
            qprime = (t + 2 * (y ^ qm)) & 3
            pm_bit = pm_bits[z]
            if qprime in q_to_p:
                require(q_to_p[qprime] == pm_bit, "Q' encoding not well-defined")
            else:
                q_to_p[qprime] = pm_bit
        r3_val = 0 if len(set(q_to_p.values())) <= 1 else 1
        require(r3_val == 1, "Sep I single-factor R_3 != 1")
        # Extract top cubic tensor T_{P_m} edges directly from the evaluated phase pm_bits via Delta^3!
        pm_edges: List[Tuple[int, int, int]] = []
        for i in range(n):
            ei = 1 << i
            for j in range(i + 1, n):
                ej = 1 << j
                eij = ei | ej
                for k in range(j + 1, n):
                    ek = 1 << k
                    d3 = (
                        pm_bits[0] ^ pm_bits[ei] ^ pm_bits[ej] ^ pm_bits[ek]
                        ^ pm_bits[eij] ^ pm_bits[ei | ek] ^ pm_bits[ej | ek] ^ pm_bits[eij | ek]
                    )
                    if d3:
                        pm_edges.append((i, j, k))
        require(len(pm_edges) > 0, "Sep I extracted cubic tensor is identically zero")
        # On {t=0} (codim 1), every extracted edge vanishes iff 0 in e for all e in pm_edges -> qw_lin == 1, sr <= 3!
        require(all(0 in e for e in pm_edges), "Sep I extracted cubic tensor does not vanish on t=0")
        qw_lin_val = 1
        # Restrict the ACTUAL extracted pm_edges to coordinates {0, 2, 3} -> {0, 1, 2} and certify sr == 3!
        idx_map = {0: 0, 2: 1, 3: 2}
        sub_edges = [
            (idx_map[a], idx_map[b], idx_map[c])
            for (a, b, c) in pm_edges
            if a in idx_map and b in idx_map and c in idx_map
        ]
        det3_rks = alt_tensor_mode1_ranks(3, sub_edges)
        require(Fraction(sum(1 << (3 - r) for r in det3_rks), 64) == Fraction(11, 32), "det_3 restriction mismatch")
        # Direct exhaustive zero-box check on sub_edges: no codim-sum-2 box (U1, U2, U3) annihilates sub_edges -> sr >= 3!
        planes_f2_3 = [[u for u in range(8) if ((u & eq).bit_count() & 1) == 0] for eq in range(1, 8)]
        lines_f2_3 = [[0, v] for v in range(1, 8)]
        subs_by_c = {0: [list(range(8))], 1: planes_f2_3, 2: lines_f2_3}
        sub_set = set(sub_edges)

        def eval_sub3(u: int, v: int, w_: int) -> int:
            acc = 0
            for a, b, c in sub_set:
                for p, q_, r_ in ((a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)):
                    acc ^= ((u >> p) & 1) & ((v >> q_) & 1) & ((w_ >> r_) & 1)
            return acc

        for c1, c2, c3 in ((0, 0, 2), (0, 1, 1), (0, 2, 0), (1, 0, 1), (1, 1, 0), (2, 0, 0)):
            for U1 in subs_by_c[c1]:
                for U2 in subs_by_c[c2]:
                    for U3 in subs_by_c[c3]:
                        require(
                            any(eval_sub3(u, v, w_) for u in U1 for v in U2 for w_ in U3),
                            f"Sep I restricted cubic tensor vanished on codim {(c1, c2, c3)} zero box",
                        )
        sr_T_val = 3
        sep1.append({
            "m": m,
            "n": n,
            "M_f": f"{M_f.numerator}/{M_f.denominator}",
            "A_f": f"{A_f.numerator}/{A_f.denominator}",
            "delta_min": int(delta_min),
            "qw_lin": qw_lin_val,
            "sr_T": sr_T_val,
            "single_nonclassical_factor_R3": r3_val,
        })
        print(f"  Sep I  m={m} (n={n}): M(f)={M_f}, A(f)={A_f} = 1+2^{m}, Delta_min={int(delta_min)}, qw_lin={qw_lin_val}, SR={sr_T_val}, R_3={r3_val} [PASS]")

    # Separation II: f_C(x, y) = (-1)^{x . y + C(x)} on 2m vars (m = 3, 4), comparing C = 0 vs C = x_0 x_1 x_2
    sep2: List[Dict[str, object]] = []
    for m in (3, 4):
        n = 2 * m
        N = 1 << n
        mask_m = (1 << m) - 1
        results_pair = []
        for cname, c_edges in (("C_zero", []), ("C_x0x1x2", [(0, 1, 2)])):
            psi = [0] * N
            for z in range(N):
                x = z & mask_m
                y = (z >> m) & mask_m
                dot = (x & y).bit_count() & 1
                cx = 1 if (c_edges and ((x & 7) == 7)) else 0
                psi[z] = -1 if (dot ^ cx) else 1
            w = fwht_int(psi)
            # Every single Fourier coefficient MUST have |w[u]| == 2^m = N / 2^m!
            target_abs = 1 << m
            require(all(abs(v) == target_abs for v in w), f"Sep II flat magnitude failed for {cname}, m={m}")
            A_f = Fraction(sum(abs(v) for v in w), N)
            M_f = Fraction(max(abs(v) for v in w), N)
            require(A_f == Fraction(1 << m) and M_f == Fraction(1, 1 << m), "Sep II A/M mismatch")
            # Analytic rank of top cubic tensor T_C (quadratic x.y vanishes under Delta^3!)
            rks = alt_tensor_mode1_ranks(n, c_edges)
            beta_T = Fraction(sum(1 << (n - r) for r in rks), N * N)
            results_pair.append((cname, A_f, M_f, beta_T))

        require(results_pair[0][1] == results_pair[1][1] and results_pair[0][2] == results_pair[1][2], "Sep II spectrum mismatch")
        require(results_pair[0][3] == Fraction(1) and results_pair[1][3] == Fraction(11, 32), "Sep II beta_T mismatch")
        sep2.append({
            "m": m,
            "n": n,
            "common_A": f"{results_pair[0][1].numerator}/{results_pair[0][1].denominator}",
            "common_M": f"{results_pair[0][2].numerator}/{results_pair[0][2].denominator}",
            "beta_T_zero": "1/1",
            "beta_T_cubic": "11/32",
            "identical_fourier_magnitudes": True,
        })
        print(f"  Sep II m={m} (n={n}): identical flat |hat| = 1/{1<<m} (A={1<<m}, M=1/{1<<m}), beta(T_0)=1 vs beta(T_C)=11/32 [PASS]")

    return {"separation_I_t_y_plus_Qm": sep1, "separation_II_xy_plus_C": sep2}


def main() -> None:
    p1 = run_part1_binary_cubic_bridge()
    p2 = run_part2_quartic_and_ternary_bridge()
    p3 = run_part3_separations()

    fact6 = {
        "binary_cubic_collision_defect_bridge": p1,
        "quartic_and_ternary_derivative_bridge": p2,
        "separation_witnesses": p3,
    }
    print(f"\nFACT6_JSON: {json.dumps(fact6, sort_keys=True)}")
    print("VERIFY_WEYL_DEFECT_BRIDGE: PASS")


if __name__ == "__main__":
    main()
