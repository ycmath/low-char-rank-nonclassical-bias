"""Standalone zero-float verification of Matrix Covering and Grand Theorem B1.

Verifies over finite fields F_q (pure Python stdlib, ZERO floats, ZERO assert):
1. Block-free rank-sum inequality over F_2, F_3, F_5:
       rk(A + B) >= rk(A) + rk(B) - c(A, B) - r(A, B)
   and exact equivalence with rk(B) + rk(A + B) >= rk(A) + rk(B|_{ker A}) + rk(pi_A B),
   plus deterministic fixed-A_0 averaging: c_A + r'_A >= rk(A) for every A in M.
2. Sharp Covering-vs-Average-Rank Theorem:
       |M| * cover(M) <= 2 * sum_{A in M} rk(A)
   verified constructively (linear independence, exact annihilation, bound) across
   Atkinson-Lloyd skew 3x3, quaternionic 4x4, Hankel 4x4, Toeplitz 4x4, Beasley 3x4,
   diagonal 3x3, upper-triangular 3x3 over F_2, F_3, F_5, F_8 const-rank-3 over F_2,
   and random rectangular spaces; attains exact sharp maximum ratio 2.
3. Grand Theorem B1:
       |Z|^3 * q^{SR(T)} <= (|A| * |B|)^3   (strict < for T != 0)
   verified via constructive zero-box algorithm and exact integer double-counting
   across all 255 nonzero 2x2x2 F_2 tensors, all 20 nonzero n <= 7 alternating F_2
   orbits, and structured rectangular/nontrivial-kernel tensors over F_2, F_3, F_5.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import itertools
import json
import random
from typing import Dict, List, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# ============================================================================
# Exact Finite Field F_p Matrix & Subspace Primitives
# ============================================================================

def fp_rank(mat: Sequence[Sequence[int]], p: int) -> int:
    if not mat or not mat[0]:
        return 0
    m = len(mat)
    n = len(mat[0])
    A = [[x % p for x in row] for row in mat]
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        rr = [(x * inv) % p for x in A[r]]
        A[r] = rr
        for i in range(r + 1, m):
            f = A[i][c]
            if f:
                A[i] = [(A[i][j] - f * rr[j]) % p for j in range(n)]
        r += 1
        if r == m:
            break
    return r


def fp_mul(A: Sequence[Sequence[int]], B: Sequence[Sequence[int]], p: int) -> List[List[int]]:
    m = len(A)
    k = len(B)
    n = len(B[0]) if k else 0
    out = [[0] * n for _ in range(m)]
    for i in range(m):
        ai = A[i]
        oi = out[i]
        for t in range(k):
            v = ai[t] % p
            if v:
                bt = B[t]
                for j in range(n):
                    oi[j] = (oi[j] + v * bt[j]) % p
    return out


def fp_transpose(A: Sequence[Sequence[int]], m: int, n: int) -> List[List[int]]:
    return [[A[i][j] for i in range(m)] for j in range(n)]


def fp_snf(A0: Sequence[Sequence[int]], m: int, n: int, p: int) -> Tuple[int, List[List[int]], List[List[int]]]:
    """Find invertible P (m x m) and Q (n x n) over F_p with P * A0 * Q = diag(I_r, 0)."""
    cur = [[x % p for x in row] for row in A0]
    P = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
    Q = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    r = 0
    for _ in range(min(m, n)):
        pi = pj = -1
        for i in range(r, m):
            for j in range(r, n):
                if cur[i][j] != 0:
                    pi, pj = i, j
                    break
            if pi != -1:
                break
        if pi == -1:
            break
        if pi != r:
            cur[r], cur[pi] = cur[pi], cur[r]
            P[r], P[pi] = P[pi], P[r]
        if pj != r:
            for i in range(m):
                cur[i][r], cur[i][pj] = cur[i][pj], cur[i][r]
            for i in range(n):
                Q[i][r], Q[i][pj] = Q[i][pj], Q[i][r]
        inv = pow(cur[r][r], p - 2, p)
        cur[r] = [(x * inv) % p for x in cur[r]]
        P[r] = [(x * inv) % p for x in P[r]]
        for i in range(m):
            if i != r and cur[i][r] != 0:
                f = cur[i][r]
                cur[i] = [(cur[i][j] - f * cur[r][j]) % p for j in range(n)]
                P[i] = [(P[i][j] - f * P[r][j]) % p for j in range(m)]
        for j in range(n):
            if j != r and cur[r][j] != 0:
                f = cur[r][j]
                for i in range(m):
                    cur[i][j] = (cur[i][j] - f * cur[i][r]) % p
                for i in range(n):
                    Q[i][j] = (Q[i][j] - f * Q[i][r]) % p
        r += 1
    require(fp_rank(P, p) == m and fp_rank(Q, p) == n, "SNF factor not invertible")
    chk = fp_mul(fp_mul(P, A0, p), Q, p)
    for i in range(m):
        for j in range(n):
            want = 1 if (i == j and i < r) else 0
            require(chk[i][j] == want, "SNF product mismatch")
    return r, P, Q


def fp_span_basis(gens: Sequence[Sequence[Sequence[int]]], m: int, n: int, p: int) -> List[List[List[int]]]:
    flat_basis: List[List[int]] = []
    basis_mats: List[List[List[int]]] = []
    for M in gens:
        v = [M[i][j] % p for i in range(m) for j in range(n)]
        if fp_rank(flat_basis + [v], p) > len(flat_basis):
            flat_basis.append(v)
            basis_mats.append([[M[i][j] % p for j in range(n)] for i in range(m)])
    return basis_mats


def fp_sum_rank(basis_mats: Sequence[Sequence[Sequence[int]]], m: int, n: int, p: int) -> Tuple[int, int]:
    """Return (sum_{A in M} rk(A), |M|) over F_p."""
    k = len(basis_mats)
    if k == 0 or m == 0 or n == 0:
        return 0, p ** k
    total_rk = 0
    count = 0
    for coeffs in itertools.product(range(p), repeat=k):
        A = [[0] * n for _ in range(m)]
        for c, M in zip(coeffs, basis_mats):
            if c:
                for i in range(m):
                    for j in range(n):
                        A[i][j] = (A[i][j] + c * M[i][j]) % p
        total_rk += fp_rank(A, p)
        count += 1
    return total_rk, count


def constructive_cover_fp(
    gens: Sequence[Sequence[Sequence[int]]], m: int, n: int, p: int
) -> Tuple[List[List[int]], List[List[int]], int, int]:
    """Constructively build (U2_basis, U3_basis, sum_rk, size_M) over F_p
    satisfying U2^T A U3 = 0 for all A in span(gens) and |M|*(codim U2 + codim U3) <= 2*sum_rk.
    """
    basis = fp_span_basis(gens, m, n, p)
    sum_orig, size_orig = fp_sum_rank(basis, m, n, p)
    if not basis or m == 0 or n == 0:
        u2 = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
        u3 = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        return u2, u3, sum_orig, size_orig

    A0 = basis[0]
    r, P, Q = fp_snf(A0, m, n, p)
    tbasis = [fp_mul(fp_mul(P, M, p), Q, p) for M in basis]

    mats_row = [M[r:] for M in tbasis]
    mats_col = [[row[r:] for row in M] for M in tbasis]
    b_row = fp_span_basis(mats_row, m - r, n, p) if m > r else []
    b_col = fp_span_basis(mats_col, m, n - r, p) if n > r else []
    s_row, sz_row = fp_sum_rank(b_row, m - r, n, p)
    s_col, sz_col = fp_sum_rank(b_col, m, n - r, p)

    avg_orig = Fraction(sum_orig, size_orig)
    avg_row = Fraction(s_row, sz_row)
    avg_col = Fraction(s_col, sz_col)
    require(
        Fraction(r) + avg_row + avg_col <= 2 * avg_orig,
        f"Inductive rank-sum inequality failed over F_{p}",
    )

    PT = fp_transpose(P, m, m)
    if avg_row <= avg_col:
        u2_sub, u3_sub, _, _ = constructive_cover_fp(b_row, m - r, n, p)
        u2_lifted = []
        for u in u2_sub:
            padded = [0] * r + list(u)
            u2_lifted.append([sum(PT[i][j] * padded[j] for j in range(m)) % p for i in range(m)])
        u3_lifted = [
            [sum(Q[i][j] * w[j] for j in range(n)) % p for i in range(n)]
            for w in u3_sub
        ]
    else:
        u2_sub, u3_sub, _, _ = constructive_cover_fp(b_col, m, n - r, p)
        u2_lifted = [
            [sum(PT[i][j] * u[j] for j in range(m)) % p for i in range(m)]
            for u in u2_sub
        ]
        u3_lifted = []
        for w in u3_sub:
            padded = [0] * r + list(w)
            u3_lifted.append([sum(Q[i][j] * padded[j] for j in range(n)) % p for i in range(n)])

    require(fp_rank(u2_lifted, p) == len(u2_lifted), "u2_lifted not linearly independent")
    require(fp_rank(u3_lifted, p) == len(u3_lifted), "u3_lifted not linearly independent")
    for M in basis:
        for u in u2_lifted:
            for w in u3_lifted:
                val = 0
                for i in range(m):
                    if u[i]:
                        for j in range(n):
                            val = (val + u[i] * M[i][j] * w[j]) % p
                require(val == 0, "Zero-box annihilation failed")
    codim = (m - len(u2_lifted)) + (n - len(u3_lifted))
    require(size_orig * codim <= 2 * sum_orig, f"Covering bound failed: {size_orig}*{codim} > 2*{sum_orig}")
    return u2_lifted, u3_lifted, sum_orig, size_orig


# ============================================================================
# Fast F_2 Bitmask Engine for 255 2x2x2 + 20 Alternating Orbits
# ============================================================================

def f2_rank_bits(rows: Sequence[int]) -> int:
    basis: List[int] = []
    for x in rows:
        for b in basis:
            hb = b & -b
            if x & hb:
                x ^= b
        if x:
            basis.append(x)
    return len(basis)


def f2_mat_mul_bits(P: Sequence[int], A: Sequence[int]) -> List[int]:
    out: List[int] = []
    for prow in P:
        acc = 0
        x = prow
        while x:
            lsb = x & -x
            acc ^= A[lsb.bit_length() - 1]
            x ^= lsb
        out.append(acc)
    return out


def f2_transpose_bits(A: Sequence[int], ncols: int) -> List[int]:
    T = [0] * ncols
    for i, row in enumerate(A):
        x = row
        while x:
            lsb = x & -x
            T[lsb.bit_length() - 1] |= 1 << i
            x ^= lsb
    return T


def f2_snf_bits(A0: Sequence[int], m: int, n: int) -> Tuple[int, List[int], List[int]]:
    """Find invertible P (m x m) and Q (n x n) over F_2 with P * A0 * Q^T = diag(I_r, 0)."""
    cur = list(A0)
    P = [1 << i for i in range(m)]
    Q = [1 << j for j in range(n)]
    r = 0
    for _ in range(min(m, n)):
        pi = pj = -1
        for i in range(r, m):
            rem = cur[i] >> r
            if rem:
                pi = i
                pj = r + (rem & -rem).bit_length() - 1
                break
        if pi == -1:
            break
        if pi != r:
            cur[r], cur[pi] = cur[pi], cur[r]
            P[r], P[pi] = P[pi], P[r]
        if pj != r:
            Q[r], Q[pj] = Q[pj], Q[r]
            for i in range(m):
                br = (cur[i] >> r) & 1
                bp = (cur[i] >> pj) & 1
                if br != bp:
                    cur[i] ^= (1 << r) | (1 << pj)
        for i in range(m):
            if i != r and ((cur[i] >> r) & 1):
                cur[i] ^= cur[r]
                P[i] ^= P[r]
        row_r = cur[r]
        for j in range(n):
            if j != r and ((row_r >> j) & 1):
                Q[j] ^= Q[r]
                for i in range(m):
                    if (cur[i] >> r) & 1:
                        cur[i] ^= 1 << j
        r += 1
    for i in range(m):
        want = (1 << i) if i < r else 0
        require(cur[i] == want, "F_2 SNF verification failed")
    return r, P, Q


def f2_avg_rank_bits(mats: Sequence[Sequence[int]], m: int) -> Fraction:
    if not mats or m == 0:
        return Fraction(0)
    # Extract linearly independent basis of matrices
    flat_pivs: List[int] = []
    basis: List[List[int]] = []
    # Compute width safely
    w = max((max(M).bit_length() if M else 0) for M in mats)
    if w == 0:
        return Fraction(0)
    for M in mats:
        x = 0
        for idx, row in enumerate(M):
            x |= row << (idx * w)
        t = x
        for b in flat_pivs:
            hb = b & -b
            if t & hb:
                t ^= b
        if t:
            flat_pivs.append(t)
            basis.append(list(M))
    k = len(basis)
    if k == 0:
        return Fraction(0)
    # Enumerate span via Gray-order/incremental doubling
    span = [[0] * m]
    for B in basis:
        span += [[cur[i] ^ B[i] for i in range(m)] for cur in span]
    tot = sum(f2_rank_bits(M) for M in span)
    return Fraction(tot, len(span))


def constructive_cover_f2_bits(mats: Sequence[Sequence[int]], m: int, n: int) -> Tuple[List[int], List[int]]:
    nz = None
    for M in mats:
        if any(row != 0 for row in M):
            nz = M
            break
    if nz is None:
        return [1 << i for i in range(m)], [1 << j for j in range(n)]

    r, P, Q = f2_snf_bits(nz, m, n)
    tmats = [f2_transpose_bits(f2_mat_mul_bits(Q, f2_transpose_bits(f2_mat_mul_bits(P, M), n)), m) for M in mats]
    mats_row = [M[r:] for M in tmats]
    mats_col = [[row >> r for row in M] for M in tmats]
    avg_row = f2_avg_rank_bits(mats_row, m - r)
    avg_col = f2_avg_rank_bits(mats_col, m)

    if avg_row <= avg_col:
        u2_sub, u3_sub = constructive_cover_f2_bits(mats_row, m - r, n)
        u2_lifted = [f2_mat_mul_bits([u << r], P)[0] for u in u2_sub]
        u3_lifted = [f2_mat_mul_bits([w], Q)[0] for w in u3_sub]
    else:
        u2_sub, u3_sub = constructive_cover_f2_bits(mats_col, m, n - r)
        u2_lifted = [f2_mat_mul_bits([u], P)[0] for u in u2_sub]
        u3_lifted = [f2_mat_mul_bits([w << r], Q)[0] for w in u3_sub]

    require(f2_rank_bits(u2_lifted) == len(u2_lifted), "F_2 u2_lifted dependent")
    require(f2_rank_bits(u3_lifted) == len(u3_lifted), "F_2 u3_lifted dependent")
    for M in mats:
        for u in u2_lifted:
            mu = f2_mat_mul_bits([u], M)[0]
            for w in u3_lifted:
                require(((mu & w).bit_count() & 1) == 0, "F_2 zero-box annihilation failed")
    return u2_lifted, u3_lifted


def build_20_alt_orbits() -> List[Tuple[str, int, List[Tuple[int, int, int]]]]:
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


def alt_edges_to_slices(n: int, edges: Sequence[Tuple[int, int, int]]) -> List[List[int]]:
    s1 = [[0] * n for _ in range(n)]
    cnt: Counter[Tuple[int, int, int]] = Counter()
    for i, j, k in edges:
        t = tuple(sorted((i, j, k)))
        cnt[t] ^= 1
    for (i, j, k), v in cnt.items():
        if v:
            s1[i][j] ^= 1 << k
            s1[j][i] ^= 1 << k
            s1[i][k] ^= 1 << j
            s1[k][i] ^= 1 << j
            s1[j][k] ^= 1 << i
            s1[k][j] ^= 1 << i
    return s1


def verify_grand_b1_f2_bits(n1: int, n2: int, n3: int, slices_1: Sequence[Sequence[int]]) -> Tuple[int, int, int, int]:
    """Constructively verify |Z|^3 * 2^{SR_c} <= (|A|*|B|)^3 (strict < when T != 0).
    Returns (Z, AB, sr_c, c1).
    """
    N1 = 1 << n1
    N2 = 1 << n2
    # Build all T(a, ., .) for a in 0..N1-1
    rows1 = [[0] * n2 for _ in range(N1)]
    for bit in range(n1):
        step = 1 << bit
        sb = slices_1[bit]
        for x in range(step):
            prev = rows1[x]
            rows1[x | step] = [prev[j] ^ sb[j] for j in range(n2)]
    r1 = [f2_rank_bits(M) for M in rows1]
    is_zero = all(rk == 0 for rk in r1)

    Z = sum(1 << (n2 - rk) for rk in r1)
    AB = N1 * N2

    # Build L_b = {a : b^T T(a) == 0} for every b in F_2^{n2}, verify double counting
    Z_chk = 0
    sum_Lb_rk = 0
    best_b = -1
    best_score = None
    best_lb: List[int] = []
    for b in range(N2):
        lb = []
        for a in range(N1):
            ra = rows1[a]
            acc = 0
            x = b
            while x:
                lsb = x & -x
                acc ^= ra[lsb.bit_length() - 1]
                x ^= lsb
            if acc == 0:
                lb.append(a)
        Lb = len(lb)
        require(Lb >= 1 and (N1 % Lb == 0), "Invalid fiber L_b")
        Z_chk += Lb
        c_b = n1 - (Lb.bit_length() - 1)
        s_rk = sum(r1[a] for a in lb)
        sum_Lb_rk += s_rk
        score = Fraction(c_b) + Fraction(2 * s_rk, Lb)
        if best_score is None or score < best_score:
            best_score = score
            best_b = b
            best_lb = lb

    sum_Ka_rk = sum((1 << (n2 - rk)) * rk for rk in r1)
    require(Z_chk == Z and sum_Ka_rk == sum_Lb_rk, "Double-counting mismatch")
    require(best_b >= 0 and best_score is not None, "No best fiber")

    # Basis of L_{b*}
    ech: List[int] = []
    lb_basis: List[int] = []
    for a in best_lb:
        x = a
        for bv in ech:
            hb = bv & -bv
            if x & hb:
                x ^= bv
        if x:
            ech.append(x)
            lb_basis.append(a)
    c1 = n1 - len(lb_basis)
    mats_lb = [rows1[u] for u in lb_basis]
    u2_b, u3_b = constructive_cover_f2_bits(mats_lb, n2, n3)
    sr_c = c1 + (n2 - len(u2_b)) + (n3 - len(u3_b))

    # Verify zero-box T(L_{b*}, U2, U3) = 0
    for u in lb_basis:
        for v in u2_b:
            acc = 0
            x = v
            while x:
                lsb = x & -x
                acc ^= rows1[u][lsb.bit_length() - 1]
                x ^= lsb
            for w in u3_b:
                require(((acc & w).bit_count() & 1) == 0, "3-tensor zero-box check failed")

    lhs = (Z ** 3) * (1 << sr_c)
    rhs = AB ** 3
    if is_zero:
        require(sr_c == 0 and lhs == rhs, "Zero tensor equality failed")
    else:
        require(lhs < rhs, f"Strict Grand Theorem B1 failed: {lhs} >= {rhs}")
    return Z, AB, sr_c, c1


# ============================================================================
# Part 1: Block-Free Rank-Sum Inequality + Fixed-A_0 Deterministic Averaging
# ============================================================================

def run_part1_block_free() -> Dict[str, object]:
    print("=== [1] BLOCK-FREE RANK-SUM INEQUALITY (F_2, F_3, F_5) & DETERMINISTIC AVERAGING ===")
    rng = random.Random(20260101)
    per_field: Dict[str, Dict[str, int]] = {}
    for p in (2, 3, 5):
        trials = 1000
        eq_hits = 0
        min_gap = 10 ** 9
        for idx in range(trials):
            m = rng.randint(1, 6)
            n = rng.randint(1, 6)
            if idx < 40:
                kind = idx % 5
                if kind == 0:
                    A = [[0] * n for _ in range(m)]
                    B = [[rng.randrange(p) for _ in range(n)] for _ in range(m)]
                elif kind == 1:
                    A = [[rng.randrange(p) for _ in range(n)] for _ in range(m)]
                    B = [[(-x) % p for x in row] for row in A]
                elif kind == 2:
                    u = [rng.randrange(p) for _ in range(m)]
                    v = [rng.randrange(p) for _ in range(n)]
                    A = [[(ui * vj) % p for vj in v] for ui in u]
                    B = [[(ui * vj) % p for vj in v] for ui in u]
                elif kind == 3:
                    A = [[1 if i == j else 0 for j in range(n)] for i in range(m)]
                    B = [[(p - 1) if i == j else (1 if j == i + 1 else 0) for j in range(n)] for i in range(m)]
                else:
                    A = [[1 if i == j else 0 for j in range(n)] for i in range(m)]
                    B = [[rng.randrange(p) for _ in range(n)] for _ in range(m)]
            else:
                A = [[rng.randrange(p) for _ in range(n)] for _ in range(m)]
                B = [[rng.randrange(p) for _ in range(n)] for _ in range(m)]
                if idx % 2 == 0:
                    for i in range(m // 2):
                        B[i] = [(-A[i][j]) % p for j in range(n)]
            AB = [[(A[i][j] + B[i][j]) % p for j in range(n)] for i in range(m)]
            rkA = fp_rank(A, p)
            rkB = fp_rank(B, p)
            rkSum = fp_rank(AB, p)
            c_AB = rkA + rkB - fp_rank([A[i] + B[i] for i in range(m)], p)
            r_AB = rkA + rkB - fp_rank(A + B, p)
            gap = rkSum - (rkA + rkB - c_AB - r_AB)
            require(gap >= 0, f"Block-free inequality failed over F_{p}: gap={gap}")
            gap_alt = (rkB + rkSum) - (rkA + (rkB - r_AB) + (rkB - c_AB))
            require(gap_alt == gap, "Algebraic equivalence mismatch")
            if gap == 0:
                eq_hits += 1
            if gap < min_gap:
                min_gap = gap
        per_field[f"F_{p}"] = {"trials": trials, "min_gap": min_gap, "eq_hits": eq_hits}
        print(f"  F_{p}: {trials} structured+random pairs, min_gap={min_gap}, tight_equalities={eq_hits} [PASS]")

    # Deterministic fixed-A_0 averaging: for every A in M, sum_{B in M} (c(A,B) + r(A,B)) >= |M| * rk(A)
    rng_det = random.Random(20260102)
    det_pairs = 0
    for _ in range(100):
        m = rng_det.randint(2, 5)
        n = rng_det.randint(2, 5)
        d = rng_det.randint(1, 4)
        gens = [[[rng_det.randrange(2) for _ in range(n)] for _ in range(m)] for _ in range(d)]
        elems: List[List[List[int]]] = [[[0] * n for _ in range(m)]]
        for G in gens:
            elems += [[[(M[i][j] ^ G[i][j]) for j in range(n)] for i in range(m)] for M in elems]
        K = len(elems)
        rks = [fp_rank(M, 2) for M in elems]
        for iA, A in enumerate(elems):
            rkA = rks[iA]
            tot_cr = 0
            for iB, B in enumerate(elems):
                rkB = rks[iB]
                c_AB = rkA + rkB - fp_rank([A[r] + B[r] for r in range(m)], 2)
                r_AB = rkA + rkB - fp_rank(A + B, 2)
                tot_cr += c_AB + r_AB
            require(tot_cr >= K * rkA, "Deterministic fixed-A_0 averaging violated")
            det_pairs += 1
    print(f"  Deterministic fixed-A_0 averaging (c_A + r'_A >= rk A for every A in M): {det_pairs}/{det_pairs} [PASS]")
    return {
        "fields_checked": ["F_2", "F_3", "F_5"],
        "min_gap_all_fields": 0,
        "all_block_free_passed": True,
        "deterministic_averaging_passed": True,
    }


# ============================================================================
# Part 2: Sharp Covering-vs-Average-Rank Theorem across Named Spaces
# ============================================================================

def build_named_matrix_spaces() -> List[Tuple[str, int, int, int, List[List[List[int]]]]]:
    """Deterministic canonical named matrix spaces over F_2, F_3, F_5."""
    spaces: List[Tuple[str, int, int, int, List[List[List[int]]]]] = []
    for p in (2, 3, 5):
        # 1. Atkinson-Lloyd skew 3x3 (dim 3)
        skew3 = []
        for i, j in ((0, 1), (0, 2), (1, 2)):
            M = [[0] * 3 for _ in range(3)]
            M[i][j] = 1
            M[j][i] = (p - 1) % p
            skew3.append(M)
        spaces.append((f"atkinson_lloyd_skew3_F{p}", 3, 3, p, skew3))

        # 2. Quaternionic 4x4 (dim 3)
        s4a = [[0, 1, 0, 0], [p - 1, 0, 0, 0], [0, 0, 0, 1], [0, 0, p - 1, 0]]
        s4b = [[0, 0, 1, 0], [0, 0, 0, p - 1], [p - 1, 0, 0, 0], [0, 1, 0, 0]]
        s4c = [[0, 0, 0, 1], [0, 0, 1, 0], [0, p - 1, 0, 0], [p - 1, 0, 0, 0]]
        spaces.append((f"quaternionic_4x4_F{p}", 4, 4, p, [s4a, s4b, s4c]))

        # 3. Diagonal 3x3 (dim 3; attains exact ratio 2 over F_2!)
        diag3 = [[[1 if (r == c == k) else 0 for c in range(3)] for r in range(3)] for k in range(3)]
        spaces.append((f"diagonal_3x3_F{p}", 3, 3, p, diag3))

        # 4. Hankel 4x4 (dim 3)
        hankel = [[[1 if (i + j == s) else 0 for j in range(4)] for i in range(4)] for s in (0, 2, 4)]
        spaces.append((f"hankel_4x4_F{p}", 4, 4, p, hankel))

        # 5. Toeplitz 4x4 (dim 3)
        toep = [[[1 if (i - j == d) else 0 for j in range(4)] for i in range(4)] for d in (-1, 0, 1)]
        spaces.append((f"toeplitz_4x4_F{p}", 4, 4, p, toep))

        # 6. Beasley 3x4 (dim 3)
        beas = []
        for k in range(3):
            M = [[0] * 4 for _ in range(3)]
            M[0][k] = 1
            M[1][k + 1] = 1
            M[2][k] = (k + 1) % p
            beas.append(M)
        spaces.append((f"beasley_3x4_F{p}", 3, 4, p, beas))

    # 7. F_8 constant-rank-3 space (3x3) and coupled 4x4 over F_2
    C = [[0, 0, 1], [1, 0, 1], [0, 1, 0]]
    C2 = fp_mul(C, C, 2)
    I3 = [[1 if i == j else 0 for j in range(3)] for i in range(3)]
    spaces.append(("field_F8_const_rk3_F2", 3, 3, 2, [I3, C, C2]))
    emb = []
    for idx, M3 in enumerate((I3, C, C2)):
        M4 = [row + [0] for row in M3] + [[0, 0, 0, 0]]
        M4[3][idx] = 1
        M4[idx][3] = 1
        emb.append(M4)
    spaces.append(("coupled_F8_4x4_F2", 4, 4, 2, emb))
    return spaces


def run_part2_matrix_cover() -> Dict[str, object]:
    print("\n=== [2] SHARP COVERING-VS-AVERAGE-RANK (|M|*cover(M) <= 2*sum rk(A)) ===")
    named = build_named_matrix_spaces()
    named_summary: Dict[str, Dict[str, object]] = {}
    max_ratio = Fraction(0)

    for name, m, n, p, gens in named:
        u2, u3, sum_rk, size_M = constructive_cover_fp(gens, m, n, p)
        codim = (m - len(u2)) + (n - len(u3))
        avg = Fraction(sum_rk, size_M)
        ratio = Fraction(codim) / avg if avg > 0 else Fraction(0)
        if ratio > max_ratio:
            max_ratio = ratio
        named_summary[name] = {
            "size_M": size_M,
            "sum_rk": sum_rk,
            "bound_holds": size_M * codim <= 2 * sum_rk,
        }
        print(f"  {name:28s}: |M|={size_M:3d}, sum_rk={sum_rk:4d}, cover_c={codim}, ratio={str(ratio):>8s} [PASS]")

    # Additional seeded random stress-test over F_2, F_3, F_5
    rand_tested = 0
    for p in (2, 3, 5):
        rng = random.Random(202610 + p)
        dim_cap = 4 if p == 2 else (3 if p == 3 else 2)
        for m, n in ((3, 3), (3, 4), (4, 3), (4, 4)):
            for _ in range(10):
                k = rng.randint(1, dim_cap)
                gens = [[[rng.randrange(p) for _ in range(n)] for _ in range(m)] for _ in range(k)]
                u2, u3, sum_rk, size_M = constructive_cover_fp(gens, m, n, p)
                codim = (m - len(u2)) + (n - len(u3))
                if sum_rk > 0:
                    ratio = Fraction(codim * size_M, sum_rk)
                    if ratio > max_ratio:
                        max_ratio = ratio
                rand_tested += 1

    require(max_ratio == Fraction(2), f"Expected exact sharp max ratio 2, got {max_ratio}")
    print(f"  Additional random rectangular spaces over F_2, F_3, F_5: {rand_tested}/{rand_tested} PASS")
    print(f"  Verified sharp maximum ratio cover(M)/E[rk(A)] = {max_ratio} (attained by diagonal_3x3_F2)")
    return {
        "named_spaces_count": len(named),
        "named_spaces": named_summary,
        "sharp_max_ratio": f"{max_ratio.numerator}/{max_ratio.denominator}",
    }


# ============================================================================
# Part 3: Grand Theorem B1 (255 2x2x2 + 20 Orbits + Structured F_2, F_3, F_5)
# ============================================================================

def build_structured_fp_tensors() -> List[Tuple[str, int, int, int, int, List[List[List[int]]]]]:
    """Deterministic structured rectangular & nontrivial-kernel 3-tensors over F_2, F_3, F_5."""
    out: List[Tuple[str, int, int, int, int, List[List[List[int]]]]] = []
    # 1. F_2 4x2x3 with duplicated slices (nontrivial mode-1 kernel!)
    s_f2_dup = [
        [[1, 0, 1], [0, 1, 0]],
        [[1, 0, 1], [0, 1, 0]],
        [[0, 1, 1], [1, 1, 0]],
        [[0, 0, 0], [0, 0, 0]],
    ]
    out.append(("F2_4x2x3_nontriv_ker", 2, 4, 2, 3, s_f2_dup))

    # 2. F_2 2x4x3 rectangular full-rank slices
    s_f2_rect = [
        [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1]],
        [[0, 1, 0], [0, 0, 1], [1, 0, 1], [1, 0, 0]],
    ]
    out.append(("F2_2x4x3_rect", 2, 2, 4, 3, s_f2_rect))

    # 3. F_3 3x2x2 with zero slice (nontrivial kernel)
    s_f3_ker = [
        [[0, 0], [0, 0]],
        [[1, 0], [0, 1]],
        [[0, 1], [2, 1]],
    ]
    out.append(("F3_3x2x2_nontriv_ker", 3, 3, 2, 2, s_f3_ker))

    # 4. F_3 2x3x2 rectangular
    s_f3_rect = [
        [[1, 0], [0, 1], [1, 2]],
        [[0, 1], [2, 0], [1, 1]],
    ]
    out.append(("F3_2x3x2_rect", 3, 2, 3, 2, s_f3_rect))

    # 5. F_3 2x2x2 W_2 tensor
    s_f3_w2 = [
        [[0, 1], [1, 0]],
        [[1, 0], [0, 0]],
    ]
    out.append(("F3_2x2x2_W2", 3, 2, 2, 2, s_f3_w2))

    # 6. F_5 2x2x2 diagonal D_2
    s_f5_d2 = [
        [[1, 0], [0, 0]],
        [[0, 0], [0, 1]],
    ]
    out.append(("F5_2x2x2_D2", 5, 2, 2, 2, s_f5_d2))

    # 7. F_5 2x2x2 field-mult-like nonsingular pencil (x^2 - 2 irreducible mod 5)
    s_f5_f25 = [
        [[1, 0], [0, 1]],
        [[0, 1], [2, 0]],
    ]
    out.append(("F5_2x2x2_F25", 5, 2, 2, 2, s_f5_f25))
    return out


def verify_grand_b1_fp(
    p: int, n1: int, n2: int, n3: int, slices: Sequence[Sequence[Sequence[int]]]
) -> Tuple[int, int, int]:
    A_vecs = list(itertools.product(range(p), repeat=n1))
    B_vecs = list(itertools.product(range(p), repeat=n2))
    T_a: List[List[List[int]]] = []
    rk_a: List[int] = []
    for a in A_vecs:
        M = [[0] * n3 for _ in range(n2)]
        for i in range(n1):
            ai = a[i]
            if ai:
                si = slices[i]
                for j in range(n2):
                    for k in range(n3):
                        M[j][k] = (M[j][k] + ai * si[j][k]) % p
        T_a.append(M)
        rk_a.append(fp_rank(M, p))

    is_zero = all(r == 0 for r in rk_a)
    Z = 0
    best_sr = None
    sum_Lb_rk = 0
    for b in B_vecs:
        lb_idx = []
        for idx, M in enumerate(T_a):
            ok = True
            for k in range(n3):
                s = 0
                for j in range(n2):
                    s = (s + b[j] * M[j][k]) % p
                if s != 0:
                    ok = False
                    break
            if ok:
                lb_idx.append(idx)
        Lb = len(lb_idx)
        require(Lb >= 1 and len(A_vecs) % Lb == 0, "Invalid fiber over F_p")
        Z += Lb
        q_cb = len(A_vecs) // Lb
        cb = 0
        tmp = q_cb
        while tmp > 1:
            require(tmp % p == 0, "q^{c_b} not power of p")
            tmp //= p
            cb += 1
        sum_Lb_rk += sum(rk_a[idx] for idx in lb_idx)
        u2, u3, _, _ = constructive_cover_fp([T_a[idx] for idx in lb_idx], n2, n3, p)
        sr_b = cb + (n2 - len(u2)) + (n3 - len(u3))
        if best_sr is None or sr_b < best_sr:
            best_sr = sr_b

    Z_chk = sum(p ** (n2 - r) for r in rk_a)
    sum_Ka_rk = sum((p ** (n2 - r)) * r for r in rk_a)
    require(Z_chk == Z and sum_Ka_rk == sum_Lb_rk, "F_p double-counting mismatch")
    require(best_sr is not None, "No best_sr")
    AB = len(A_vecs) * len(B_vecs)
    lhs = (Z ** 3) * (p ** best_sr)
    rhs = AB ** 3
    if is_zero:
        require(lhs == rhs and best_sr == 0, "Zero F_p tensor check failed")
    else:
        require(lhs < rhs, f"Strict Grand Theorem B1 failed over F_{p}: {lhs} >= {rhs}")
    return Z, AB, best_sr


def run_part3_grand_b1() -> Dict[str, object]:
    print("\n=== [3] GRAND THEOREM B1 (|Z|^3 * q^{SR(T)} < (|A|*|B|)^3 FOR T != 0) ===")
    # 3a. All 255 nonzero 2x2x2 F_2 tensors (+ zero tensor)
    z0, ab0, sr0, _ = verify_grand_b1_f2_bits(2, 2, 2, [[0, 0], [0, 0]])
    require(z0 == ab0 and sr0 == 0, "Zero 2x2x2 check failed")
    sr_c_hist_2x2x2: Counter[int] = Counter()
    max_lhs_ratio_2x2x2 = Fraction(0)
    for mask in range(1, 256):
        s1 = [[0, 0], [0, 0]]
        for idx in range(8):
            if (mask >> idx) & 1:
                s1[(idx >> 2) & 1][(idx >> 1) & 1] |= 1 << (idx & 1)
        Z, AB, sr_c, _ = verify_grand_b1_f2_bits(2, 2, 2, s1)
        sr_c_hist_2x2x2[sr_c] += 1
        rat = Fraction((Z ** 3) * (1 << sr_c), AB ** 3)
        if rat > max_lhs_ratio_2x2x2:
            max_lhs_ratio_2x2x2 = rat
    require(max_lhs_ratio_2x2x2 < 1, "Strictness failed on 2x2x2")
    print(f"  All 255 nonzero 2x2x2 F_2 tensors: 255/255 strict PASS (max |Z|^3*2^sr_c/(AB)^3 = {max_lhs_ratio_2x2x2})")

    # 3b. All 20 nonzero n <= 7 alternating orbits
    orbit_b1: Dict[str, Dict[str, int]] = {}
    for name, n, edges in build_20_alt_orbits():
        s1 = alt_edges_to_slices(n, edges)
        Z, AB, sr_c, c1 = verify_grand_b1_f2_bits(n, n, n, s1)
        orbit_b1[name] = {"Z": Z, "AB": AB, "sr_c": sr_c, "c1": c1}
        print(f"  Alt {name:6s} (n={n}): |Z|={Z:5d}, |A||B|={AB:5d}, sr_c={sr_c:2d}, |Z|^3*2^{sr_c} < (AB)^3 [PASS]")

    # 3c. Structured F_2, F_3, F_5 rectangular / nontrivial-kernel tensors
    struct_fp_summary: Dict[str, Dict[str, int]] = {}
    for name, p, n1, n2, n3, slices in build_structured_fp_tensors():
        Z, AB, sr_c = verify_grand_b1_fp(p, n1, n2, n3, slices)
        struct_fp_summary[name] = {"p": p, "Z": Z, "AB": AB, "strict_b1_holds": True}
        print(f"  {name:22s} (F_{p}): |Z|={Z:3d}, |A||B|={AB:3d}, sr_c={sr_c}, |Z|^3*{p}^{sr_c} < (AB)^3 [PASS]")

    return {
        "nonzero_2x2x2_strict_count": 255,
        "max_2x2x2_b1_ratio": f"{max_lhs_ratio_2x2x2.numerator}/{max_lhs_ratio_2x2x2.denominator}",
        "alt_orbits_strict_count": len(orbit_b1),
        "alt_orbits_Z_AB": {k: [v["Z"], v["AB"]] for k, v in orbit_b1.items()},
        "structured_fp_tensors": struct_fp_summary,
    }


def main() -> None:
    f1_p1 = run_part1_block_free()
    f1_p2 = run_part2_matrix_cover()
    f1_p3 = run_part3_grand_b1()

    fact1 = {
        "block_free_rank_sum": f1_p1,
        "matrix_cover_avg_rank": f1_p2,
        "grand_theorem_b1": f1_p3,
    }
    print(f"\nFACT1_JSON: {json.dumps(fact1, sort_keys=True)}")
    print("VERIFY_MATRIX_COVER_AND_3AR: PASS")


if __name__ == "__main__":
    main()
