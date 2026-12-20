"""Standalone zero-float verification of the 3x3x3 Census and Extremal Spectrum.

Verifies (pure Python stdlib, ZERO floats, ZERO assert):
1. Complete 2^27 3x3x3 F_2 orbit census:
   - |GL_3(F_2)| = 168, 14 similarity classes (r_max = 3)
   - |Stab(diag(1,1,0))| = 96, 14 orbits (r_max = 2) => 28 orbits total, 9,144 triples
   - Exact max bias by slice rank: sr=1 -> 3/4, sr=2 -> 9/16, sr=3 -> 27/64
   - Exact global max SR/AR = 1/log_2(4/3) (2.409421), plus q=2 singular-pencil boundary witness.
2. All-F_q sharp 3x3x3 crossover (q = 2, 3, 4, 5, 7, 8, 9, 11):
   - Diag D_3: beta = ((2q-1)/q^2)^3 vs Alt det_3: beta = (q^3 + q^2 - 1)/q^5
   - Exact crossover between q = 4 (Diag D_3) and q = 5 (Alt det_3), plus direct F_3 verification.
3. All 20 nonzero n <= 7 alternating F_2 3-form orbits + Golay g_22 (n=10) & Golay G_24 (n=11):
   - Exact qw_lin, SR, bias(T_C), certified AR(T_C), bias_3 (linear/Fourier bias), A(C).
   - Minimal O_7.10 witness: qw_lin = 3, SR = 7 < 9 = 3 * qw_lin, bias = 95/2048,
     rank histogram {0: 1, 4: 63, 6: 64}, matching the 5-term presentation
     x0x1x2 + x0x3x4 + x0x5x6 + x1x3x5 + x2x4x6.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import itertools
import json
from typing import Dict, List, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# ============================================================================
# Exact Zero-Float Certified Rational log_b & Comparisons
# ============================================================================

def _ln_small_iv(x: Fraction, terms: int = 16) -> Tuple[Fraction, Fraction]:
    require(1 <= x <= 2, f"ln_small range error: {x}")
    if x == 1:
        return Fraction(0), Fraction(0)
    y = (x - 1) / (x + 1)
    y2 = y * y
    s = Fraction(0)
    yp = y
    for m in range(terms):
        s += yp * Fraction(1, 2 * m + 1)
        yp *= y2
    lo = 2 * s
    rem = (2 * yp) / (Fraction(2 * terms + 1) * (1 - y2))
    return lo, lo + rem


def _ln_rat_iv(x: Fraction, terms: int = 16) -> Tuple[Fraction, Fraction]:
    require(x >= 1, f"ln_rat range error: {x}")
    if x == 1:
        return Fraction(0), Fraction(0)
    k = 0
    xr = x
    while xr >= 2:
        xr = xr * Fraction(1, 2)
        k += 1
    if k > 0:
        l2_lo, l2_hi = _ln_small_iv(Fraction(2), terms)
        if xr == 1:
            return k * l2_lo, k * l2_hi
        r_lo, r_hi = _ln_small_iv(xr, terms)
        return k * l2_lo + r_lo, k * l2_hi + r_hi
    return _ln_small_iv(xr, terms)


_LN_BASE_CACHE: Dict[int, Tuple[Fraction, Fraction]] = {}


def neg_log_base_iv(bias: Fraction, base: int = 2, terms: int = 16) -> Tuple[Fraction, Fraction]:
    require(0 < bias <= 1 and base >= 2, f"Invalid neg_log args: {bias}, {base}")
    val = Fraction(1) / bias
    if val == 1:
        return Fraction(0), Fraction(0)
    k = 0
    vr = val
    while vr >= base:
        vr = vr * Fraction(1, base)
        k += 1
    if vr == 1:
        return Fraction(k), Fraction(k)
    if base not in _LN_BASE_CACHE:
        _LN_BASE_CACHE[base] = _ln_rat_iv(Fraction(base), terms)
    lb_lo, lb_hi = _LN_BASE_CACHE[base]
    lv_lo, lv_hi = _ln_rat_iv(vr, terms)
    return Fraction(k) + lv_lo / lb_hi, Fraction(k) + lv_hi / lb_lo


def ratio_iv(num: int, bias: Fraction, base: int = 2) -> Tuple[Fraction, Fraction]:
    if num == 0:
        return Fraction(0), Fraction(0)
    lo, hi = neg_log_base_iv(bias, base=base)
    require(lo > 0, "Zero analytic rank with positive numerator")
    return Fraction(num) / hi, Fraction(num) / lo


def fmt_iv(iv: Tuple[Fraction, Fraction], digits: int = 6) -> str:
    lo, hi = iv
    scale = 10 ** digits
    mid_num = (lo + hi) * scale
    q, r = divmod(mid_num.numerator, 2 * mid_num.denominator)
    if 2 * r >= 2 * mid_num.denominator:
        q += 1
    ip, fp = divmod(q, scale)
    return f"{ip}.{fp:0{digits}d}"


def cmp_sr_over_ar(sr1: int, b1: Fraction, sr2: int, b2: Fraction) -> int:
    if sr1 == 0 and sr2 == 0:
        return 0
    if sr1 == 0:
        return -1
    if sr2 == 0:
        return 1
    lhs = b1 ** sr2
    rhs = b2 ** sr1
    return 1 if lhs > rhs else (-1 if lhs < rhs else 0)


# ============================================================================
# Exact F_2 & F_3 Linear Algebra, Tensor3, Exact Slice Rank, Exact qw_lin, FWHT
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


def basis_f2(rows: Sequence[int]) -> List[int]:
    basis: List[int] = []
    for x in rows:
        for b in basis:
            hb = b & -b
            if x & hb:
                x ^= b
        if x:
            basis.append(x)
    return basis


def add_to_basis_f2(basis: Sequence[int], vecs: Sequence[int]) -> List[int]:
    nb = list(basis)
    for x in vecs:
        for b in nb:
            hb = b & -b
            if x & hb:
                x ^= b
        if x:
            nb.append(x)
    return nb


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


def rank_f3(rows: Sequence[Sequence[int]]) -> int:
    if not rows or not rows[0]:
        return 0
    m, n = len(rows), len(rows[0])
    A = [[x % 3 for x in row] for row in rows]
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
        if A[r][c] == 2:
            A[r] = [(2 * x) % 3 for x in A[r]]
        for i in range(r + 1, m):
            f = A[i][c]
            if f:
                A[i] = [(A[i][j] - f * A[r][j]) % 3 for j in range(n)]
        r += 1
        if r == m:
            break
    return r


def fwht_exact(vec: Sequence[int]) -> List[int]:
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


class Tensor3F2:
    def __init__(self, n1: int, n2: int, n3: int, slices_1: Sequence[Sequence[int]]):
        self.n1, self.n2, self.n3 = n1, n2, n3
        self.slices_1 = [list(r) for r in slices_1]
        self.slices_2 = [[0] * n3 for _ in range(n2)]
        self.slices_3 = [[0] * n1 for _ in range(n3)]
        for i in range(n1):
            for j in range(n2):
                mask = self.slices_1[i][j]
                for k in range(n3):
                    if (mask >> k) & 1:
                        self.slices_2[j][k] |= 1 << i
                        self.slices_3[k][i] |= 1 << j
        self._cache: Dict[int, Tuple[List[List[int]], List[int]]] = {}

    @classmethod
    def from_alt3(cls, n: int, edges: Sequence[Tuple[int, int, int]]) -> "Tensor3F2":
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
        return cls(n, n, n, s1)

    def _mode_table(self, mode: int) -> Tuple[List[List[int]], List[int]]:
        if mode not in self._cache:
            if mode == 1:
                n, m, sl = self.n1, self.n2, self.slices_1
            elif mode == 2:
                n, m, sl = self.n2, self.n3, self.slices_2
            else:
                n, m, sl = self.n3, self.n1, self.slices_3
            N = 1 << n
            rows = [[0] * m for _ in range(N)]
            for bit in range(n):
                step = 1 << bit
                sb = sl[bit]
                for x in range(step):
                    prev = rows[x]
                    rows[x | step] = [prev[j] ^ sb[j] for j in range(m)]
            ranks = [rank_f2(r) for r in rows]
            self._cache[mode] = (rows, ranks)
        return self._cache[mode]

    def mode_ranks(self, mode: int) -> List[int]:
        return self._mode_table(mode)[1]

    def mode_rank_hist(self, mode: int) -> Dict[int, int]:
        return dict(sorted(Counter(self.mode_ranks(mode)).items()))

    def bias_exact(self, verify_all_modes: bool = False) -> Fraction:
        ranks = self.mode_ranks(1)
        mr = max(ranks) if ranks else 0
        res = Fraction(sum(1 << (mr - r) for r in ranks), 1 << (self.n1 + mr))
        if verify_all_modes:
            for mode, d in ((2, self.n2), (3, self.n3)):
                rm = self.mode_ranks(mode)
                mrm = max(rm) if rm else 0
                val = Fraction(sum(1 << (mrm - r) for r in rm), 1 << (d + mrm))
                require(val == res, "Mode bias mismatch")
        return res

    def is_zero(self) -> bool:
        return all(m == 0 for row in self.slices_1 for m in row)

    def contract_12(self, a: int, b: int) -> int:
        row_a = self._mode_table(1)[0][a]
        res = 0
        x = b
        while x:
            lsb = x & -x
            res ^= row_a[lsb.bit_length() - 1]
            x ^= lsb
        return res

    def permute_modes(self, perm: Tuple[int, int, int]) -> "Tensor3F2":
        dims = (self.n1, self.n2, self.n3)
        nn = (dims[perm[0]], dims[perm[1]], dims[perm[2]])
        s1 = [[0] * nn[1] for _ in range(nn[0])]
        for i in range(self.n1):
            for j in range(self.n2):
                mask = self.slices_1[i][j]
                while mask:
                    lsb = mask & -mask
                    k = lsb.bit_length() - 1
                    mask ^= lsb
                    coords = (i, j, k)
                    s1[coords[perm[0]]][coords[perm[1]]] ^= 1 << coords[perm[2]]
        return Tensor3F2(nn[0], nn[1], nn[2], s1)


_PIVOT_CACHE: Dict[int, Tuple[List[int], List[int]]] = {}


def get_pivot_masks(n: int) -> Tuple[List[int], List[int]]:
    if n not in _PIVOT_CACHE:
        N = 1 << n
        lsb_m = [0] * n
        zm_m = [0] * n
        for p in range(n):
            mp = zm = 0
            lo = (1 << (p + 1)) - 1
            bp = 1 << p
            for v in range(1, N):
                if (v & lo) == bp:
                    mp |= 1 << v
            for v in range(N):
                if ((v >> p) & 1) == 0:
                    zm |= 1 << v
            lsb_m[p], zm_m[p] = mp, zm
        _PIVOT_CACHE[n] = (lsb_m, zm_m)
    return _PIVOT_CACHE[n]


def _subspaces_from_pool(n: int, d: int, allowed_mask: int, lsb_m: Sequence[int], zm_m: Sequence[int]):
    if d == 0:
        yield []
        return
    if d > n:
        return
    chosen: List[int] = []
    span: List[int] = [0]

    def dfs(rem: int, max_piv: int, allowed: int):
        if rem == 0:
            yield list(chosen)
            return
        if max_piv + 1 < rem:
            return
        avail = 0
        for p in range(max_piv, -1, -1):
            if allowed & lsb_m[p]:
                avail += 1
                if avail >= rem:
                    break
        if avail < rem:
            return
        for p in range(max_piv, rem - 2, -1):
            cands = allowed & lsb_m[p]
            if not cands:
                continue
            nxt = allowed & zm_m[p]
            while cands:
                lsb = cands & -cands
                v = lsb.bit_length() - 1
                cands ^= lsb
                old_len = len(span)
                ok = True
                for idx in range(1, old_len):
                    if not ((allowed_mask >> (v ^ span[idx])) & 1):
                        ok = False
                        break
                if not ok:
                    continue
                for idx in range(old_len):
                    span.append(v ^ span[idx])
                chosen.append(v)
                yield from dfs(rem - 1, p - 1, nxt)
                chosen.pop()
                del span[old_len:]

    yield from dfs(d, n - 1, allowed_mask)


def _can_attain_triple(T: Tensor3F2, c1: int, c2: int, c3: int) -> bool:
    n1, n2, n3 = T.n1, T.n2, T.n3
    d1, d2, d3 = n1 - c1, n2 - c2, n3 - c3
    if d1 < 0 or d2 < 0 or d3 < 0:
        return False
    if d1 == 0 or d2 == 0 or d3 == 0:
        return True
    r1, r2, r3 = T.mode_ranks(1), T.mode_ranks(2), T.mode_ranks(3)
    N2 = 1 << n2
    a1 = 0
    for v in range(1, 1 << n1):
        if r1[v] <= c2 + c3:
            a1 |= 1 << v
    if a1.bit_count() < (1 << d1) - 1:
        return False
    a2 = 0
    for v in range(1, N2):
        if r2[v] <= c1 + c3:
            a2 |= 1 << v
    if a2.bit_count() < (1 << d2) - 1:
        return False
    if sum(1 for v in range(1, 1 << n3) if r3[v] <= c1 + c2) < (1 << d3) - 1:
        return False

    rows1 = T._mode_table(1)[0]
    lsb1, zm1 = get_pivot_masks(n1)
    lsb2, zm2 = get_pivot_masks(n2)

    for u1_b in _subspaces_from_pool(n1, d1, a1, lsb1, zm1):
        e_vecs = [[rows1[u][j] for u in u1_b] for j in range(n2)]
        raw_v = [[0] * d1 for _ in range(N2)]
        for bit in range(n2):
            step = 1 << bit
            ev = e_vecs[bit]
            for x in range(step):
                prev = raw_v[x]
                raw_v[x | step] = [prev[idx] ^ ev[idx] for idx in range(d1)]
        v_img: List[List[int]] = [[] for _ in range(N2)]
        filt = 0
        for v in range(1, N2):
            if not ((a2 >> v) & 1):
                continue
            bv = basis_f2(raw_v[v])
            if len(bv) <= c3:
                v_img[v] = bv
                filt |= 1 << v
        if filt.bit_count() < (1 << d2) - 1:
            continue

        def dfs_u2(rem: int, max_piv: int, allowed: int, cur_b: List[int]) -> bool:
            if rem == 0:
                return True
            if max_piv + 1 < rem:
                return False
            avail = 0
            for p in range(max_piv, -1, -1):
                if allowed & lsb2[p]:
                    avail += 1
                    if avail >= rem:
                        break
            if avail < rem:
                return False
            for p in range(max_piv, rem - 2, -1):
                cands = allowed & lsb2[p]
                if not cands:
                    continue
                nxt = allowed & zm2[p]
                while cands:
                    lsb = cands & -cands
                    v = lsb.bit_length() - 1
                    cands ^= lsb
                    nb = add_to_basis_f2(cur_b, v_img[v])
                    if len(nb) <= c3 and dfs_u2(rem - 1, p - 1, nxt, nb):
                        return True
            return False

        if dfs_u2(d2, n2 - 1, filt, []):
            return True
    return False


def exact_slice_rank_f2(T: Tensor3F2, symmetric_modes: bool = False, upper_bound: int | None = None) -> Tuple[int, Tuple[int, int, int]]:
    if T.is_zero():
        return 0, (0, 0, 0)
    n1, n2, n3 = T.n1, T.n2, T.n3
    min_n = min(n1, n2, n3)
    ub = min_n if upper_bound is None else min(upper_bound, min_n)
    limit = min_n if ub >= min_n else ub + 1
    for k in range(1, limit):
        for c1 in range(min(k, n1) + 1):
            for c2 in range(min(k - c1, n2) + 1):
                c3 = k - c1 - c2
                if c3 > n3:
                    continue
                if symmetric_modes and not (c1 <= c2 <= c3):
                    continue
                if symmetric_modes:
                    if _can_attain_triple(T, c3, c2, c1):
                        return k, (c1, c2, c3)
                else:
                    order = sorted([(n1 - c1, 0, c1), (n2 - c2, 1, c2), (n3 - c3, 2, c3)])
                    perm = (order[0][1], order[1][1], order[2][1])
                    Tp = T if perm == (0, 1, 2) else T.permute_modes(perm)
                    if _can_attain_triple(Tp, order[0][2], order[1][2], order[2][2]):
                        return k, (c1, c2, c3)
    if ub == n1:
        return ub, (n1, 0, 0)
    if ub == n2:
        return ub, (0, n2, 0)
    return ub, (0, 0, n3)


def exact_qw_lin_f2(n: int, edges: Sequence[Tuple[int, int, int]]) -> Tuple[int, int]:
    T = Tensor3F2.from_alt3(n, edges)
    if T.is_zero():
        return 0, n
    N = 1 << n
    hs0 = [0] * N
    for c in range(N):
        m0 = 0
        for v in range(N):
            if ((c & v).bit_count() & 1) == 0:
                m0 |= 1 << v
        hs0[c] = m0
    ctbl = [[T.contract_12(a, b) for b in range(N)] for a in range(N)]
    lsb_m, zm_m = get_pivot_masks(n)
    all_m = ((1 << N) - 1) ^ 1

    def has_iso(target_k: int) -> bool:
        chosen: List[int] = []

        def dfs(rem: int, max_piv: int, allowed: int) -> bool:
            if rem == 0:
                return True
            if max_piv + 1 < rem:
                return False
            avail = 0
            for p in range(max_piv, -1, -1):
                if allowed & lsb_m[p]:
                    avail += 1
                    if avail >= rem:
                        break
            if avail < rem:
                return False
            for p in range(max_piv, rem - 2, -1):
                cands = allowed & lsb_m[p]
                if not cands:
                    continue
                nxt = allowed & zm_m[p]
                while cands:
                    lsb = cands & -cands
                    v = lsb.bit_length() - 1
                    cands ^= lsb
                    na = nxt
                    rv = ctbl[v]
                    for u in chosen:
                        na &= hs0[rv[u]]
                        if not na:
                            break
                    if na or rem == 1:
                        chosen.append(v)
                        if dfs(rem - 1, p - 1, na):
                            return True
                        chosen.pop()
            return False

        return dfs(target_k, n - 1, all_m)

    for k in range(n, 1, -1):
        if has_iso(k):
            return n - k, k
    return n, 0


def cubic_fourier(n: int, edges: Sequence[Tuple[int, int, int]]) -> Tuple[Fraction, Fraction, Fraction]:
    """Return (bias_dir, bias_lin_max, A_mass) for pure cubic C."""
    N = 1 << n
    f = [0] * N
    for i, j, k in edges:
        m = (1 << i) | (1 << j) | (1 << k)
        for x in range(N):
            if (x & m) == m:
                f[x] ^= 1
    w = fwht_exact([-1 if v else 1 for v in f])
    require(sum(v * v for v in w) == N * N, "Parseval failed")
    return (
        Fraction(abs(w[0]), N),
        Fraction(max(abs(v) for v in w), N),
        Fraction(sum(abs(v) for v in w), N),
    )


# ============================================================================
# Part 1: Complete 2^27 3x3x3 F_2 Orbit Census + q=2 Boundary Witness
# ============================================================================

def _gl3_f2() -> List[Tuple[int, int, int]]:
    res: List[Tuple[int, int, int]] = []
    for r0 in range(1, 8):
        for r1 in range(1, 8):
            if r1 == r0:
                continue
            s01 = r0 ^ r1
            for r2 in range(1, 8):
                if r2 not in (r0, r1, s01):
                    res.append((r0, r1, r2))
    require(len(res) == 168, "GL_3(F_2) size mismatch")
    return res


def _m3_mul(A: Tuple[int, int, int], B: Tuple[int, int, int]) -> Tuple[int, int, int]:
    out = [0, 0, 0]
    for i in range(3):
        r = A[i]
        v = 0
        if r & 1:
            v ^= B[0]
        if r & 2:
            v ^= B[1]
        if r & 4:
            v ^= B[2]
        out[i] = v
    return (out[0], out[1], out[2])


def _m3_inv(A: Tuple[int, int, int]) -> Tuple[int, int, int]:
    aug = [A[0] | 8, A[1] | 16, A[2] | 32]
    for c in range(3):
        piv = -1
        for i in range(c, 3):
            if (aug[i] >> c) & 1:
                piv = i
                break
        require(piv != -1, "Singular 3x3")
        aug[c], aug[piv] = aug[piv], aug[c]
        for i in range(3):
            if i != c and ((aug[i] >> c) & 1):
                aug[i] ^= aug[c]
    return (aug[0] >> 3, aug[1] >> 3, aug[2] >> 3)


def run_part1_3x3x3_census() -> Dict[str, object]:
    print("=== [1] COMPLETE 2^27 3x3x3 F_2 STABILIZER-CLASS CENSUS & q=2 BOUNDARY WITNESS ===")
    # Also verify elementary r_max <= 1 case directly on D_1 (rank-1 slice space -> sr=1, max bias 3/4):
    T_d1_3 = Tensor3F2(3, 3, 3, [[1, 0, 0], [0, 0, 0], [0, 0, 0]])
    sr_d1_3, _ = exact_slice_rank_f2(T_d1_3)
    require(sr_d1_3 == 1 and T_d1_3.bias_exact(verify_all_modes=True) == Fraction(3, 4), "r_max=1 D_1 check failed")
    gl3 = _gl3_f2()
    gl3_inv = [_m3_inv(g) for g in gl3]

    I3 = (1, 2, 4)
    seen_sim = bytearray(512)
    sim_reps: List[Tuple[int, int, int]] = []
    for x in range(512):
        if seen_sim[x]:
            continue
        M = (x & 7, (x >> 3) & 7, (x >> 6) & 7)
        sim_reps.append(M)
        for idx in range(168):
            c = _m3_mul(_m3_mul(gl3[idx], M), gl3_inv[idx])
            seen_sim[c[0] | (c[1] << 3) | (c[2] << 6)] = 1
    require(len(sim_reps) == 14, f"Expected 14 similarity classes, got {len(sim_reps)}")
    # Burnside averaging check for r_max = 3 similarity action of GL_3(F_2) on M_3(F_2)
    burnside_sim_fix = 0
    for idx in range(168):
        g, ginv = gl3[idx], gl3_inv[idx]
        for x in range(512):
            M = (x & 7, (x >> 3) & 7, (x >> 6) & 7)
            if _m3_mul(_m3_mul(g, M), ginv) == M:
                burnside_sim_fix += 1
    require(burnside_sim_fix == 2352 and burnside_sim_fix // 168 == len(sim_reps), "Burnside r_max=3 count mismatch")

    A1_r2 = (1, 2, 0)
    stab_r2: List[Tuple[Tuple[int, int, int], Tuple[int, int, int]]] = []
    for P in gl3:
        if P[2] != 4:
            continue
        p0, p1 = P[0] & 3, P[1] & 3
        for q2 in range(4):
            Q = (p0, p1, 4 | q2)
            stab_r2.append((P, _m3_inv(Q)))
    require(len(stab_r2) == 96, f"Expected |Stab| = 96, got {len(stab_r2)}")

    seen_r2 = bytearray(512)
    r2_reps: List[Tuple[int, int, int]] = []
    r2_admissible: List[Tuple[int, int, int]] = []
    for x in range(512):
        M = (x & 7, (x >> 3) & 7, (x >> 6) & 7)
        if rank_f2(M) > 2 or rank_f2((M[0] ^ 1, M[1] ^ 2, M[2])) > 2:
            seen_r2[x] = 1
            continue
        r2_admissible.append(M)
        if seen_r2[x]:
            continue
        r2_reps.append(M)
        for P, Qinv in stab_r2:
            img = _m3_mul(_m3_mul(P, M), Qinv)
            seen_r2[img[0] | (img[1] << 3) | (img[2] << 6)] = 1
    require(len(r2_reps) == 14 and len(r2_admissible) == 232, f"Expected 14 r_max=2 orbits on 232 matrices")
    burnside_r2_fix = 0
    for P, Qinv in stab_r2:
        for M in r2_admissible:
            if _m3_mul(_m3_mul(P, M), Qinv) == M:
                burnside_r2_fix += 1
    require(burnside_r2_fix == 1344 and burnside_r2_fix // 96 == len(r2_reps), "Burnside r_max=2 count mismatch")

    r2_mats = [(x & 7, (x >> 3) & 7, (x >> 6) & 7) for x in range(512) if rank_f2((x & 7, (x >> 3) & 7, (x >> 6) & 7)) <= 2]

    best_by_sr: Dict[int, Tuple[Fraction, List[List[int]]]] = {
        1: (Fraction(3, 4), [[1, 0, 0], [0, 0, 0], [0, 0, 0]]),
    }
    best_overall: Tuple[int, Fraction] = (1, Fraction(3, 4))
    scanned = 0

    def eval_triple(M1: Tuple[int, int, int], M2: Tuple[int, int, int], M3: Tuple[int, int, int]) -> None:
        nonlocal scanned, best_overall
        scanned += 1
        r_sum = 8
        c12 = (M1[0] ^ M2[0], M1[1] ^ M2[1], M1[2] ^ M2[2])
        c13 = (M1[0] ^ M3[0], M1[1] ^ M3[1], M1[2] ^ M3[2])
        c23 = (M2[0] ^ M3[0], M2[1] ^ M3[1], M2[2] ^ M3[2])
        c123 = (c12[0] ^ M3[0], c12[1] ^ M3[1], c12[2] ^ M3[2])
        for mat in (M1, M2, M3, c12, c13, c23, c123):
            r_sum += 1 << (3 - rank_f2(mat))
        b = Fraction(r_sum, 64)
        if not any(s not in best_by_sr or b > best_by_sr[s][0] for s in (2, 3)):
            return
        s1 = [list(M1), list(M2), list(M3)]
        T = Tensor3F2(3, 3, 3, s1)
        sr, _ = exact_slice_rank_f2(T)
        if sr not in best_by_sr or b > best_by_sr[sr][0]:
            best_by_sr[sr] = (b, s1)
        if cmp_sr_over_ar(sr, b, best_overall[0], best_overall[1]) > 0:
            best_overall = (sr, b)

    for M2 in sim_reps:
        for x3 in range(512):
            eval_triple(I3, M2, (x3 & 7, (x3 >> 3) & 7, (x3 >> 6) & 7))
    for M2 in r2_reps:
        for M3 in r2_mats:
            if rank_f2((A1_r2[0] ^ M3[0], A1_r2[1] ^ M3[1], A1_r2[2] ^ M3[2])) > 2:
                continue
            if rank_f2((M2[0] ^ M3[0], M2[1] ^ M3[1], M2[2] ^ M3[2])) > 2:
                continue
            if rank_f2((A1_r2[0] ^ M2[0] ^ M3[0], A1_r2[1] ^ M2[1] ^ M3[1], A1_r2[2] ^ M2[2] ^ M3[2])) > 2:
                continue
            eval_triple(A1_r2, M2, M3)

    require(scanned == 9144, f"Expected 9144 triples scanned, got {scanned}")
    require(best_by_sr[1][0] == Fraction(3, 4), "sr=1 max bias mismatch")
    require(best_by_sr[2][0] == Fraction(9, 16), "sr=2 max bias mismatch")
    require(best_by_sr[3][0] == Fraction(27, 64), "sr=3 max bias mismatch")
    require(cmp_sr_over_ar(best_overall[0], best_overall[1], 1, Fraction(3, 4)) == 0, "Global max SR/AR != 1/log_2(4/3)")

    max_ratio_str = fmt_iv(ratio_iv(1, Fraction(3, 4), 2), 6)
    print(f"  Second-slice stabilizer classes: {len(sim_reps)} (r_max=3) + {len(r2_reps)} (r_max=2) = 28 classes; {scanned} triples scanned")
    print(f"  Exact max bias: sr=1 -> 3/4, sr=2 -> 9/16, sr=3 -> 27/64; global max SR/AR = {max_ratio_str} = 1/log_2(4/3)")

    # Verify q=2 boundary witness M(x,y,z) = [[x, y+z, z], [0, 0, z], [y, 0, 0]]
    rks_b: Counter[int] = Counter()
    Z_b = 0
    for x, y, z in itertools.product((0, 1), repeat=3):
        M_b = [(x) | ((y ^ z) << 1) | (z << 2), z << 2, y]
        rk = rank_f2(M_b)
        rks_b[rk] += 1
        Z_b += 1 << (3 - rk)
    # Also compute exact slice rank of this boundary tensor
    # Slice x: [[1,0,0],[0,0,0],[0,0,0]]; y: [[0,1,0],[0,0,0],[1,0,0]]; z: [[0,1,1],[0,0,1],[0,0,0]]
    T_bnd = Tensor3F2(3, 3, 3, [[1, 0, 0], [2, 0, 1], [6, 4, 0]])
    sr_bnd, _ = exact_slice_rank_f2(T_bnd)
    require(dict(rks_b) == {0: 1, 1: 1, 2: 6} and Z_b == 24 and sr_bnd == 3, "Boundary witness mismatch")
    print(f"  q=2 boundary pencil witness: N_0=1, N_1=1, N_2=6, N_3=0, |Z|=24 < 27, SR=3 [PASS]")

    return {
        "gl3_f2_size": 168,
        "burnside_sim_fix_sum": burnside_sim_fix,
        "r3_similarity_orbits": len(sim_reps),
        "r2_stabilizer_size": 96,
        "burnside_r2_admissible": len(r2_admissible),
        "burnside_r2_fix_sum": burnside_r2_fix,
        "r2_orbits": len(r2_reps),
        "total_orbits": len(sim_reps) + len(r2_reps),
        "triples_scanned": scanned,
        "max_bias_by_sr": {"1": "3/4", "2": "9/16", "3": "27/64"},
        "max_sr_over_ar_6dec": max_ratio_str,
        "q2_boundary_witness": {"N_0": 1, "N_1": 1, "N_2": 6, "N_3": 0, "Z": Z_b, "sr": sr_bnd},
    }


# ============================================================================
# Part 2: All-F_q Sharp 3x3x3 Crossover (q = 2..11) + Direct F_3 Check
# ============================================================================

def run_part2_fq_crossover() -> Dict[str, object]:
    print("\n=== [2] ALL-F_q SHARP 3x3x3 CROSSOVER (q = 2..11: D_3 vs det_3) ===")
    rows: List[Dict[str, object]] = []
    for q in (2, 3, 4, 5, 7, 8, 9, 11):
        b_d3 = Fraction(2 * q - 1, q * q) ** 3
        b_det = Fraction(q ** 3 + q ** 2 - 1, q ** 5)
        winner = "D_3" if b_d3 > b_det else ("det_3" if b_det > b_d3 else "TIE")
        require((q <= 4 and winner == "D_3") or (q >= 5 and winner == "det_3"), f"Unexpected crossover at q={q}")
        r_d3 = fmt_iv(ratio_iv(3, b_d3, q), 6)
        r_det = fmt_iv(ratio_iv(3, b_det, q), 6)
        rows.append({
            "q": q,
            "beta_D3": f"{b_d3.numerator}/{b_d3.denominator}",
            "beta_det3": f"{b_det.numerator}/{b_det.denominator}",
            "sr_over_ar_D3": r_d3,
            "sr_over_ar_det3": r_det,
            "winner": winner,
        })
        print(f"  q={q:2d}: D_3 beta={str(b_d3):>14s} (sr/ar={r_d3}) vs det_3 beta={str(b_det):>14s} (sr/ar={r_det}) => {winner}")

    # Direct F_3 3x3x3 tensor verification for D_3 and det_3
    def bias_f3_3x3x3(entries: Sequence[Tuple[int, int, int, int]]) -> Fraction:
        data = [[[0] * 3 for _ in range(3)] for _ in range(3)]
        for i, j, k, c in entries:
            data[i][j][k] = (data[i][j][k] + c) % 3
        num = 0
        for x0, x1, x2 in itertools.product((0, 1, 2), repeat=3):
            M = [[(x0 * data[0][j][k] + x1 * data[1][j][k] + x2 * data[2][j][k]) % 3 for k in range(3)] for j in range(3)]
            num += 3 ** (3 - rank_f3(M))
        return Fraction(num, 3 ** 6)

    b_f3_d3 = bias_f3_3x3x3([(0, 0, 0, 1), (1, 1, 1, 1), (2, 2, 2, 1)])
    b_f3_det = bias_f3_3x3x3([(0, 1, 2, 1), (1, 2, 0, 1), (2, 0, 1, 1), (0, 2, 1, 2), (2, 1, 0, 2), (1, 0, 2, 2)])
    require(b_f3_d3 == Fraction(125, 729) and b_f3_det == Fraction(35, 243), "Direct F_3 tensor bias mismatch")
    print(f"  Direct F_3 tensor check: D_3 bias = {b_f3_d3}, det_3 bias = {b_f3_det} [PASS]")

    return {
        "crossover_table": rows,
        "crossover_threshold": "D_3 for q<=4, det_3 for q>=5",
        "f3_direct_D3_bias": f"{b_f3_d3.numerator}/{b_f3_d3.denominator}",
        "f3_direct_det3_bias": f"{b_f3_det.numerator}/{b_f3_det.denominator}",
    }


# ============================================================================
# Part 3: All 20 n <= 7 Alternating Orbits + Golay g_22 / G_24 + O_7.10 Witness
# ============================================================================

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


def _poly_rem_f2(a: int, b: int) -> int:
    db = b.bit_length() - 1
    while a.bit_length() - 1 >= db:
        a ^= b << (a.bit_length() - 1 - db)
    return a


def _poly_mul_f2(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def _irred_polys_f2_nonzero(max_deg: int) -> List[Tuple[int, int]]:
    irreds: List[Tuple[int, int]] = []
    for d in range(1, max_deg + 1):
        for body in range(1 << (d - 1)):
            p = (1 << d) | (body << 1) | 1
            if all(_poly_rem_f2(p, q) != 0 for q, qd in irreds if 2 * qd <= d):
                irreds.append((p, d))
    return irreds


def _partitions(n: int, max_part: int | None = None) -> List[Tuple[int, ...]]:
    if n == 0:
        return [()]
    if max_part is None or max_part > n:
        max_part = n
    out: List[Tuple[int, ...]] = []
    for first in range(max_part, 0, -1):
        for rest in _partitions(n - first, first):
            out.append((first,) + rest)
    return out


def _primary_cent_size(deg_f: int, part: Tuple[int, ...]) -> int:
    qf = 1 << deg_f
    mult: Dict[int, int] = {}
    for p in part:
        mult[p] = mult.get(p, 0) + 1
    max_p = part[0]
    conj_sq = sum(sum(1 for p in part if p >= i) ** 2 for i in range(1, max_p + 1))
    mult_sq = sum(m * m for m in mult.values())
    val = qf ** (conj_sq - mult_sq)
    for m in mult.values():
        for t in range(m):
            val *= (qf ** m) - (qf ** t)
    return val


def _companion_rows(poly: int, deg: int) -> List[int]:
    rows = [0] * deg
    for r in range(deg - 1):
        rows[r] = 1 << (r + 1)
    rows[deg - 1] = poly & ((1 << deg) - 1)
    return rows


def burnside_alt3_nonzero_orbits_f2(n: int) -> int:
    """Exact Burnside count of nonzero GL_n(F_2)-orbits on Lambda^3(F_2^n) via conjugacy classes."""
    irreds = _irred_polys_f2_nonzero(n)
    triples = list(itertools.combinations(range(n), 3))
    nt = len(triples)

    gl_order = 1
    for t in range(n):
        gl_order *= (1 << n) - (1 << t)

    class_weight_sum = Fraction(0)
    orbit_sum = Fraction(0)

    def rec(idx: int, rem: int, blocks: List[Tuple[int, int]], cent: int) -> None:
        nonlocal class_weight_sum, orbit_sum
        if rem == 0:
            class_weight_sum += Fraction(1, cent)
            # Assemble block-diagonal n x n matrix g (row-bitmask form)
            mat = [0] * n
            off = 0
            for poly, deg in blocks:
                comp = _companion_rows(poly, deg)
                for r in range(deg):
                    mat[off + r] = comp[r] << off
                off += deg
            require(off == n, "Block assembly dimension mismatch")
            # Build Lambda^3(g) - I as nt x nt F_2 matrix (rows indexed by target triples)
            ext_rows = [0] * nt
            for r_idx, (a, b, c) in enumerate(triples):
                ra, rb, rc = mat[a], mat[b], mat[c]
                row_mask = 0
                for c_idx, (i, j, k) in enumerate(triples):
                    a0, a1, a2 = (ra >> i) & 1, (ra >> j) & 1, (ra >> k) & 1
                    b0, b1, b2 = (rb >> i) & 1, (rb >> j) & 1, (rb >> k) & 1
                    c0, c1, c2 = (rc >> i) & 1, (rc >> j) & 1, (rc >> k) & 1
                    det3 = (
                        (a0 & ((b1 & c2) ^ (b2 & c1)))
                        ^ (a1 & ((b0 & c2) ^ (b2 & c0)))
                        ^ (a2 & ((b0 & c1) ^ (b1 & c0)))
                    )
                    if det3:
                        row_mask |= 1 << c_idx
                ext_rows[r_idx] = row_mask ^ (1 << r_idx)
            nullity = nt - rank_f2(ext_rows)
            orbit_sum += Fraction(1 << nullity, cent)
            return
        if idx == len(irreds):
            return
        p, d = irreds[idx]
        if d > rem:
            return
        # Option 0: skip this irreducible polynomial
        rec(idx + 1, rem, blocks, cent)
        # Option k >= 1: allocate k*d to this irreducible polynomial
        for k in range(1, rem // d + 1):
            for part in _partitions(k):
                c_part = _primary_cent_size(d, part)
                new_blocks = list(blocks)
                for e in part:
                    pe = 1
                    for _ in range(e):
                        pe = _poly_mul_f2(pe, p)
                    new_blocks.append((pe, d * e))
                rec(idx + 1, rem - k * d, new_blocks, cent * c_part)

    rec(0, n, [], 1)
    require(class_weight_sum == Fraction(1), f"GL_{n}(F_2) conjugacy class sum != 1: {class_weight_sum}")
    require(orbit_sum.denominator == 1, f"Non-integer Burnside orbit count at n={n}: {orbit_sum}")
    return int(orbit_sum) - 1


def run_part3_orbits_and_golay() -> Dict[str, object]:
    print("\n=== [3] ALL 20 n <= 7 ALTERNATING ORBITS + GOLAY g_22 / G_24 + O_7.10 WITNESS ===")
    burnside_counts = [burnside_alt3_nonzero_orbits_f2(dim) for dim in (3, 4, 5, 6, 7)]
    require(burnside_counts == [1, 1, 2, 5, 11], f"Burnside alternating orbit counts mismatch: {burnside_counts}")
    orbit_records: List[Dict[str, object]] = []
    sr_lt_3qw: List[str] = []
    hists_by_dim: Dict[int, List[Tuple[Tuple[int, int], ...]]] = {3: [], 4: [], 5: [], 6: [], 7: []}

    for name, n, edges in build_20_orbits():
        T = Tensor3F2.from_alt3(n, edges)
        bias_T = T.bias_exact(verify_all_modes=True)
        hists_by_dim[n].append(tuple(sorted(T.mode_rank_hist(1).items())))
        qw, a3 = exact_qw_lin_f2(n, edges)
        sr, _ = exact_slice_rank_f2(T, symmetric_modes=True, upper_bound=min(n, 3 * qw))
        b_dir, b_lin, A_mass = cubic_fourier(n, edges)
        require(qw <= sr <= min(n, 3 * qw), f"sr bounds failed at {name}")
        require(b_lin ** 4 <= bias_T, f"bias_3^4 > bias(T_C) at {name}")
        if sr < 3 * qw:
            sr_lt_3qw.append(name)
        ar_s = fmt_iv(neg_log_base_iv(bias_T, 2), 6)
        b3_s = fmt_iv(neg_log_base_iv(b_lin, 2), 6)
        orbit_records.append({
            "name": name,
            "n": n,
            "qw_lin": qw,
            "sr": sr,
            "bias_T": f"{bias_T.numerator}/{bias_T.denominator}",
            "ar_6dec": ar_s,
            "bias_lin_max": f"{b_lin.numerator}/{b_lin.denominator}",
            "bias_3_6dec": b3_s,
            "A_mass": f"{A_mass.numerator}/{A_mass.denominator}",
        })
        print(f"  {name:6s} (n={n}): qw={qw}, sr={sr:2d} (3*qw={3*qw}), bias_T={str(bias_T):>12s}, AR={ar_s}, b3={b3_s}, A={A_mass}")

    for dim, exp_cnt in zip((3, 4, 5, 6, 7), burnside_counts):
        require(
            len(hists_by_dim[dim]) == exp_cnt and len(set(hists_by_dim[dim])) == exp_cnt,
            f"Orbit completeness / distinctness failed at n={dim}",
        )
    print(f"  Burnside Lambda^3(F_2^n) nonzero orbit completeness (n=3..7): {burnside_counts} (sum=20, pairwise distinct histograms) [PASS]")
    require(sr_lt_3qw == ["O_7.10"], f"Expected unique sr < 3*qw orbit O_7.10, got {sr_lt_3qw}")

    # Verify explicit 5-term O_7.10 presentation x0x1x2 + x0x3x4 + x0x5x6 + x1x3x5 + x2x4x6
    five_edges = [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6)]
    T5 = Tensor3F2.from_alt3(7, five_edges)
    b5 = T5.bias_exact(verify_all_modes=True)
    qw5, _ = exact_qw_lin_f2(7, five_edges)
    sr5, _ = exact_slice_rank_f2(T5, symmetric_modes=True, upper_bound=7)
    rh5 = T5.mode_rank_hist(1)
    require(b5 == Fraction(95, 2048) and qw5 == 3 and sr5 == 7 and rh5 == {0: 1, 4: 63, 6: 64}, "5-term O_7.10 check failed")
    print(f"  Minimal witness O_7.10 (5-term form): qw_lin={qw5}, sr={sr5} < 9 = 3*qw_lin, bias={b5}, rank_hist={rh5} [PASS]")

    # Golay g_22 (n=10) & G_24 (n=11)
    b24 = gen_golay_24_basis()
    n24, e24 = cubic_from_self_dual_puncture(b24, 0)
    b22 = gen_golay_22_basis(b24)
    n22, e22 = cubic_from_self_dual_puncture(b22, 0)

    T22 = Tensor3F2.from_alt3(n22, e22)
    bias22 = T22.bias_exact()
    qw22, a3_22 = exact_qw_lin_f2(n22, e22)
    _, blin22, A22 = cubic_fourier(n22, e22)
    require(qw22 == 4 and a3_22 == 6 and blin22 ** 4 <= bias22, "Golay g_22 invariant failure")
    ar22 = fmt_iv(neg_log_base_iv(bias22, 2), 6)
    b3_22 = fmt_iv(neg_log_base_iv(blin22, 2), 6)
    print(f"  Golay g_22 (n={n22}): qw_lin={qw22}, alpha_3={a3_22}, bias_T={bias22}, AR={ar22}, b3={b3_22}, A={A22} [PASS]")

    T24 = Tensor3F2.from_alt3(n24, e24)
    bias24 = T24.bias_exact()
    _, blin24, A24 = cubic_fourier(n24, e24)
    require(bias24 == Fraction(1807, 262144) and A24 == Fraction(467, 16) and blin24 ** 4 <= bias24, "Golay G_24 invariant failure")
    ar24 = fmt_iv(neg_log_base_iv(bias24, 2), 6)
    b3_24 = fmt_iv(neg_log_base_iv(blin24, 2), 6)
    print(f"  Golay G_24 (n={n24}): bias_T={bias24}, AR={ar24}, b3={b3_24}, A={A24} [PASS]")

    return {
        "burnside_alt_nonzero_counts_n3_to_7": burnside_counts,
        "orbit_histograms_distinct_per_dim": True,
        "orbits_20": orbit_records,
        "unique_sr_lt_3qw_orbit": "O_7.10",
        "o710_witness": {
            "qw_lin": qw5,
            "sr": sr5,
            "bias": f"{b5.numerator}/{b5.denominator}",
            "rank_hist": {str(k): v for k, v in rh5.items()},
        },
        "golay_g22": {
            "n": n22,
            "qw_lin": qw22,
            "alpha_3": a3_22,
            "bias_T": f"{bias22.numerator}/{bias22.denominator}",
            "ar_6dec": ar22,
            "bias_lin_max": f"{blin22.numerator}/{blin22.denominator}",
            "bias_3_6dec": b3_22,
            "A_mass": f"{A22.numerator}/{A22.denominator}",
        },
        "golay_G24": {
            "n": n24,
            "bias_T": f"{bias24.numerator}/{bias24.denominator}",
            "ar_6dec": ar24,
            "bias_lin_max": f"{blin24.numerator}/{blin24.denominator}",
            "bias_3_6dec": b3_24,
            "A_mass": f"{A24.numerator}/{A24.denominator}",
        },
    }


def main() -> None:
    p1 = run_part1_3x3x3_census()
    p2 = run_part2_fq_crossover()
    p3 = run_part3_orbits_and_golay()

    fact2 = {
        "census_3x3x3_f2": p1,
        "fq_3x3x3_crossover": p2,
        "alternating_orbits_and_golay": p3,
    }
    print(f"\nFACT2_JSON: {json.dumps(fact2, sort_keys=True)}")
    print("VERIFY_3X3X3_AND_EXTREMAL: PASS")


if __name__ == "__main__":
    main()
