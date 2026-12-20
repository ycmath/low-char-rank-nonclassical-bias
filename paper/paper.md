# Sharp Trilinear Slice Rank, Explicit Quartic Partition Rank, and Linear Non-Classical Strength–Bias in Low Characteristic

**Won Chul Yang**  
December 2026

> *Format note:* The typeset LaTeX manuscript (`paper/paper.pdf`) is the authoritative version of this paper. This Markdown file (`paper/paper.md`) is a synchronized UTF-8 synopsis preserving all theorem numbers, exact hypotheses, constants, tables, and Appendix A crosswalk entries.

---

## Abstract

We establish four self-contained theorems connecting tensor rank, analytic bias, non-classical polynomial structure in low characteristic, and Fourier $\ell^1$ mass over finite fields.

First, for every linear subspace $\mathcal{M}$ of $m \times n$ matrices over any finite field $\mathbb{F}_q$, we prove the sharp average-rank compression bound $|\mathcal{M}|\operatorname{cover}(\mathcal{M}) \le 2\sum_{A \in \mathcal{M}} \operatorname{rank}(A)$. Bypassing commutative rank removes the finite-field factor $(1 - q^{-1})^{-1}$ from prior elementary arguments and yields the universal trilinear bound $\operatorname{sr}(T) \le 3\,\operatorname{ar}(T)$ in exact integer form $|Z|^3 q^{\operatorname{sr}(T)} \le (|A|\,|B|)^3$, strict for every nonzero $3$-tensor over every finite field $\mathbb{F}_q$, including $\mathbb{F}_2$ and $\mathbb{F}_3$. For $3 \times 3 \times 3$ tensors of slice rank $3$ over $\mathbb{F}_q$, we prove the sharp bias bound $\operatorname{bias}(T) \le \max\{((2q-1)/q^2)^3, (q^3+q^2-1)/q^5\}$, together with a symmetric flag inequality and the minimal alternating separation $\operatorname{sr}(T) = 7 < 9 = 3\tau(T)$ in dimension $7$.

Second, for order-four tensors over $\mathbb{F}_{16}$ and $\mathbb{F}_2$, we replace dense-variety inputs by Gibbs resampling, uniformization on bilinear zero sets, seven-step projective relative Schur complements over $\mathbb{P}^1(\mathbb{F}_{16})$, projective kernel interpolation, and an explicit rank-$24$ triple-multiplication descent, proving $\operatorname{pr}_{\mathbb{F}_{16}}(T) \le 114\,\operatorname{ar}_{\mathbb{F}_{16}}(T)$ and $\operatorname{pr}_{\mathbb{F}_2}(T) \le 2736\,\operatorname{ar}_{\mathbb{F}_2}(T)$ with explicit constants and zero external regularity machinery.

Third, we prove explicit linear strength–bias equivalences in low characteristic $d \ge p$. For non-classical cubics over $\mathbb{F}_2$ and $\mathbb{F}_3$, we show $R_3(P) \le 6\,\operatorname{ar}(T_P) + 1 \le 24\,b(P) + 1$ and $R_3^{\mathrm{atom}}(P) \le \tau(T_P) \le 3\,\operatorname{ar}(T_P)$ over $\mathbb{F}_2$. For binary non-classical quartics on $\mathbb{F}_2^n \to \frac{1}{16}\mathbb{Z}/\mathbb{Z}$, amortized three-pairing relation elimination, symmetry-reduced $S_4$-equivariance, divided-square integration $\Delta^4(\iota(q)/4) = \frac{1}{2}\operatorname{Pf}_2(B)$, and single-bit collapse yield $R_4(P) \le \frac{23}{3}\operatorname{pr}_{\mathbb{F}_2}(T_P) + 1$ and $R_4^{\mathrm{atom}}(P) \le \frac{23}{6}\operatorname{pr}_{\mathbb{F}_2}(T_P) + 1$, giving $\frac{1}{12}\operatorname{ar}(T_P) \le R_4(P) \le 20976\,\operatorname{ar}(T_P) + 1 \le 167808\,b(P) + 1$ alongside an elementary linear classical-strength lower bound for $S_4$.

Fourth, we establish the exact derivative spectral identity $p^{-\operatorname{ar}(T_P)} = \mathbb{E}_{h_1,\dots,h_{d-2}} A(e(\Delta_{h_1}\cdots\Delta_{h_{d-2}} P))^{-2}$, express it for binary cubics via the dual-rail collision defect $\Delta_{\min}$, and exhibit exact separations showing why derivative spectral mass captures analytic rank where original-phase Fourier magnitudes fail.

---

## 1. Introduction

The relation between algebraic structure and exponential-sum bias for multilinear forms and polynomial phases over finite fields is a central topic in additive combinatorics, arithmetic geometry, and algebraic complexity. For a $d$-linear form $T \colon V_1 \times \cdots \times V_d \to \mathbb{F}_q$, algebraic structure is measured by its partition rank $\operatorname{pr}(T)$ (which coincides with Tao's slice rank $\operatorname{sr}(T)$ at $d = 3$), while quasirandomness is measured by its analytic rank $\operatorname{ar}(T) = -\log_q \operatorname{bias}(T)$.

Despite rapid progress, four sharp boundaries remained open as of December 2026: (1) an elementary, error-free $\operatorname{sr}(T) \le 3\,\operatorname{ar}(T)$ bound valid over all finite fields including $\mathbb{F}_2$ and $\mathbb{F}_3$; (2) a self-contained explicit linear bound for order-$4$ tensors over $\mathbb{F}_{16}$ and $\mathbb{F}_2$ without dense-variety or field-extension black boxes; (3) an explicit linear strength–bias theorem for non-classical binary quartics ($d = 4, p = 2$), where diagonal recovery from polarization vanishes modulo $p$ ($p \mid d!$); and (4) an exact bridge between analytic rank and the normalized Fourier $\ell^1$ mass / dual-rail collision defect $\Delta_{\min}$.

### 1.1 Main results

**Theorem 1.1 (Universal trilinear slice-rank bound).** Let $\mathbb{F}_q$ be any finite field, let $A, B, C$ be finite-dimensional $\mathbb{F}_q$-vector spaces, and let $T \colon A \times B \times C \to \mathbb{F}_q$ be a trilinear form with zero-fiber set $Z = \{(a,b) \in A \times B : T(a,b,\cdot) = 0\}$. Then

$$|Z|^3 \, q^{\operatorname{sr}(T)} \le (|A|\,|B|)^3,$$

and consequently $\operatorname{sr}(T) \le 3\,\operatorname{ar}(T)$, with strict inequality whenever $T \neq 0$. Moreover, for every $3 \times 3 \times 3$ tensor $T$ over $\mathbb{F}_q$ with $\operatorname{sr}(T) = 3$,

$$\operatorname{bias}(T) \le \max\left\{\left(\frac{2q-1}{q^2}\right)^3,\; \frac{q^3 + q^2 - 1}{q^5}\right\},$$

with both regimes attained by diagonal and alternating volume tensors.

**Theorem 1.2 (Self-contained explicit order-four tensor bound).** Let $T \colon X \times Y \times Z \times W \to \mathbb{F}$ be a $4$-linear form over a finite field $\mathbb{F}$. If $\mathbb{F} = \mathbb{F}_{16}$, then

$$\operatorname{pr}_{\mathbb{F}_{16}}(T) \le 114\,\operatorname{ar}_{\mathbb{F}_{16}}(T).$$

If $\mathbb{F} = \mathbb{F}_2$, then

$$\operatorname{pr}_{\mathbb{F}_2}(T) \le 2736\,\operatorname{ar}_{\mathbb{F}_2}(T).$$

**Theorem 1.3 (Explicit linear low-characteristic strength–bias bounds).** Let $V = \mathbb{F}_p^n$, let $P \in \operatorname{Poly}_{\le d}(V \to \mathbb{T})$ be a non-classical polynomial of degree at most $d$ with top derivative $T_P \colon V^d \to \mathbb{F}_p$, functional rank $R_d(P)$, algebraic-atom rank $R_d^{\mathrm{atom}}(P)$, and ordinary bias $b(P) = -\log_p |\mathbb{E}_x e(P(x))|$.

1. *(Binary and ternary cubics, $d = 3$, $p \in \{2, 3\}$.)* For every $P \in \operatorname{Poly}_{\le 3}(\mathbb{F}_p^n \to \mathbb{T})$,
   $$c_p\,\operatorname{ar}(T_P) \le R_3(P) \le 2\tau(T_P) + 1 \le 6\,\operatorname{ar}(T_P) + 1 \le 24\,b(P) + 1,$$
   where $c_2 = \tfrac{1}{4}$ and $c_3 = \tfrac{1}{2}$, and over $\mathbb{F}_2$ binary telescoping gives $R_3^{\mathrm{atom}}(P) \le \tau(T_P) \le 3\,\operatorname{ar}(T_P) \le 12\,b(P)$.
2. *(Linear binary quartic integration, $d = 4$, $p = 2$.)* For every $P \in \operatorname{Poly}_{\le 4}(\mathbb{F}_2^n \to \frac{1}{16}\mathbb{Z}/\mathbb{Z})$,
   $$R_4(P) \le \frac{23}{3}\operatorname{pr}_{\mathbb{F}_2}(T_P) + 1, \qquad R_4^{\mathrm{atom}}(P) \le \frac{23}{6}\operatorname{pr}_{\mathbb{F}_2}(T_P) + 1,$$
   with at most one non-classical divided-square term $\frac{1}{4}\iota(q^*)$ on the equivariant subspace $U$ and zero degree-$5$ carry leakage.
3. *(Explicit linear binary quartic strength–bias.)* Combining Theorem 1.2 and part (2) yields
   $$\frac{1}{12}\,\operatorname{ar}_{\mathbb{F}_2}(T_P) \le R_4(P) \le 20976\,\operatorname{ar}_{\mathbb{F}_2}(T_P) + 1 \le 167808\,b(P) + 1.$$

**Theorem 1.4 (Exact derivative spectral identity and collision-defect bridge).** Let $d \ge 2$, let $P \in \operatorname{Poly}_{\le d}(\mathbb{F}_p^n \to \mathbb{T})$ have top derivative $T_P$, and for $f \colon \mathbb{F}_p^n \to \mathbb{C}$ set $A(f) = \sum_{\xi \in \mathbb{F}_p^n} |\widehat{f}(\xi)|$. Then

$$p^{-\operatorname{ar}(T_P)} = \mathbb{E}_{h_1,\dots,h_{d-2} \in \mathbb{F}_p^n} A\bigl(e(\Delta_{h_1}\cdots\Delta_{h_{d-2}} P)\bigr)^{-2}.$$

For every classical binary cubic $C \in \operatorname{RM}(3, n)$ on $N = 2^n$ points with derivatives $f_h(x) = (-1)^{\Delta_h C(x)}$ and minimal-rank dual-rail collision defect $\Delta_{\min}(\mathcal{T}_{D_{f_h} H}; N) = N^3(A(f_h) - 1)$,

$$2^{-\operatorname{ar}(T_C)} = \mathbb{E}_{h \in \mathbb{F}_2^n}\left(1 + \frac{\Delta_{\min}(\mathcal{T}_{D_{f_h} H}; N)}{N^3}\right)^{-2},$$

and the original phase obeys the combined spectral lower bound

$$\log_2 A\bigl((-1)^C\bigr) \ge \max\left\{\frac{1}{2}\,\operatorname{ar}(T_C),\; \frac{1}{4}\max_{h \in \mathbb{F}_2^n} \operatorname{rank} T_C(h)\right\}.$$

#### Table 1: Comparison with prior tensor-rank and low-characteristic strength–bias bounds

| Reference | Regime | Bound | Rank model, hypotheses, and limitations |
| --- | --- | --- | --- |
| Cohen–Moshkovitz (2022) | $d=3$, $\mathbb{F}_q \neq \mathbb{F}_2$ | $\operatorname{sr} \le 3\operatorname{gr} \le \frac{3}{1-\log_q 2}\operatorname{ar}$ | Excludes $\mathbb{F}_2$, uses Derksen GIT, $8.13\,\operatorname{ar}$ on $\mathbb{F}_3$ |
| Adiprasito–Kazhdan–Ziegler (2021) | $d=3$, $\operatorname{char}\ge 3$, $q>3$ | $\operatorname{sr} \le \frac{3}{1-\log_q 3}\operatorname{ar}$ | Excludes $\mathbb{F}_2, \mathbb{F}_3$, uses Derksen GIT |
| Lampert (2025) | $d=3$, all $\mathbb{F}_q$ | $\operatorname{sr} \le 5\operatorname{ar} + 4\log_q(\operatorname{ar}+1) + 29$ | Elementary, additive and log loss |
| Moshkovitz–Zhu (2026) | $d=3$, all $\mathbb{F}_q$ | $\operatorname{sr} \le (3 + \frac{2}{q-1})\operatorname{ar}$ | Elementary, $5\operatorname{ar}$ on $\mathbb{F}_2$, $4\operatorname{ar}$ on $\mathbb{F}_3$ via $\operatorname{CR}(M)$ |
| **Theorem 1.1** | $d=3$, all $\mathbb{F}_q$ | $\operatorname{sr} \le 3\operatorname{ar}$ (strict for $T\neq 0$) | Elementary pure-integer AM–GM, zero error term |
| Moshkovitz–Zhu (2024) | All $d, \mathbb{F}_q$ | $\operatorname{pr} \le O_d(\operatorname{ar}(1+\log_q(\operatorname{ar}+1)))$ | Quasi-linear, uses field-extension stability |
| Chen–Ye (2026) | All $d, \mathbb{F}_q$ | $\operatorname{pr} \le C_d\,\operatorname{ar}$ | Inexplicit $C_d$, polynomial Schmidt bound needs $d < p$ |
| **Theorem 1.2** | $d=4$, $\mathbb{F}_{16}, \mathbb{F}_2$ | $\operatorname{pr}_{\mathbb{F}_{16}} \le 114\operatorname{ar}$, $\operatorname{pr}_{\mathbb{F}_2} \le 2736\operatorname{ar}$ | Self-contained explicit constants, zero black boxes |
| Haramaty–Shpilka (2010) | $d=4$, all $\mathbb{F}_q$ | $c = \operatorname{poly}(q/\delta) = 2^{O(s)}$ | Classical product strength, exponential in $s = \log_q(1/\delta)$ |
| Bhowmick–Lovett (2015, 2022) | All $d, p$ | Non-elementary $c(d, s)$ | Classical functional decomposition, polynomial regularity, and list decoding |
| Green–Peluse (2026) | $U^4(\mathbb{F}_p^n)$, all $p$ | $\lvert\mathbb{E} f e(P)\rvert \gg \delta^{O_p(1)}$ | $U^4$ inverse for all $p$ (improving Tidor 2022, Milićević 2024), $U^5$ open |
| Milićević (2024) | $U^5, U^6(\mathbb{F}_2^n)$ | Tower-type $\exp^{(O(1))}(1/\delta)^{-1}$ | Fixed-height tower, $U^k$ quasipoly (2026) needs $p\ge k$ |
| **Theorem 1.3** | $d=3$ ($p=2,3$), $d=4$ ($p=2$) | $R_3 \le 24b+1$, $R_4 \le \frac{23}{3}\operatorname{pr}+1 \le 167808b+1$ | Tao–Ziegler functional rank $R_d$, first explicit linear $d=4, p=2$ |

---

## 2. Preliminaries

Throughout, $q$ is a prime power, $p$ is a prime, $\mathbb{T} = \mathbb{R}/\mathbb{Z}$, $e(t) = e^{2\pi i t}$, and $\iota(a) \in \{0, \dots, p-1\}$ is the canonical integer lift of $a \in \mathbb{F}_p$.

### 2.1 Multilinear forms, slice rank, partition rank, and analytic rank

A nonzero $d$-linear form $T \colon V_1 \times \cdots \times V_d \to \mathbb{F}_q$ has partition rank $1$ if $T(x_1,\dots,x_d) = g(x_I) h(x_{[d]\setminus I})$ for a nonempty proper $I \subsetneq [d]$, and slice rank $1$ if $\lvert I\rvert \in \{1, d-1\}$. Its zero-fiber set is $\mathcal{Z}(T) = \{(x_1,\dots,x_{d-1}) : T(x_1,\dots,x_{d-1},\cdot) \equiv 0\}$, with $\operatorname{bias}(T) = \lvert\mathcal{Z}(T)\rvert / \prod_{i=1}^{d-1} \lvert V_i\rvert$ and $\operatorname{ar}(T) = -\log_q \operatorname{bias}(T)$.

**Lemma 2.2 (Zero-box characterization of slice rank).** For any $3$-linear form $T \colon A \times B \times C \to \mathbb{F}_q$,

$$\operatorname{sr}(T) = \min\bigl\{\operatorname{codim}_A(U_1) + \operatorname{codim}_B(U_2) + \operatorname{codim}_C(U_3) : U_i \le V_i,\ T\rvert_{U_1 \times U_2 \times U_3} = 0\bigr\},$$

where $(V_1, V_2, V_3) = (A, B, C)$.

**Lemma 2.4 (Restriction monotonicity and subadditivity).** For $d$-linear forms $S, T$ and linear maps $\varphi_i$, $\operatorname{ar}(T \circ (\varphi_1 \times \cdots \times \varphi_d)) \le \operatorname{ar}(T)$ and $\operatorname{ar}(S + T) \le \operatorname{ar}(S) + \operatorname{ar}(T)$.

When $V_1 = \cdots = V_d = V$, $\tau(T) = \min\{\operatorname{codim}_V(U) : T\rvert_{U^d} = 0\}$ satisfies $\tau(T) \le \operatorname{sr}(T) \le 3\tau(T)$ at $d = 3$ and equals $\operatorname{qw}_{\mathrm{lin}}(C)$ for $C \in \operatorname{RM}(3, n)$.

### 2.2 Non-classical polynomials and the sharp bias inequality

A map $P \colon \mathbb{F}_p^n \to \mathbb{T}$ lies in $\operatorname{Poly}_{\le d}(\mathbb{F}_p^n \to \mathbb{T})$ if $\Delta_{h_1}\cdots\Delta_{h_{d+1}} P \equiv 0$, with top derivative $(\Delta_{h_1}\cdots\Delta_{h_d} P)(x) = \iota(T_P(h_1,\dots,h_d))/p \pmod 1$. Its functional rank $R_d(P)$ is the minimum $r$ such that $P = \Gamma(Q_1,\dots,Q_r)$ with $Q_i \in \operatorname{Poly}_{\le d-1}$, and its algebraic-atom rank $R_d^{\mathrm{atom}}(P)$ counts degree-$d$ rank-$1$ atoms modulo $\operatorname{Poly}_{\le d-1}$, so $R_d(P) \le 2R_d^{\mathrm{atom}}(P) + 1$.

**Lemma 2.6 (Sharp factor-$2^{d-1}$ bias inequality and Fourier converse).** For $P \in \operatorname{Poly}_{\le d}(\mathbb{F}_p^n \to \mathbb{T})$ ($d \ge 2$):
1. $\operatorname{ar}(T_P) \le 2^{d-1} b_{<d}(P) \le 2^{d-1} b(P)$.
2. If normalized factors lie in $\frac{1}{p^h}\mathbb{Z}/\mathbb{Z}$, then $b_{<d}(P) \le \frac{h}{2} R_d(P)$ and $\operatorname{ar}(T_P) \le 2^{d-2} h R_d(P)$.

#### Table 2: Summary of principal notation

| Symbol | Definition |
| --- | --- |
| $\operatorname{sr}(T), \operatorname{pr}(T)$ | Slice rank and partition rank of a $d$-linear form $T$ |
| $\operatorname{bias}(T), \operatorname{ar}(T)$ | Bias $\lvert\mathcal{Z}(T)\rvert/\prod_{i<d}\lvert V_i\rvert$ and analytic rank $-\log_q \operatorname{bias}(T)$ |
| $\operatorname{cover}(\mathcal{M})$ | Matrix-space compression cost $\min\{\operatorname{codim} U + \dim W : \forall A \in \mathcal{M},\ A(U) \subseteq W\}$ |
| $\tau(T), \operatorname{qw}_{\mathrm{lin}}(C)$ | Minimum codimension of $U \le V$ with $T\rvert_{U^d} = 0$, equal to linear quadratization width for $C \in \operatorname{RM}(3,n)$ |
| $\operatorname{Poly}_{\le d}(V \to \mathbb{T})$ | Non-classical polynomials on $V = \mathbb{F}_p^n$ annihilated by all $(d+1)$-fold differences $\Delta_{h_1}\cdots\Delta_{h_{d+1}}$ |
| $T_P$ | Symmetric $d$-linear top derivative $\Delta^d P = \iota(T_P)/p \pmod 1$ |
| $R_d(P), R_d^{\mathrm{atom}}(P)$ | Tao–Ziegler functional rank and algebraic-atom rank modulo $\operatorname{Poly}_{\le d-1}$ |
| $b(P), b_{<d}(P)$ | Ordinary bias $-\log_p \lvert\mathbb{E} e(P)\rvert$ and lower-degree correlation bias $-\log_p \max_{\deg Q < d} \lvert\mathbb{E} e(P-Q)\rvert$ |
| $A(f), M(f)$ | Normalized Fourier $\ell^1$ mass $\sum_\xi \lvert\widehat{f}(\xi)\rvert$ and Fourier $\ell^\infty$ norm $\max_\xi \lvert\widehat{f}(\xi)\rvert$ |
| $\Delta_{\min}(\mathcal{T}_W; N)$ | Minimal-rank dual-rail collision defect $N^2\lVert K_W\rVert_1 - N\lVert W\rVert_1 = N^3(A(f)-1)$ for $W = D_f H$ |

---

## 3. Universal Trilinear Bound and Average-Rank Matrix Compression

**Lemma 3.1 (Coordinate-free rank-sum inequality).** Over any field $\mathbb{F}$ and for all $A, B \in \operatorname{Hom}(Y, Z)$,

$$\operatorname{rank}(A + B) \ge \operatorname{rank}(A) + \operatorname{rank}(B) - \dim(\operatorname{im} A \cap \operatorname{im} B) - \dim(\operatorname{row} A \cap \operatorname{row} B).$$

**Theorem 3.2 (Sharp average-rank matrix compression).** For every linear subspace $\mathcal{M} \subseteq \operatorname{Hom}(Y, Z)$ over any finite field $\mathbb{F}_q$,

$$|\mathcal{M}| \cdot \operatorname{cover}(\mathcal{M}) \le 2 \sum_{A \in \mathcal{M}} \operatorname{rank}(A),$$

with equality over $\mathbb{F}_2$ for every diagonal code space $\mathcal{D}_{\mathcal{C}} = \{\operatorname{diag}(c) : c \in \mathcal{C}\} \subseteq \mathbb{F}_2^{n \times n}$ whose coordinate functionals are all nonvanishing on $\mathcal{C}$ (proved by choosing a reduced row-echelon basis $u_1, \dots, u_d$ of $U$ with pivot coordinates $i_1, \dots, i_d$ and picking $c^{(j)} \in \mathcal{C}$ with $(c^{(j)})_{i_j} = 1$, forcing $\dim W \ge d = \dim U$).

**Lemma 3.3 (Pure-integer weighted AM–GM).** For $M \ge 1$ and $u_1,\dots,u_M \in \mathbb{N}$, $M^M \prod_{i=1}^M u_i \le (\sum_{i=1}^M u_i)^M$, strict whenever the $u_i$ are not all equal.

Combining Theorem 3.2, zero-box double counting, and Lemma 3.3 proves $|Z|^3 q^{\operatorname{sr}(T)} \le (|A|\,|B|)^3$, strict for every $T \neq 0$ (Theorem 1.1).

---

## 4. Alternating Forms, Symmetric Flags, and Sharp Small-Format Bounds

**Proposition 4.1 (Symmetric flag lower bound).** Every symmetric or alternating $3$-form $T \colon V^3 \to \mathbb{F}_q$ admits a nested optimal zero box $A \subseteq B \subseteq C \le V$, and if $\rho_{\min}(T) \ge 1$ then $\operatorname{sr}(T) \ge \min\{n,\; \tau(T) + \rho_{\min}(T)\}$.

**Theorem 4.2 (Tripartite slice-rank equality).** If $S$ is the alternating $3$-form on $V = A \oplus B \oplus C$ supported on permutations of $(A, B, C)$ whose restriction to $A \times B \times C$ is $T$, then $\operatorname{sr}(S) = 3\tau(S) = 3\operatorname{sr}(T)$. For tripartite Boolean cubics, $\operatorname{qw}_{\mathrm{lin}}(C) \le \operatorname{ar}(T_C) \le 4b(C/2)$.

**Proposition 4.3 (Minimal alternating separation in dimension $7$).** On $\mathbb{F}_2^7$, $C_{O_{7.10}}(x) = x_1 x_2 x_3 + x_1 x_4 x_5 + x_1 x_6 x_7 + x_2 x_4 x_6 + x_3 x_5 x_7$ has $\tau(T) = 3$, $\rho_{\min}(T) = 4$, $\operatorname{sr}(T) = 7 < 9 = 3\tau(T)$, and $\operatorname{bias}(T) = 95/2048$.

**Proposition 4.4 (Random alternating collapse).** Over any $\mathbb{F}_q$ and sufficiently large $n$, there exists $T \in \Lambda^3(\mathbb{F}_q^n)^*$ with $\tau(T) \ge n - \lceil \sqrt{6n} \rceil - 2$ and $1 \le \operatorname{sr}(T)/\tau(T) \le 1 + O(n^{-1/2})$.

**Fact 1 (Exact small-format binary extremal census).** Zero-float enumeration certifies: (i) across all $256$ binary $2\times 2\times 2$ and all $134{,}217{,}728$ binary $3\times 3\times 3$ tensors (reduced to $28$ second-slice stabilizer representative classes covering all $r_{\max} \in \{2, 3\}$ tensors with Burnside sums $2352/168 = 14$ and $1344/96 = 14$, scanning $9{,}144$ triples, together with the nonzero $r_{\max} = 1$ regime where $\operatorname{sr} = 1$ and $\operatorname{bias} \le 3/4$, alongside the zero tensor $T = 0$), maximum bias at slice rank $r \in \{1,2,3\}$ is $(3/4)^r$ with ratio $2.409421$; (ii) across all $20$ nonzero $\mathrm{GL}_n(\mathbb{F}_2)$-orbits of alternating $3$-forms ($n \le 7$, Burnside counts $1, 1, 2, 5, 11$ certified complete by pairwise distinct contraction-rank histograms), $19$ obey $\operatorname{sr} = 3\operatorname{qw}_{\mathrm{lin}}$ and $O_{7.10}$ is unique with $7 < 9$, maximum $\operatorname{sr}/\operatorname{ar} = 1.947333$, maximum $\operatorname{qw}_{\mathrm{lin}}/\operatorname{ar} = 0.677179$; (iii) Golay cubics $g_{22}$ ($n=10$: $\operatorname{qw}_{\mathrm{lin}}=4$, $\alpha_3=6$, $\operatorname{bias}=107/8192$, $\operatorname{ar}\approx 6.258533$, $A=815/32$) and $G_{24}$ ($n=11$: $\operatorname{bias}=1807/262144$, $\operatorname{ar}\approx 7.180619$, $A=467/16$).

#### Table 3: Exact trilinear extremal ratios across finite fields $\mathbb{F}_q$ and structured binary tensors

| Tensor family / field | $\operatorname{sr}(T)$ | Exact $\operatorname{bias}(T)$ | $\operatorname{ar}(T)$ | $\operatorname{sr}(T)/\operatorname{ar}(T)$ |
| --- | --- | --- | --- | --- |
| $D_m$ over $\mathbb{F}_2$ | $m$ | $(3/4)^m$ | $0.415037\,m$ | $2.409421$ |
| $D_m$ over $\mathbb{F}_3$ | $m$ | $(5/9)^m$ | $0.535026\,m$ | $1.869066$ |
| $D_m$ over $\mathbb{F}_4$ | $m$ | $(7/16)^m$ | $0.596323\,m$ | $1.676945$ |
| $D_m$ over $\mathbb{F}_5$ | $m$ | $(9/25)^m$ | $0.634788\,m$ | $1.575330$ |
| $\det_3^{\oplus m}$ over $\mathbb{F}_2$ | $3m$ | $(11/32)^m$ | $1.540568\,m$ | $1.947333$ |
| $\det_3^{\oplus m}$ over $\mathbb{F}_3$ | $3m$ | $(35/243)^m$ | $1.763783\,m$ | $1.700890$ |
| $\det_3^{\oplus m}$ over $\mathbb{F}_5$ | $3m$ | $(149/3125)^m$ | $1.890873\,m$ | $1.586568$ |
| $\det_3^{\oplus m}$ as $q \to \infty$ | $3m$ | $(q^{-2} + O(q^{-3}))^m$ | $(2 - o(1))m$ | $1.500000$ |
| $\mathrm{MatMul}\langle 2,2,2\rangle$ over $\mathbb{F}_2$ | $4$ | $29/128$ | $2.142019$ | $1.867397$ |
| $O_{7.10}$ alternating over $\mathbb{F}_2$ | $7$ | $95/2048$ | $4.430144$ | $1.580084$ |

---

## 5. Self-Contained Explicit Partition-Rank Bound for Order-Four Tensors

For $T \colon X \times Y \times Z \times W \to \mathbb{F}_q$ with bilinear matrix map $M(x, y) \colon Z \to W^*$ and $a = \operatorname{ar}(T)$:

- **Lemma 5.1 (Gibbs resampling):** $\mathbb{E}[f] \le a$, $\mathbb{E}[b] \le a$, and $\mathbb{E}[c] \le a$, with compression $e + \ell \le 2b$ from Theorem 3.2.
- **Lemma 5.2 (Uniformization):** $\operatorname{rank} M(x, y) \le B_0 = 4(\ell + c)$ on $\{L(x, y) = 0\} \subseteq H \times Y_0$.
- **Lemmas 5.3–5.4 (Projective relative Schur complement over $\mathbb{P}^1(\mathbb{F}_q)$):** Homogenizing the three Schur curves over $\mathbb{P}^1(\mathbb{F}_q)$ gives projective determinantal rank excess $g - r \le \frac{dr}{q + 1 - d}$, yielding $\operatorname{pr}(T - T') \le 4t$ and $\operatorname{rank} M'(x, y) \le (\frac{2}{q} + \frac{2}{q-1}) B$. Over $\mathbb{F}_{16}$, $\delta = \frac{2}{16} + \frac{2}{15} = \frac{31}{120}$, and $7$ steps give $B_7 = (31/120)^7 B_0$ at cost $f + e + 14\ell + 4\Sigma_7 B_0$ where $\Sigma_7 = \sum_{j=0}^6 (31/120)^j = \frac{4{,}025{,}736{,}712{,}201}{2{,}985{,}984{,}000{,}000}$.
- **Proposition 5.5 (Projective kernel interpolation):** Including $v_\infty \in \ker L_x$ in $\sum_s v_s = P_1 y$, $v_\infty + \sum_s s v_s = P_0 y$ bounds $\operatorname{codim}_Y(G_x) \le \ell/q$ and yields $\operatorname{ar}(S') \le \frac{\ell}{q} + (q + 1) B_7$.
- **Exact rational contraction over $\mathbb{F}_{16}$:** $\mathbb{E}[K]/a \le 33 + 48\Sigma_7 = \frac{6{,}078{,}600{,}712{,}201}{62{,}208{,}000{,}000}$ and $\mathbb{E}[\operatorname{ar}(S')]/a \le \rho = \frac{1}{8} + 204(31/120)^7 = \frac{4{,}200{,}194{,}439{,}887}{29{,}859{,}840{,}000{,}000}$, giving
  $$(33 + 48\Sigma_7) + 114\rho = \frac{566{,}091{,}751{,}333{,}933}{4{,}976{,}640{,}000{,}000} < 114$$
  with strict positive margin $1{,}245{,}208{,}666{,}067 / 4{,}976{,}640{,}000{,}000$. Well-founded induction on $|X||Y||Z| - |\mathcal{Z}(T)|$ proves $\operatorname{pr}_{\mathbb{F}_{16}}(T) \le 114\,\operatorname{ar}_{\mathbb{F}_{16}}(T)$.
- **Rank-$24$ triple-multiplication descent $\mathbb{F}_{16} \to \mathbb{F}_2$:** $\operatorname{ar}_{\mathbb{F}_{16}}(T_K) \le 6\,\operatorname{ar}_{\mathbb{F}_2}(T)$ and $\operatorname{pr}_{\mathbb{F}_2}(T) \le 4\operatorname{pr}_{\mathbb{F}_{16}}(T_K) \le 2736\,\operatorname{ar}_{\mathbb{F}_2}(T)$.

---

## 6. Linear Non-Classical Cubic Strength–Bias in Characteristics Two and Three

**Lemma 6.1 (Binary telescoping and zero carry leakage).** For $P \in \operatorname{Poly}_{\le d}(\mathbb{F}_2^n \to \mathbb{T})$ and a codimension-$k$ subspace $U$ with projection $\pi \colon V \to U$, $P(x) = P(\pi x) + \sum_{i=1}^k \iota(\ell_i(x))(\Delta_{v_i} P)(L_i x)$, and every $\iota(\ell) g$ with $g \in \operatorname{Poly}_{\le d-1}$, $2^d g(0) = 0$ lies strictly in $\operatorname{Poly}_{\le d}(\mathbb{F}_2^n \to \mathbb{T})$ (since $2^{d-1}\Delta_h g = (-1)^{d-1}\Delta_h^d g = 0$).

**Theorem 6.2 (Binary non-classical cubics, $d = 3, p = 2$).** Every $P \in \operatorname{Poly}_{\le 3}(\mathbb{F}_2^n \to \frac{1}{8}\mathbb{Z}/\mathbb{Z})$ obeys $\frac{1}{4}\operatorname{ar}(T_P) \le R_3(P) \le 2\tau(T_P) + 1 \le 6\,\operatorname{ar}(T_P) + 1 \le 24\,b(P) + 1$ and $R_3^{\mathrm{atom}}(P) \le \tau(T_P) \le 3\,\operatorname{ar}(T_P) \le 12\,b(P)$ directly from binary telescoping. Moreover, since $M_P(a, c) = T_P(a, a, c)$ is bilinear over $\mathbb{F}_2$, restricting $a \mapsto M_P(a, \cdot)$ to $U$ has image in $\operatorname{span}\{w_1, \dots, w_{r_3}\}$, giving $\operatorname{rank}_{\mathbb{F}_2}(M_P) \le \operatorname{sr}(T_P)$ and Albert reduction to a classical cubic residual with $\operatorname{qw}_{\mathrm{lin}}(C_{\mathrm{res}}) \le 2\operatorname{sr}(T_P)$.

**Theorem 6.3 (Ternary non-classical cubics, $d = 3, p = 3$).** For $P \in \operatorname{Poly}_{\le 3}(\mathbb{F}_3^n \to \mathbb{T})$ with $P(0) = 0$, $L_P(a) = -T_P(a,a,a)$ is linear, $P - \frac{1}{9}\iota(L_P)$ is classical cubic, and $\frac{1}{2}\operatorname{ar}(T_P) \le R_3(P) \le 2\tau(T_P) + 1 \le 6\,\operatorname{ar}(T_P) + 1 \le 24\,b(P) + 1$ using only classical lower-degree factors, with $R_3^{\mathrm{atom}}(P) \le \tau(T_P) + 1$.

---

## 7. Linear-Cost Binary Quartic Integration and the $S_4$ Obstruction

**Lemma 7.1 (Amortized three-pairing relation elimination).** If $A + B + C = 0$ on $(\mathbb{F}_2^n)^4$ with flattening ranks $a = \operatorname{rank}_{12|34}(A)$, $b = \operatorname{rank}_{13|24}(B)$, $c = \operatorname{rank}_{14|23}(C)$, there exists $U \le \mathbb{F}_2^n$ with $\operatorname{codim}(U) \le a + b + c$ and $A\rvert_{U^4} = B\rvert_{U^4} = C\rvert_{U^4} = 0$.

**Proposition 7.2 (Two-generator $S_4$-equivariance and alternating reduction).** For a symmetric $4$-form $T$ of partition rank $r = l + m$, relabeling modes so $a \le b, c$ ($a \le m/3$), contracting fixed slot $3$ for $\sigma_1 = (12)$ (cost $\le 2a + b + c \le \frac{4}{3}m$), applying Lemma 7.1 to $\sigma_2 = (1234)$ (cost $\le 2m$), and killing the $t$ linear diagonals $B_i(x,x) = 0$ produces $U \le V$ with $k = \operatorname{codim}(U) \le l + \frac{10}{3}m + t$ and $3t \le m$ on which

$$T\rvert_{U^4} = \sum_{i=1}^t c_{ii} \operatorname{Pf}_2(B_i) + \sum_{1 \le i < j \le t} c_{ij} \operatorname{Sym}_{2|2}(B_i, B_j).$$

**Lemma 7.3 (Divided-square primitive and single-bit collapse).** For an alternating form $B = \Delta^2 q$, $\Delta^4(\iota(q)/4) = \frac{1}{2}\iota(\operatorname{Pf}_2(B)) \pmod 1$, and $\frac{\iota(q_1)}{4} + \frac{\iota(q_2)}{4} \equiv \frac{\iota(q_1 \oplus q_2)}{4} + \frac{1}{2}\iota(q_1 q_2) \pmod 1$.

**Theorem 7.4 (Linear binary quartic integration).** Every $P \in \operatorname{Poly}_{\le 4}(\mathbb{F}_2^n \to \frac{1}{16}\mathbb{Z}/\mathbb{Z})$ admits an explicit zero-carry-leakage representation with $k \le \frac{11}{3}\operatorname{pr}_{\mathbb{F}_2}(T_P)$, $R_4(P) \le 2k + t + 1 \le \frac{23}{3}\operatorname{pr}_{\mathbb{F}_2}(T_P) + 1$, and $R_4^{\mathrm{atom}}(P) \le k + \varepsilon + \lfloor t/2 \rfloor \le \frac{23}{6}\operatorname{pr}_{\mathbb{F}_2}(T_P) + 1$.

**Corollary 7.5.** Self-contained: $\frac{1}{12}\operatorname{ar}_{\mathbb{F}_2}(T_P) \le R_4(P) \le 20976\,\operatorname{ar}_{\mathbb{F}_2}(T_P) + 1 \le 167808\,b(P) + 1$. Modular three-tier plug-in: polynomial, quasi-linear, or uniform linear $\operatorname{pr}_{\mathbb{F}_2}$ bounds yield $O(s^{O(1)})$, $O(s\log(s+1))$, and $\frac{184}{3} C_4 s + 1$.

**Proposition 7.6 (Linear classical Schmidt strength lower bound for $S_4$).** Any classical product decomposition $F \equiv \sum_{j=1}^l \ell_j C_j + \sum_{i=1}^m Q_i R_i \pmod{\operatorname{RM}(3,n)}$ with $\deg \ell_j \le 1$, $\deg Q_i, \deg R_i \le 2$, $\deg C_j \le 3$, and $\Delta^4 F = \operatorname{Pf}_2(B)$ satisfies $l + m \ge \frac{1}{4}\operatorname{rank}(B) - \frac{1}{2}$, whereas $R_4(S_4/2) = 1$ for $n \ge 4$, $\lvert\mathbb{E}(-1)^{S_4}\rvert \le 2\cos(\pi/8)^n$ (vanishing identically at $n \equiv 7 \pmod 8$), and for even $n = 2m$ (where $B = B_{S_2}$ is nondegenerate alternating on $N = 2^{2m}$ points) $\operatorname{bias}(\operatorname{Pf}_2(B)) = (N^2 + 35N - 28)/(8N^2) \to 1/8$.

**Proposition 7.7 (Local quadratic-product splitting).** If $Q_1 \wedge Q_2 = 0$ in $\Lambda^4(\mathbb{F}_2^n)^*$, then $\operatorname{qw}_{\mathrm{lin}}(q_1 q_2 \bmod \operatorname{RM}(2,n)) \le 2$. For cyclotomic phase sums $S \neq 0$, $|\mathbb{E} e(P)| \ge p^{v_\pi(S)/2}|V|^{-\varphi/2}$ holds whenever $p^e > 2$ (and $|\mathbb{E} e(P)| \ge 2^{v_2(S)}/|V|$ for $p^e = 2$).

#### Table 4: Intrinsic $S_4$ invariants (top 4 rows) and representative constructive integration witnesses on $\mathbb{F}_2^6$ (bottom 4 rows, supplied input $r$ and constructed counts)

| Instance | Depth | $\operatorname{pr}$ / input $r$ | $(k, t, \varepsilon, s')$ | Atoms | Factors | Exact bias $\lvert\mathbb{E} e(P)\rvert$ |
| --- | --- | --- | --- | --- | --- | --- |
| $S_4$ ($n = 4$) | $1/2$ | $3$ | $(0, 1, 1, 0)$ | $1$ | $1$ | $7/8$ |
| $S_4$ ($n = 6$) | $1/2$ | $3$ | $(0, 1, 1, 0)$ | $1$ | $1$ | $5/16$ |
| $S_4$ ($n = 7$) | $1/2$ | $3$ | $(0, 1, 1, 0)$ | $1$ | $1$ | $0$ |
| $S_4$ ($n = 8$) | $1/2$ | $3$ | $(0, 1, 1, 0)$ | $1$ | $1$ | $17/64$ |
| $\mathrm{cl\_S4 + nonsym\_gauge}$ | $1/2$ | $9$ | $(2, 1, 1, 0)$ | $3$ | $6$ | $5/16$ |
| $\mathrm{ALL4DEPTH\_S4+CCS+CT+R4}$ | $1/16$ | $7$ | $(1, 1, 1, 0)$ | $2$ | $4$ | nonzero |
| $\mathrm{ALL4DEPTH\_2xDivSq\_collapse}$ | $1/16$ | $11$ | $(2, 2, 1, 1)$ | $4$ | $7$ | nonzero |
| $\mathrm{S4 + \frac{1}{16}\lvert x_0\rvert\_inside\_22}$ | $1/16$ | $6$ | $(1, 1, 1, 0)$ | $2$ | $4$ | nonzero |

---

## 8. Exact Derivative Spectral Identity and Collision-Defect Bridge

**Lemma 8.1 (Exact spectrum of non-classical quadratics).** For every $Q \in \operatorname{Poly}_{\le 2}(\mathbb{F}_p^n \to \mathbb{T})$ with polar $B_Q$ of rank $r$ (allowing non-alternating $B_Q$ at $p = 2$), $A(e(Q)) = p^{r/2}$ and $M(e(Q)) = p^{-r/2}$.

*Proof of Theorem 1.4.* Applying Lemma 8.1 to $Q_{\mathbf{h}} = \Delta_{h_1}\cdots\Delta_{h_{d-2}} P$ gives $A(e(Q_{\mathbf{h}}))^{-2} = p^{-\operatorname{rank} T_P(\mathbf{h},\cdot,\cdot)}$, and averaging over $\mathbf{h}$ proves $p^{-\operatorname{ar}(T_P)} = \mathbb{E}_{\mathbf{h}} A(e(Q_{\mathbf{h}}))^{-2}$. For $W = D_f H$ on $\mathbb{F}_2^n$, $K_W^{(23)}(u, x) = (-1)^{u \cdot x}(HW)_{u, x}$ obeys $\|K_W^{(23)}\|_1 = N\|K_W\|_1$ and $\Delta_{\min}(\mathcal{T}_W; N) = N^2\|K_W\|_1 - N\|W\|_1 = N^3(A(f) - 1)$, giving the exact collision-defect bridge. For $f = (-1)^{C+Q}$, Parseval and Hölder give $1 = (\sum_\xi |\widehat{f}(\xi)|^2)^3 \le A(f)^2 \|f\|_{U^2}^4 \le A(f)^2 2^{-\operatorname{ar}(T_C)}$, hence $\log_2 A((-1)^C) \ge \frac{1}{2}\operatorname{ar}(T_C)$; combining with $A(e(P)) \ge p^{2^{1-d}\max_{\mathbf{h}}\operatorname{rank} T_P(\mathbf{h})}$ yields the combined lower bound. $\square$

**Proposition 8.2 (Separation I).** For every $m \ge 1$ and every nondegenerate binary quadratic form $Q_m$ on $\mathbb{F}_2^{2m}$, on $\mathbb{F}_2^{2m+2}$, $P_m(t,y,x) = \frac{1}{2}\iota(t(y + Q_m(x)))$ has $M(f_m) = 1/2$, $A(f_m) = 1 + 2^m$, $R_3(P_m) = 1$, $\tau = 1$, and $\operatorname{sr} = 3$ (lower bound by restriction to $\det_3$).

**Proposition 8.3 (Separation II).** On $\mathbb{F}_2^m \times \mathbb{F}_2^m$, $f_C(x,y) = (-1)^{x\cdot y + C(x)}$ has $|\widehat{f}_C(u,v)| = 2^{-m}$, $A(f_C) = 2^m$, $M(f_C) = 2^{-m}$ for every cubic $C$, while $\operatorname{ar}(T_{x\cdot y + C(x)}) = \operatorname{ar}(T_C)$ ranges from $0$ to $\Omega(m)$.

---

## 9. Scope Boundaries and Open Problems

1. *Exact extremal trilinear constants:* $2.409420\ldots \le C_2^{\mathrm{asym}} \le 3$, $1.947333\ldots \le C_2^{\mathrm{alt}} \le 3$, $1.869066\ldots \le C_3^{\mathrm{asym}} \le 3$.
2. *Higher degree and ternary quartics:* explicit black-box-free partition rank at $d = 5$ and linear non-classical integration at $(d = 4, p = 3)$ (first characteristic-$3$ degree with multi-atom non-classical obstruction beyond one-atom linear elimination) and $(d = 5, p = 2)$.
3. *General $U^5(\mathbb{F}_2^n)$ inverse theorem* beyond tower-type bounds for arbitrary $1$-bounded functions (Theorem 1.3 resolves explicit linear strength–bias for binary quartic phases, i.e., their $U^4$-structure).
4. *Complex dual-rail collision defect* connecting complex Fourier $\ell^1$ mass to physical dual-rail collision-defect semantics for non-real complex phases.

### Tool-use disclosure

Automated computational and proof-checking tools were used to enumerate small-dimension tensor orbits, run exact rational and cyclotomic verifications, assist with Lean 4 formalization, and check manuscript typography and numerical consistency. All mathematical definitions, theorem statements, proofs, and final editorial judgments were reviewed and verified by the author, who takes full responsibility for the contents of this paper.

---

## Appendix A. Artifact Map and Verification Crosswalk

All formal proofs are checked in core Lean 4 (`leanprover/lean4:v4.35.0`) across nine submodules plus the root import file ($13{,}716$ lines in total) with zero external libraries, zero `sorry`, zero `native_decide`, zero custom axioms, and zero occurrences of `Classical.choice` across all $2{,}364$ environment declarations ($788$ listed public declarations: $534$ theorems and $254$ definitions and types; axiom profile $258$ axiom-free, $57$ `[propext]`, $38$ `[Quot.sound]`, and $435$ `[propext, Quot.sound]`).

| Manuscript result | Module | Declarations / scripts | Status | Ax. |
| --- | --- | --- | --- | --- |
| Lemma 3.3 | `FinFieldCore` | `amgm_nat`, `amgm_nat_strict`, `weighted_amgm_nat_strict` | K | PQ |
| Lemma 3.1, Thm. 3.2 | `MatrixCoverAvg` | `rank_sum_overlaps`, `matrix_space_cover_avg`, `buildMatrixCover_spec` | K+T | PQ |
| Thm. 1.1 (universal bound) | `SliceAnalytic3` | `grand_theorem_b1_constructive`, `grand_theorem_b1_sr_le_3ar`, `grand_theorem_b1_strict` | K | PQ |
| Prop. 4.1 | `Sharp3x3x3` | `symmetric_flag_zero_box`, `symmetric_sr_ge_min_tau_rho` | K | PQ |
| Thm. 4.2 | `SliceAnalytic3` | `qw_lin_le_sr`, `sr_le_three_qw_lin`, `qw_lin_lt_three_ar` | K+T | 0, PQ |
| Prop. 4.3 | `Sharp3x3x3` | `o710_has_qw_lin_3`, `o710_not_qw_lin_2`, `o710_min_nonzero_rank_ge_4`, `o710_has_rank_4_slice`, `o710_sr_eq_7_lt_9` | K | PQ |
| Thm. 1.1 ($3\times 3\times 3$) | `Sharp3x3x3` | `diag3_zeroCount`, `det3Tensor_zeroCount`, `sharp_3x3x3_all_fq_of_regimes`, `sharp_3x3x3_crossover_witness` | K+T | 0, PQ |
| Thm. 1.2 ($\mathbb{F}_{16}$) | `Order4Schur` | `gibbs_first_slot_exact`, `schur_uv_exact`, `proj_poly_minor_excess_bound`, `seven_step_decay_f16`, `kernel_interp_f16`, `quarticBudget_exact_margin`, `quarticBudget_114_optimal`, `order4_f16_wf_induction` | K+T | 0, PQ |
| Thm. 1.2 ($\mathbb{F}_2$) | `F16Descent` | `f4Triple_rank6_exact`, `f16Triple_rank24_exact`, `pr4_descent_f16_to_f2`, `analytic_rank_ext_f16_nat`, `order4_f2_pr_le_2736_ar_nat` | K+T | PQ |
| Lemma 2.6, Lemma 6.1 | `NonClassicalPoly` | `deltaPhase_f2_self_twice`, `hasTZDeg_iotaMulF2`, `binary_telescoping`, `sharp_bias_to_ar_d3_nat`, `sharp_bias_to_ar_d4_nat` | K+T | P, PQ |
| Thm. 6.2, Thm. 6.3 | `NonClassicalPoly` | `nonclassical_cubic_f2_decomp`, `nonclassical_cubic_f2_atom_le_tau`, `albert_image_containment_rank_le`, `cubic_rank_budget_nat`, `ternary_one_atom_elimination` | K+T | PQ |
| Lemma 7.1–Thm. 7.4 | `QuarticIntegration` | `lemma7_amortized_codim`, `lemma7_transposition_kernel_vanishing`, `s4_two_gen_equivariance`, `lemma8_divided_square_primitive`, `single_bit_quarter_collapse`, `quartic_telescoping_phase16`, `quartic_rank_bounds_nat` | K+T | 0, PQ |
| Cor. 7.5, Prop. 7.6 | `QuarticIntegration` | `grand_thm_B3_cleared_ar_nat`, `grand_thm_B3_cleared_bias_nat`, `s4_single_factor_extract`, `s4_exact_nonclassical_rank_one`, `s4_classical_strength_lower_bound` | K+T | P, PQ |
| Lemma 8.1, Thm. 1.4 | `WeylDefectBridge` | `grand_theorem_b4_deriv_spectral_id`, `grand_theorem_b4_weyl_defect_bridge`, `grand_theorem_b4_combined_lower_bound` | K+T | PQ |
| Prop. 8.2, Prop. 8.3 | `WeylDefectBridge` | `sepBentTensor_qw_lin_le_1`, `sepBentTensor_sr_le_3`, `sepBentCubic_isCubicWithTensor`, `sepBentCubic_walsh_exact`, `sepBentCubic_fourierL1Num`, `sepMaskCubic_fourierL1Num`, `sepMaskCubic_walsh_abs` | K+T | PQ |
| Fact 1 | `verification/` | `verify_3x3x3_and_extremal.py` | R | n/a |

### Explicit `K+T` scope and textual obligations

- `SliceAnalytic3` / `MatrixCoverAvg`: zero-box slice rank is used constructively; Theorem 1.1 universal bound and strictness and $|\mathcal{M}|\operatorname{cover}(\mathcal{M}) \le 2\sum\operatorname{rank}$ are unconditional in `K`, while diagonal-code sharpness is proved in Section 3.
- `Sharp3x3x3`: `diag3_zeroCount` and `det3Tensor_zeroCount` prove exact zero counts over all $\mathbb{F}_q$ and `sharp_3x3x3_all_fq_of_regimes` closes the arithmetic given the three-regime hypothesis `hreg` (whose second disjunct directly bounds $|Z| \le (2q-1)^3$), while all-field $\operatorname{sr}=3$ proofs for $D_3$ and $\det_3$ and the projective root-count derivation of `hreg` are in Section 4. All Proposition 4.3 invariants (including $\rho_{\min} = 4$ via `o710_min_nonzero_rank_ge_4` and `o710_has_rank_4_slice`) are unconditional `K`.
- `Order4Schur` / `F16Descent`: `proj_poly_minor_excess_bound`, `kernel_interp_f16`, `lemma5_schur_correction_pr4`, and `uniformization_two_stage_nat` prove the arithmetic/list closures of the geometric steps proved in Section 5; `order4_f16_wf_induction` and `order4_f2_pr_le_2736_ar_nat` take the assembled one-step contraction `hstep` as a hypothesis, while `F16Descent` proves the rank-$24$ descent $\mathbb{F}_{16} \to \mathbb{F}_2$ unconditionally.
- `NonClassicalPoly` / `QuarticIntegration`: `s4_classical_strength_lower_bound` assumes the pre-eliminated kernel matrix $L$ and quadratic vanishing identity `hA_zero` proved in Proposition 7.6. For general non-classical phases with irrational $|S(P)|^2$, the natural-number cleared-denominator theorems `sharp_bias_to_ar_d3_nat`, `sharp_bias_to_ar_d4_nat`, and `grand_thm_B3_cleared_bias_nat` extend by scaling $N' = DN$, $Z' = D^3 Z$, $S'_2 = \lfloor D^2 |S(P)|^2 \rfloor$, dividing by the matching power of $D$, and letting $D \to \infty$.
- `WeylDefectBridge`: `sepBentCubic_isCubicWithTensor` identifies `sepBentTensor m` as the exact alternating third-derivative tensor of `sepBentCubic m` for all $m$, and `collisionDefectNum` uses the closed-form identity $N^3(A(f)-1)$; general $(d, p)$ phases, $\operatorname{sr}(T_{P_m}) \ge 3$ ($m \ge 1$), and the $\operatorname{ar}(T_C) = \Omega(m)$ family in Proposition 8.3 are proved in Section 8.

### Exact replay suite and clean-room rebuild

Six standalone zero-float, zero-`assert` stdlib Python scripts in `verification/` produce `verification/certificates/fact_summary.json` ($1{,}620$ fact leaf fields / $1{,}650$ total JSON leaves), independently reproduced 100% recursively by `verification/independent/rebuild_facts.py`:

| Script | Certified scope |
| --- | --- |
| `verify_matrix_cover_and_3ar.py` | Rank-sum inequality, average-rank compression ($20$ canonical + $120$ random spaces), constructive zero-box checks |
| `verify_3x3x3_and_extremal.py` | $2^{27}$ binary $3\times 3\times 3$ census ($28$ orbits, Burnside sums $2352/168=14$ and $1344/96=14$, $9{,}144$ triples, nonzero $r_{\max}=1$), $\mathbb{F}_q$ crossover ($q=2\dots 11$), Burnside-complete $n\le 7$ alternating orbits ($1,1,2,5,11$), $O_{7.10}$, Golay $g_{22}, G_{24}$ |
| `verify_order4_f16_descent.py` | Gibbs resampling, exhaustive uniformization ($21{,}301$ checks), non-degenerate $6\times 6$ and $17\times 17$ projective Schur witness families over $\mathbb{P}^1(\mathbb{F}_{16})$, projective kernel interpolation, exact rational budget $< 114$, and $4{,}096$ $\mathbb{F}_{16}$ triple products |
| `verify_nonclassical_d3_p23.py` | Exact $\mathbb{Z}[\zeta_8]$ ($27$ cases) and $\mathbb{Z}[\zeta_9]$ ($23$ cases) engines, Albert and $1$-atom decompositions, $S_3^{(3)}$ lift ($351$ points) |
| `verify_nonclassical_d4_p2.py` | Exact $\mathbb{Z}[\zeta_{16}]$ engine, $3{,}136$ pairing-permutation covariance checks, three-pairing elimination, $\frac{23}{3}r+1$ fusion & zero carry leakage across $7$ witnesses on $\mathbb{F}_2^6$, intrinsic $\operatorname{pr}(T_{S_4})=3$, and $S_4$ ($n=4\dots 14$) |
| `verify_weyl_defect_bridge.py` | Derivative spectral identity across $4{,}888$ binary cubic derivatives, $8$ quartics ($2{,}048$ derivatives), $3$ ternary cubics, combined $\log_2 A$ bound, and both separations certified from evaluated phases |

### Reproduction commands

Release publishing with `paper/build_paper.py --lint` verifies the pinned SHA-256 digest of `lint_paper_prose` 1.0.0 before execution.

```bash
cd lean/lowcharrank && lake build && lake env lean axcheck.lean
cd ../..
PYTHONOPTIMIZE=1 python -B -X utf8 -W error verification/run_all.py --verify
PYTHONOPTIMIZE=1 python -B -X utf8 -W error verification/independent/rebuild_facts.py
python -B -X utf8 paper/verify_paper_numbers.py --mutate
python -B -X utf8 paper/build_paper.py --self-test
python -B -X utf8 paper/build_paper.py --compile-only
```
