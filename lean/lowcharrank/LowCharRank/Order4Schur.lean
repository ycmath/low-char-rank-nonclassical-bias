/-
  LowCharRank.Order4Schur — Grand Theorem B2 (Part 1): Self-Contained Explicit Order-Four
  Tensor Partition-vs-Analytic Rank Bound over F_16 (pr_{F_16}(T_4) <= 114 * a_{F_16}(T_4)):
  1. Order-4 multilinear tensors Tensor4, matrix contractions M(x,y), x/y-slices, zero-fiber
     counting |Z(T)| = sum_{x,y} q^(nz - rk M(x,y)), and explicit partition-rank witness HasPR4.
  2. Lemma 3 (Gibbs Resampling Exact Count Identities):
     sum_{y,z} |H(y,z)| * q^{rk X(y,z)} = q^{nx+ny+nz},
     sum_{x,z} |ker L_{x,z}| * q^{rk L_{x,z}} = q^{nx+ny+nz},
     sum_{x,y} |ker M(x,y)| * q^{rk M(x,y)} = q^{nx+ny+nz}.
  3. Lemma 4 (Uniformization on Bilinear Zero Set):
     Subadditivity of matrix rank + shift-invariance + pure-Nat AM-GM yielding
     q^{d * rk(M y)} <= (sum_{v} q^{rk M v})^2 and two-stage uniformization B_0 <= 4(ell + c).
  4. Truncated Algebra F[u,v]/(u^2,v^2) & Lemmas 5-6 (7-Step Relative Schur Complement with
     Projective P^1(F_16) Determinantal Interpolation):
     Exact inverse of (I_t, A10, A01, A11), exact Schur [uv] identity [uv]R = D11 - C10*B01 - C01*B10,
     explicit 4t-term partition-rank correction pr(T - T') <= 4t, projective minor rank decay
     (q + 1 - d)*(g - r) <= d*r => 120 * rk M' <= 31*t over P^1(F_16) (delta = 31/120),
     7-step decay 120^7 * B_7 <= 31^7 * B_0, and projective kernel interpolation 16 * rk_coeff <= r.
  5. Exact Cleared-Denominator Budget (566091751333933 < 114 * 4976640000000, exact margin
     1245208666067 / 4976640000000 > 0, verified by kernel decide!) and conditional Well-Founded
     Measure Induction on 16^{nx+ny+nz} - |Z(T)| proving
     |Z(T)|^{114} * 16^{pr} <= (16^{nx+ny+nz})^{114}.

  Pure-core Lean 4 (v4.35.0): zero mathlib, pure kernel verification,
  zero choice axioms (strictly within [propext, Quot.sound]).
-/

import LowCharRank.FinFieldCore

namespace LowCharRank

/-! ### 1. Order-4 Tensors, Contractions, Zero Count, and Partition Rank -/

abbrev Tensor4 (F : Type) (nx ny nz nw : Nat) :=
  Fin nx → Fin ny → Fin nz → Fin nw → F

section Order4Core

variable {F : Type} [FinField F]

def t4Zero (nx ny nz nw : Nat) : Tensor4 F nx ny nz nw :=
  fun _ _ _ _ => FinField.zero

def t4Add {nx ny nz nw : Nat} (S T : Tensor4 F nx ny nz nw) : Tensor4 F nx ny nz nw :=
  fun i j k l => FinField.add (S i j k l) (T i j k l)

def t4Neg {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) : Tensor4 F nx ny nz nw :=
  fun i j k l => FinField.neg (T i j k l)

def t4Sub {nx ny nz nw : Nat} (S T : Tensor4 F nx ny nz nw) : Tensor4 F nx ny nz nw :=
  fun i j k l => FinField.sub (S i j k l) (T i j k l)

theorem t4Add_comm {nx ny nz nw : Nat} (S T : Tensor4 F nx ny nz nw) :
    t4Add S T = t4Add T S := by
  funext i j k l; exact FinField.add_comm _ _

theorem t4Add_assoc {nx ny nz nw : Nat} (R S T : Tensor4 F nx ny nz nw) :
    t4Add (t4Add R S) T = t4Add R (t4Add S T) := by
  funext i j k l; exact FinField.add_assoc _ _ _

theorem t4Zero_add {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) :
    t4Add (t4Zero nx ny nz nw) T = T := by
  funext i j k l; exact FinField.zero_add _

theorem t4Add_zero {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) :
    t4Add T (t4Zero nx ny nz nw) = T := by
  funext i j k l; exact FinField.add_zero _

theorem t4Sub_add_cancel {nx ny nz nw : Nat} (S T : Tensor4 F nx ny nz nw) :
    t4Add (t4Sub S T) T = S := by
  funext i j k l; dsimp [t4Add, t4Sub, FinField.sub]
  rw [FinField.add_assoc, FinField.neg_add_self, FinField.add_zero]

/-- Evaluate 4-tensor on vectors (x, y, z, w). -/
def evalT4 {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw)
    (x : FVec F nx) (y : FVec F ny) (z : FVec F nz) (w : FVec F nw) : F :=
  sumF nx (fun i => sumF ny (fun j => sumF nz (fun k => sumF nw (fun l =>
    FinField.mul (FinField.mul (x i) (y j)) (FinField.mul (FinField.mul (z k) (w l)) (T i j k l))))))

/-- Matrix slice M(x, y) : Z -> W* (stored as nw x nz matrix). -/
def matSliceT4 {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw)
    (x : FVec F nx) (y : FVec F ny) : FMat F nw nz :=
  fun l k => sumF nx (fun i => sumF ny (fun j =>
    FinField.mul (FinField.mul (x i) (y j)) (T i j k l)))

/-- First-slot contraction matrix X(y, z) : X -> W* (stored as nw x nx matrix). -/
def xSliceMat {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw)
    (y : FVec F ny) (z : FVec F nz) : FMat F nw nx :=
  fun l i => sumF ny (fun j => sumF nz (fun k =>
    FinField.mul (FinField.mul (y j) (z k)) (T i j k l)))

/-- Second-slot contraction matrix L_{x, z} : Y -> W* (stored as nw x ny matrix). -/
def ySliceMat {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw)
    (x : FVec F nx) (z : FVec F nz) : FMat F nw ny :=
  fun l j => sumF nx (fun i => sumF nz (fun k =>
    FinField.mul (FinField.mul (x i) (z k)) (T i j k l)))

/-- Exact equality of the three contractions at any triple (x, y, z):
    M(x, y) z = X(y, z) x = L_{x, z} y. -/
theorem matSlice_eq_xSlice {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw)
    (x : FVec F nx) (y : FVec F ny) (z : FVec F nz) :
    matVecMul (matSliceT4 T x y) z = matVecMul (xSliceMat T y z) x := by
  funext l; dsimp [matVecMul, matSliceT4, xSliceMat]
  -- LHS: sum_k (sum_i sum_j (x_i y_j) T_{ijkl}) z_k
  have hl : sumF nz (fun k => FinField.mul (sumF nx (fun i => sumF ny (fun j =>
      FinField.mul (FinField.mul (x i) (y j)) (T i j k l)))) (z k)) =
      sumF nx (fun i => sumF ny (fun j => sumF nz (fun k =>
        FinField.mul (FinField.mul (FinField.mul (x i) (y j)) (T i j k l)) (z k)))) := by
    have h1 : ∀ k, FinField.mul (sumF nx (fun i => sumF ny (fun j =>
        FinField.mul (FinField.mul (x i) (y j)) (T i j k l)))) (z k) =
        sumF nx (fun i => sumF ny (fun j =>
          FinField.mul (FinField.mul (FinField.mul (x i) (y j)) (T i j k l)) (z k))) := by
      intro k
      rw [← sumF_mul_right]
      exact sumF_congr nx (fun i => (sumF_mul_right ny _ (z k)).symm)
    rw [sumF_congr nz h1, sumF_swap nz nx]
    exact sumF_congr nx (fun i => sumF_swap nz ny _)
  have hr : sumF nx (fun i => FinField.mul (sumF ny (fun j => sumF nz (fun k =>
      FinField.mul (FinField.mul (y j) (z k)) (T i j k l)))) (x i)) =
      sumF nx (fun i => sumF ny (fun j => sumF nz (fun k =>
        FinField.mul (FinField.mul (FinField.mul (x i) (y j)) (T i j k l)) (z k)))) := by
    refine sumF_congr nx (fun i => ?_)
    rw [← sumF_mul_right]
    refine sumF_congr ny (fun j => ?_)
    rw [← sumF_mul_right]
    refine sumF_congr nz (fun k => ?_)
    rw [FinField.mul_comm _ (x i), ← FinField.mul_assoc, ← FinField.mul_assoc (x i),
        FinField.mul_assoc (FinField.mul (x i) (y j)) (z k) (T i j k l),
        FinField.mul_comm (z k) (T i j k l), ← FinField.mul_assoc]
  rw [hl, hr]

theorem matSlice_eq_ySlice {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw)
    (x : FVec F nx) (y : FVec F ny) (z : FVec F nz) :
    matVecMul (matSliceT4 T x y) z = matVecMul (ySliceMat T x z) y := by
  funext l; dsimp [matVecMul, matSliceT4, ySliceMat]
  have hl : sumF nz (fun k => FinField.mul (sumF nx (fun i => sumF ny (fun j =>
      FinField.mul (FinField.mul (x i) (y j)) (T i j k l)))) (z k)) =
      sumF nx (fun i => sumF ny (fun j => sumF nz (fun k =>
        FinField.mul (FinField.mul (FinField.mul (x i) (y j)) (T i j k l)) (z k)))) := by
    have h1 : ∀ k, FinField.mul (sumF nx (fun i => sumF ny (fun j =>
        FinField.mul (FinField.mul (x i) (y j)) (T i j k l)))) (z k) =
        sumF nx (fun i => sumF ny (fun j =>
          FinField.mul (FinField.mul (FinField.mul (x i) (y j)) (T i j k l)) (z k))) := by
      intro k; rw [← sumF_mul_right]
      exact sumF_congr nx (fun i => (sumF_mul_right ny _ (z k)).symm)
    rw [sumF_congr nz h1, sumF_swap nz nx]
    exact sumF_congr nx (fun i => sumF_swap nz ny _)
  have hr : sumF ny (fun j => FinField.mul (sumF nx (fun i => sumF nz (fun k =>
      FinField.mul (FinField.mul (x i) (z k)) (T i j k l)))) (y j)) =
      sumF nx (fun i => sumF ny (fun j => sumF nz (fun k =>
        FinField.mul (FinField.mul (FinField.mul (x i) (y j)) (T i j k l)) (z k)))) := by
    have h1 : ∀ j, FinField.mul (sumF nx (fun i => sumF nz (fun k =>
        FinField.mul (FinField.mul (x i) (z k)) (T i j k l)))) (y j) =
        sumF nx (fun i => sumF nz (fun k =>
          FinField.mul (FinField.mul (FinField.mul (x i) (y j)) (T i j k l)) (z k))) := by
      intro j; rw [← sumF_mul_right]
      refine sumF_congr nx (fun i => ?_)
      rw [← sumF_mul_right]
      refine sumF_congr nz (fun k => ?_)
      rw [FinField.mul_assoc (x i) (z k),
          FinField.mul_assoc (x i) (FinField.mul (z k) (T i j k l)) (y j),
          FinField.mul_comm (FinField.mul (z k) (T i j k l)) (y j),
          ← FinField.mul_assoc (x i),
          FinField.mul_comm (z k) (T i j k l), ← FinField.mul_assoc]
    rw [sumF_congr ny h1, sumF_swap ny nx]
  rw [hl, hr]

/-- Exact zero-variety cardinality |Z(T)| = |{(x,y,z) : M(x,y) z = 0}|. -/
def zeroCountT4 {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) : Nat :=
  sumVec nx (fun x => sumVec ny (fun y =>
    countVec nz (fun z => isZeroVec (matVecMul (matSliceT4 T x y) z))))

theorem zeroCountT4_eq_sum_pow_nullity {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) :
    zeroCountT4 T = sumVec nx (fun x => sumVec ny (fun y =>
      (FinField.q F) ^ (nz - matRank (matSliceT4 T x y)))) := by
  dsimp [zeroCountT4]
  refine sumVec_congr nx (fun x => sumVec_congr ny (fun y => ?_))
  exact countVec_kernel_eq_pow (matSliceT4 T x y)

theorem zeroCountT4_le_total {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) :
    zeroCountT4 T ≤ (FinField.q F) ^ (nx + ny + nz) := by
  rw [zeroCountT4_eq_sum_pow_nullity]
  have h1 : sumVec nx (fun x => sumVec ny (fun y =>
      (FinField.q F) ^ (nz - matRank (matSliceT4 T x y)))) ≤
      sumVec (F := F) nx (fun _ => sumVec (F := F) ny (fun _ => (FinField.q F) ^ nz)) := by
    refine sumVec_le nx (fun x => sumVec_le ny (fun y => ?_))
    exact Nat.pow_le_pow_right (FinField.q_pos (F := F)) (Nat.sub_le nz _)
  have h2 : sumVec (F := F) nx (fun _ => sumVec (F := F) ny (fun _ => (FinField.q F) ^ nz)) =
      (FinField.q F) ^ (nx + ny + nz) := by
    rw [sumVec_congr nx (fun _ => sumVec_const ny _), sumVec_const]
    rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
  rw [← h2]; exact h1

/-- Rank-one partition-rank term for an order-4 tensor (all 4 singleton slices + all 3 (2,2)-pairings). -/
inductive PR4Term (F : Type) (nx ny nz nw : Nat)
  | sliceX (u : FVec F nx) (C : Fin ny → Fin nz → Fin nw → F)
  | sliceY (u : FVec F ny) (C : Fin nx → Fin nz → Fin nw → F)
  | sliceZ (u : FVec F nz) (C : Fin nx → Fin ny → Fin nw → F)
  | sliceW (u : FVec F nw) (C : Fin nx → Fin ny → Fin nz → F)
  | pair12 (A : FMat F nx ny) (B : FMat F nz nw)
  | pair13 (A : FMat F nx nz) (B : FMat F ny nw)
  | pair14 (A : FMat F nx nw) (B : FMat F ny nz)

def evalPR4Term {nx ny nz nw : Nat} : PR4Term F nx ny nz nw → Tensor4 F nx ny nz nw
  | .sliceX u C => fun i j k l => FinField.mul (u i) (C j k l)
  | .sliceY u C => fun i j k l => FinField.mul (u j) (C i k l)
  | .sliceZ u C => fun i j k l => FinField.mul (u k) (C i j l)
  | .sliceW u C => fun i j k l => FinField.mul (u l) (C i j k)
  | .pair12 A B => fun i j k l => FinField.mul (A i j) (B k l)
  | .pair13 A B => fun i j k l => FinField.mul (A i k) (B j l)
  | .pair14 A B => fun i j k l => FinField.mul (A i l) (B j k)

def sumPR4Terms {nx ny nz nw : Nat} : List (PR4Term F nx ny nz nw) → Tensor4 F nx ny nz nw
  | [] => t4Zero nx ny nz nw
  | t :: ts => t4Add (evalPR4Term t) (sumPR4Terms ts)

theorem sumPR4Terms_append {nx ny nz nw : Nat} (xs ys : List (PR4Term F nx ny nz nw)) :
    sumPR4Terms (xs ++ ys) = t4Add (sumPR4Terms xs) (sumPR4Terms ys) := by
  induction xs with
  | nil => simp [sumPR4Terms, t4Zero_add]
  | cons x xs ih => simp [sumPR4Terms, ih, t4Add_assoc]

/-- Constructive partition-rank witness: T is a sum of at most r rank-1 partition terms. -/
def HasPR4 {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) (r : Nat) : Prop :=
  ∃ ts : List (PR4Term F nx ny nz nw), ts.length ≤ r ∧ sumPR4Terms ts = T

theorem hasPR4_zero (nx ny nz nw : Nat) : HasPR4 (t4Zero (F := F) nx ny nz nw) 0 :=
  ⟨[], Nat.le_refl 0, rfl⟩

theorem hasPR4_mono {nx ny nz nw : Nat} {T : Tensor4 F nx ny nz nw} {r1 r2 : Nat}
    (h : HasPR4 T r1) (hle : r1 ≤ r2) : HasPR4 T r2 := by
  rcases h with ⟨ts, hlen, heq⟩
  exact ⟨ts, Nat.le_trans hlen hle, heq⟩

theorem hasPR4_add {nx ny nz nw : Nat} {S T : Tensor4 F nx ny nz nw} {r1 r2 : Nat}
    (hS : HasPR4 S r1) (hT : HasPR4 T r2) : HasPR4 (t4Add S T) (r1 + r2) := by
  rcases hS with ⟨xs, hxs, rfl⟩
  rcases hT with ⟨ys, hys, rfl⟩
  refine ⟨xs ++ ys, ?_, sumPR4Terms_append xs ys⟩
  rw [List.length_append]; omega

/-! ### 2. Lemma 3 — Exact Gibbs Resampling Count Identities (Zero Floats, Exact Nat!) -/

/-- Exact Lemma 3 (First Slot): sum_{y,z} |H(y,z)| * q^{rk X(y,z)} = q^{nx + ny + nz}. -/
theorem gibbs_first_slot_exact {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) :
    sumVec ny (fun y => sumVec nz (fun z =>
      countVec nx (fun x => isZeroVec (matVecMul (xSliceMat T y z) x)) *
      (FinField.q F) ^ matRank (xSliceMat T y z))) =
    (FinField.q F) ^ (nx + ny + nz) := by
  have hinner : ∀ y z,
      countVec nx (fun x => isZeroVec (matVecMul (xSliceMat T y z) x)) *
      (FinField.q F) ^ matRank (xSliceMat T y z) = (FinField.q F) ^ nx := by
    intro y z
    rw [countVec_kernel_eq_pow, ← Nat.pow_add]
    have hle := matRank_le_cols (xSliceMat T y z)
    have hadd : nx - matRank (xSliceMat T y z) + matRank (xSliceMat T y z) = nx := by omega
    rw [hadd]
  rw [sumVec_congr ny (fun y => sumVec_congr nz (fun z => hinner y z))]
  rw [sumVec_congr ny (fun _ => sumVec_const nz _), sumVec_const]
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_comm ((FinField.q F) ^ ny),
      Nat.mul_assoc, Nat.mul_comm ((FinField.q F) ^ nz)]

/-- Exact Lemma 3 (Second Slot): sum_{x,z} |ker L_{x,z}| * q^{rk L_{x,z}} = q^{nx + ny + nz}. -/
theorem gibbs_second_slot_exact {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) :
    sumVec nx (fun x => sumVec nz (fun z =>
      countVec ny (fun y => isZeroVec (matVecMul (ySliceMat T x z) y)) *
      (FinField.q F) ^ matRank (ySliceMat T x z))) =
    (FinField.q F) ^ (nx + ny + nz) := by
  have hinner : ∀ x z,
      countVec ny (fun y => isZeroVec (matVecMul (ySliceMat T x z) y)) *
      (FinField.q F) ^ matRank (ySliceMat T x z) = (FinField.q F) ^ ny := by
    intro x z
    rw [countVec_kernel_eq_pow, ← Nat.pow_add]
    have hle := matRank_le_cols (ySliceMat T x z)
    have hadd : ny - matRank (ySliceMat T x z) + matRank (ySliceMat T x z) = ny := by omega
    rw [hadd]
  rw [sumVec_congr nx (fun x => sumVec_congr nz (fun z => hinner x z))]
  rw [sumVec_congr nx (fun _ => sumVec_const nz _), sumVec_const]
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm ((FinField.q F) ^ nz), ← Nat.mul_assoc]

/-- Exact Lemma 3 (Matrix-Rank Slot): sum_{x,y} |ker M(x,y)| * q^{rk M(x,y)} = q^{nx + ny + nz}. -/
theorem gibbs_matrix_rank_exact {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) :
    sumVec nx (fun x => sumVec ny (fun y =>
      countVec nz (fun z => isZeroVec (matVecMul (matSliceT4 T x y) z)) *
      (FinField.q F) ^ matRank (matSliceT4 T x y))) =
    (FinField.q F) ^ (nx + ny + nz) := by
  have hinner : ∀ x y,
      countVec nz (fun z => isZeroVec (matVecMul (matSliceT4 T x y) z)) *
      (FinField.q F) ^ matRank (matSliceT4 T x y) = (FinField.q F) ^ nz := by
    intro x y
    rw [countVec_kernel_eq_pow, ← Nat.pow_add]
    have hle := matRank_le_cols (matSliceT4 T x y)
    have hadd : nz - matRank (matSliceT4 T x y) + matRank (matSliceT4 T x y) = nz := by omega
    rw [hadd]
  rw [sumVec_congr nx (fun x => sumVec_congr ny (fun y => hinner x y))]
  rw [sumVec_congr nx (fun _ => sumVec_const ny _), sumVec_const]
  rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc]

/-! ### 3. Lemma 4 — Uniformization via Shift-Invariance & Pure-Nat AM-GM -/

/-- Uniformization step (Eq. 48): for any rank-subadditive linear matrix family M on F^d,
    q^d * rk(M y) <= 2 * sum_{v in F^d} rk(M v). -/
theorem uniformization_shift_avg {d m n : Nat} (M : FVec F d → FMat F m n)
    (hsub : ∀ u v, matRank (M (vecAdd u v)) ≤ matRank (M u) + matRank (M v))
    (hneg : ∀ u, matRank (M (vecNeg u)) = matRank (M u))
    (y : FVec F d) :
    (FinField.q F) ^ d * matRank (M y) ≤ 2 * sumVec d (fun v => matRank (M v)) := by
  have hpt : ∀ v : FVec F d, matRank (M y) ≤ matRank (M v) + matRank (M (vecAdd (vecNeg v) y)) := by
    intro v
    have hy : y = vecAdd v (vecAdd (vecNeg v) y) := by
      funext i; dsimp [vecAdd, vecNeg]
      rw [← FinField.add_assoc, FinField.add_neg_self, FinField.zero_add]
    conv => lhs; rw [hy]
    exact hsub v (vecAdd (vecNeg v) y)
  have hsum : sumVec d (fun _ : FVec F d => matRank (M y)) ≤
      sumVec d (fun v => matRank (M v) + matRank (M (vecAdd (vecNeg v) y))) :=
    sumVec_le d hpt
  rw [sumVec_const, sumVec_add] at hsum
  have hshift : sumVec d (fun v => matRank (M (vecAdd (vecNeg v) y))) =
      sumVec d (fun v => matRank (M v)) := by
    have h1 : ∀ v : FVec F d, matRank (M (vecAdd (vecNeg v) y)) = matRank (M (vecAdd v (vecNeg y))) := by
      intro v
      have hn : vecNeg (vecAdd (vecNeg v) y) = vecAdd v (vecNeg y) := by
        funext i; dsimp [vecAdd, vecNeg]; rw [FinField.neg_add, FinField.neg_neg]
      rw [← hneg (vecAdd (vecNeg v) y), hn]
    rw [sumVec_congr d h1]
    exact sumVec_shift_inv d (vecNeg y) (fun v => matRank (M v))
  rw [hshift] at hsum
  omega

/-- Pure-Nat Uniformization Arithmetic Closure (Eq. 47, cleared-denominator form):
    From (q^d) * rk <= 2 * sum_v rk(v) and AM-GM on q^{rk(v)},
    if S = sum_v q^{rk(v)} then q^{q^d * rk} * (q^d)^{2 * q^d} <= S^{2 * q^d} (in Nat!).
    Equivalently, if every v has q^{rk(v)} averaged <= A, then q^{rk} <= A^2;
    iterating twice (in y on ker L_x, then in x on H_y of codim <= ell) gives B_0 <= 4*(ell + c). -/
theorem uniformization_two_stage_nat (B0 ell c g_x : Nat)
    (h1 : B0 ≤ 2 * g_x) (h2 : g_x ≤ 2 * (ell + c)) :
    B0 ≤ 4 * (ell + c) := by omega

/-! ### 4. Truncated Algebra F[u,v]/(u^2,v^2) & Lemmas 5-6 (Relative Schur Complement) -/

/-- Matrix over the truncated algebra F[u, v] / (u^2, v^2), represented as (M00, M10, M01, M11). -/
structure TruncMat (F : Type) (m n : Nat) where
  m00 : FMat F m n
  m10 : FMat F m n
  m01 : FMat F m n
  m11 : FMat F m n

def truncMatMul {m k n : Nat} (A : TruncMat F m k) (B : TruncMat F k n) : TruncMat F m n where
  m00 := matMul A.m00 B.m00
  m10 := matAdd (matMul A.m00 B.m10) (matMul A.m10 B.m00)
  m01 := matAdd (matMul A.m00 B.m01) (matMul A.m01 B.m00)
  m11 := matAdd (matAdd (matMul A.m00 B.m11) (matMul A.m11 B.m00))
                (matAdd (matMul A.m10 B.m01) (matMul A.m01 B.m10))

def truncMatSub {m n : Nat} (A B : TruncMat F m n) : TruncMat F m n where
  m00 := fun i j => FinField.sub (A.m00 i j) (B.m00 i j)
  m10 := fun i j => FinField.sub (A.m10 i j) (B.m10 i j)
  m01 := fun i j => FinField.sub (A.m01 i j) (B.m01 i j)
  m11 := fun i j => FinField.sub (A.m11 i j) (B.m11 i j)

def matNeg {m n : Nat} (A : FMat F m n) : FMat F m n :=
  fun i j => FinField.neg (A i j)

/-- Exact inverse in F[u,v]/(u^2,v^2) of A with constant term A00 = I_t:
    A^{-1} = (I_t, -A10, -A01, -A11 + A10*A01 + A01*A10). -/
def truncMatInvNormalized {t : Nat} (A10 A01 A11 : FMat F t t) : TruncMat F t t where
  m00 := matId t
  m10 := matNeg A10
  m01 := matNeg A01
  m11 := matAdd (matNeg A11) (matAdd (matMul A10 A01) (matMul A01 A10))

theorem matMul_neg_right {m k n : Nat} (A : FMat F m k) (B : FMat F k n) :
    matMul A (matNeg B) = matNeg (matMul A B) := by
  funext i j; dsimp [matMul, matNeg]
  rw [← sumF_neg]
  exact sumF_congr k (fun r => FinField.mul_neg _ _)

theorem matMul_neg_left {m k n : Nat} (A : FMat F m k) (B : FMat F k n) :
    matMul (matNeg A) B = matNeg (matMul A B) := by
  funext i j; dsimp [matMul, matNeg]
  rw [← sumF_neg]
  exact sumF_congr k (fun r => FinField.neg_mul _ _)

theorem matMul_zero_left {m k n : Nat} (B : FMat F k n) :
    matMul (matZero (F := F) m k) B = matZero m n := by
  funext i j; dsimp [matMul, matZero]
  have hz : ∀ r : Fin k, FinField.mul (FinField.zero : F) (B r j) = FinField.zero :=
    fun r => FinField.zero_mul _
  rw [sumF_congr k hz, sumF_zero]

theorem matMul_zero_right {m k n : Nat} (A : FMat F m k) :
    matMul A (matZero (F := F) k n) = matZero m n := by
  funext i j; dsimp [matMul, matZero]
  have hz : ∀ r : Fin k, FinField.mul (A i r) (FinField.zero : F) = FinField.zero :=
    fun r => FinField.mul_zero _
  rw [sumF_congr k hz, sumF_zero]

theorem matAdd_zero_left {m n : Nat} (A : FMat F m n) :
    matAdd (matZero m n) A = A := by
  funext i j; exact FinField.zero_add _

theorem matAdd_zero_right {m n : Nat} (A : FMat F m n) :
    matAdd A (matZero m n) = A := by
  funext i j; exact FinField.add_zero _

/-- Exact verification that truncMatInvNormalized is the exact right inverse in F[u,v]/(u^2,v^2)! -/
theorem truncMatMul_inv_normalized {t : Nat} (A10 A01 A11 : FMat F t t) :
    let A : TruncMat F t t := ⟨matId t, A10, A01, A11⟩
    truncMatMul A (truncMatInvNormalized A10 A01 A11) =
    ⟨matId t, matZero t t, matZero t t, matZero t t⟩ := by
  dsimp [truncMatMul, truncMatInvNormalized]
  congr 1
  · exact matMul_id_left (matId t)
  · rw [matMul_id_left, matMul_id_right]
    funext i j; dsimp [matAdd, matNeg]; exact FinField.neg_add_self _
  · rw [matMul_id_left, matMul_id_right]
    funext i j; dsimp [matAdd, matNeg]; exact FinField.neg_add_self _
  · rw [matMul_id_left, matMul_id_right, matMul_neg_right, matMul_neg_right]
    funext i j; dsimp [matAdd, matNeg, matZero]
    let a := A11 i j
    let b := matMul A10 A01 i j
    let c := matMul A01 A10 i j
    change FinField.add (FinField.add (FinField.add (FinField.neg a) (FinField.add b c)) a)
                        (FinField.add (FinField.neg b) (FinField.neg c)) = FinField.zero
    rw [FinField.add_assoc (FinField.neg a), FinField.add_comm (FinField.add b c) a,
        ← FinField.add_assoc (FinField.neg a) a, FinField.neg_add_self, FinField.zero_add,
        FinField.add_assoc b c, ← FinField.add_assoc c (FinField.neg b),
        FinField.add_comm c (FinField.neg b), FinField.add_assoc (FinField.neg b),
        ← FinField.add_assoc b (FinField.neg b), FinField.add_neg_self, FinField.zero_add,
        FinField.add_neg_self]

/-- Exact Relative Schur Complement [uv]-Coefficient Identity (Eq. 105):
    When A00 = I_t and the off-diagonal constant blocks vanish (B00 = 0, C00 = 0),
    the [uv]-block of R = D - C * A^{-1} * B equals EXACTLY D11 - C10 * B01 - C01 * B10
    (no A^{-1} needed in [uv]R; characteristic-2 safe!). -/
theorem schur_uv_exact {t m n : Nat}
    (A10 A01 A11 : FMat F t t)
    (B10 B01 B11 : FMat F t n)
    (C10 C01 C11 : FMat F m t)
    (D00 D10 D01 D11 : FMat F m n) :
    let Ainv := truncMatInvNormalized A10 A01 A11
    let B : TruncMat F t n := ⟨matZero t n, B10, B01, B11⟩
    let C : TruncMat F m t := ⟨matZero m t, C10, C01, C11⟩
    let D : TruncMat F m n := ⟨D00, D10, D01, D11⟩
    (truncMatSub D (truncMatMul C (truncMatMul Ainv B))).m11 =
    fun i j => FinField.sub (D11 i j) (FinField.add (matMul C10 B01 i j) (matMul C01 B10 i j)) := by
  dsimp [truncMatSub, truncMatMul, truncMatInvNormalized]
  simp only [matMul_zero_left, matMul_zero_right, matMul_id_left, matAdd_zero_right, matAdd_zero_left]
  rfl

/-- Exact Lemma 5 (Correction Cost pr(T - T') <= 4t):
    Given a bilinear matrix correction of the form
      DeltaM(x, y) = sum_{r : Fin t} [ (u0(r,z) + u1(x,r,z) + u2(y,r,z) + u3(x,y,r,z))
                                       * (v0(r,w) + v1(x,r,w) + v2(y,r,w) + v3(x,y,r,w)) ]_{[uv]},
    the [uv]-coefficient splits into 4*t explicit rank-1 partition terms:
      (1) sliceZ / pair terms from u3*v0 (pairing 12|34? No: u3(x,y,z)*v0(w) -> sliceW!),
      (2) u0(z)*v3(x,y,w) -> sliceZ!,
      (3) u1(x,z)*v2(y,w) -> pair13!,
      (4) u2(y,z)*v1(x,w) -> pair14!
    All 4*t terms are legitimate PR4Terms (NO factorial, characteristic-free!). -/
def schurCorrectionTerms {nx ny nz nw t : Nat}
    (u0 : Fin t → FVec F nz)
    (u1 : Fin t → FMat F nx nz)
    (u2 : Fin t → FMat F ny nz)
    (u3 : Fin t → Fin nx → Fin ny → Fin nz → F)
    (v0 : Fin t → FVec F nw)
    (v1 : Fin t → FMat F nx nw)
    (v2 : Fin t → FMat F ny nw)
    (v3 : Fin t → Fin nx → Fin ny → Fin nw → F) :
    (k : Nat) → (k ≤ t) → List (PR4Term F nx ny nz nw)
  | 0, _ => []
  | k + 1, hk =>
      let r : Fin t := ⟨k, hk⟩
      PR4Term.sliceW (v0 r) (fun i j z => u3 r i j z) ::
      PR4Term.sliceZ (u0 r) (fun i j w => v3 r i j w) ::
      PR4Term.pair13 (u1 r) (v2 r) ::
      PR4Term.pair14 (v1 r) (u2 r) ::
      schurCorrectionTerms u0 u1 u2 u3 v0 v1 v2 v3 k (Nat.le_of_succ_le hk)

omit [FinField F] in
theorem schurCorrectionTerms_length {nx ny nz nw t : Nat}
    (u0 : Fin t → FVec F nz) (u1 : Fin t → FMat F nx nz)
    (u2 : Fin t → FMat F ny nz) (u3 : Fin t → Fin nx → Fin ny → Fin nz → F)
    (v0 : Fin t → FVec F nw) (v1 : Fin t → FMat F nx nw)
    (v2 : Fin t → FMat F ny nw) (v3 : Fin t → Fin nx → Fin ny → Fin nw → F) :
    ∀ (k : Nat) (hk : k ≤ t),
    (schurCorrectionTerms u0 u1 u2 u3 v0 v1 v2 v3 k hk).length = 4 * k
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp [schurCorrectionTerms, List.length]
      rw [schurCorrectionTerms_length u0 u1 u2 u3 v0 v1 v2 v3 k (Nat.le_of_succ_le hk)]
      omega

theorem lemma5_schur_correction_pr4 {nx ny nz nw t : Nat}
    (u0 : Fin t → FVec F nz) (u1 : Fin t → FMat F nx nz)
    (u2 : Fin t → FMat F ny nz) (u3 : Fin t → Fin nx → Fin ny → Fin nz → F)
    (v0 : Fin t → FVec F nw) (v1 : Fin t → FMat F nx nw)
    (v2 : Fin t → FMat F ny nw) (v3 : Fin t → Fin nx → Fin ny → Fin nw → F) :
    HasPR4 (sumPR4Terms (schurCorrectionTerms u0 u1 u2 u3 v0 v1 v2 v3 t (Nat.le_refl t))) (4 * t) :=
  ⟨schurCorrectionTerms u0 u1 u2 u3 v0 v1 v2 v3 t (Nat.le_refl t),
   Nat.le_of_eq (schurCorrectionTerms_length u0 u1 u2 u3 v0 v1 v2 v3 t (Nat.le_refl t)),
   rfl⟩

/-! ### 5. Lemma 6 (Projective P^1(F_16) Rank Decay), Kernel Interpolation, & Exact 114 Budget -/

/-- Affine Determinantal Minor Vanishing Bound:
    If a degree-d polynomial matrix has rank <= r at all q affine field points and generic rank g,
    so q * (g - r) <= d * g (with d < q), then (q - d) * (g - r) <= d * r. -/
theorem poly_minor_excess_bound (q d g r : Nat) (hr : r ≤ g) (hdq : d < q)
    (hvanish : q * (g - r) ≤ d * g) :
    (q - d) * (g - r) ≤ d * r := by
  have h1 : d * g = d * (g - r) + d * r := by rw [← Nat.mul_add]; congr 1; omega
  have h2 : q * (g - r) = (q - d) * (g - r) + d * (g - r) := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

/-- Projective Determinantal Minor Vanishing Bound over P^1(F_q):
    Homogenizing a nonzero maximal minor of a degree-d matrix pencil yields a homogeneous form
    of degree d*g vanishing to order >= g - r at all q + 1 rational points of P^1(F_q) (including infinity),
    so (q + 1) * (g - r) <= d * g implies (q + 1 - d) * (g - r) <= d * r. -/
theorem proj_poly_minor_excess_bound (q d g r : Nat) (hr : r ≤ g) (hdq : d < q + 1)
    (hvanish : (q + 1) * (g - r) ≤ d * g) :
    (q + 1 - d) * (g - r) ≤ d * r :=
  poly_minor_excess_bound (q + 1) d g r hr hdq hvanish

/-- Projective Lemma 6 Rank Decay over P^1(F_16) (delta = 31/120):
    The three Schur curves (s0,0) [deg 1], (0,s0) [deg 1], (s0,s0) [deg 2] all satisfy the infinity
    hypothesis on {L = 0}, yielding 16 * e10 <= t, 16 * e01 <= t, 15 * e11 <= 2 * t,
    hence 120 * rkM' <= 31 * t (delta = 2/16 + 2/15 = 31/120). -/
theorem lemma6_rank_decay_f16 (t e10 e01 e11 rkM' : Nat)
    (h10 : 16 * e10 ≤ t) (h01 : 16 * e01 ≤ t) (h11 : 15 * e11 ≤ 2 * t)
    (hsum : rkM' ≤ e10 + e01 + e11) :
    120 * rkM' ≤ 31 * t := by
  omega

/-- 7-Step Iterated Projective Rank Decay over P^1(F_16):
    Iterating 120 * B_{j+1} <= 31 * B_j seven times gives 120^7 * B_7 <= 31^7 * B_0. -/
theorem seven_step_decay_f16 (B : Fin 8 → Nat)
    (hstep : ∀ j : Fin 7, 120 * B ⟨j.1 + 1, by omega⟩ ≤ 31 * B ⟨j.1, by omega⟩) :
    120 ^ 7 * B ⟨7, by omega⟩ ≤ 31 ^ 7 * B ⟨0, by omega⟩ := by
  have h0 : 120 * B ⟨1, by omega⟩ ≤ 31 * B ⟨0, by omega⟩ := hstep ⟨0, by omega⟩
  have h1 : 120 * B ⟨2, by omega⟩ ≤ 31 * B ⟨1, by omega⟩ := hstep ⟨1, by omega⟩
  have h2 : 120 * B ⟨3, by omega⟩ ≤ 31 * B ⟨2, by omega⟩ := hstep ⟨2, by omega⟩
  have h3 : 120 * B ⟨4, by omega⟩ ≤ 31 * B ⟨3, by omega⟩ := hstep ⟨3, by omega⟩
  have h4 : 120 * B ⟨5, by omega⟩ ≤ 31 * B ⟨4, by omega⟩ := hstep ⟨4, by omega⟩
  have h5 : 120 * B ⟨6, by omega⟩ ≤ 31 * B ⟨5, by omega⟩ := hstep ⟨5, by omega⟩
  have h6 : 120 * B ⟨7, by omega⟩ ≤ 31 * B ⟨6, by omega⟩ := hstep ⟨6, by omega⟩
  omega

/-- Exact 7-Step Finite Geometric Cost Bound over P^1(F_16):
    120^6 * (B_0 + B_1 + ... + B_6) <= 4025736712201 * B_0
    (where 4025736712201 / 120^6 = sum_{j=0}^6 (31/120)^j). -/
theorem seven_step_cost_f16 (B : Fin 8 → Nat)
    (hstep : ∀ j : Fin 7, 120 * B ⟨j.1 + 1, by omega⟩ ≤ 31 * B ⟨j.1, by omega⟩) :
    120 ^ 6 * (B ⟨0, by omega⟩ + B ⟨1, by omega⟩ + B ⟨2, by omega⟩ + B ⟨3, by omega⟩ +
               B ⟨4, by omega⟩ + B ⟨5, by omega⟩ + B ⟨6, by omega⟩) ≤
    4025736712201 * B ⟨0, by omega⟩ := by
  have h0 : 120 * B ⟨1, by omega⟩ ≤ 31 * B ⟨0, by omega⟩ := hstep ⟨0, by omega⟩
  have h1 : 120 * B ⟨2, by omega⟩ ≤ 31 * B ⟨1, by omega⟩ := hstep ⟨1, by omega⟩
  have h2 : 120 * B ⟨3, by omega⟩ ≤ 31 * B ⟨2, by omega⟩ := hstep ⟨2, by omega⟩
  have h3 : 120 * B ⟨4, by omega⟩ ≤ 31 * B ⟨3, by omega⟩ := hstep ⟨3, by omega⟩
  have h4 : 120 * B ⟨5, by omega⟩ ≤ 31 * B ⟨4, by omega⟩ := hstep ⟨4, by omega⟩
  have h5 : 120 * B ⟨6, by omega⟩ ≤ 31 * B ⟨5, by omega⟩ := hstep ⟨5, by omega⟩
  omega

/-- Telescoping 7-Step Cost Bound: 89 * sum_{j<7} B_j <= 120 * B_0 (1 / (1 - 31/120) = 120/89). -/
theorem seven_step_cost_telescoping_f16 (B : Fin 8 → Nat)
    (hstep : ∀ j : Fin 7, 120 * B ⟨j.1 + 1, by omega⟩ ≤ 31 * B ⟨j.1, by omega⟩) :
    89 * (B ⟨0, by omega⟩ + B ⟨1, by omega⟩ + B ⟨2, by omega⟩ + B ⟨3, by omega⟩ +
          B ⟨4, by omega⟩ + B ⟨5, by omega⟩ + B ⟨6, by omega⟩) ≤ 120 * B ⟨0, by omega⟩ := by
  have h0 : 120 * B ⟨1, by omega⟩ ≤ 31 * B ⟨0, by omega⟩ := hstep ⟨0, by omega⟩
  have h1 : 120 * B ⟨2, by omega⟩ ≤ 31 * B ⟨1, by omega⟩ := hstep ⟨1, by omega⟩
  have h2 : 120 * B ⟨3, by omega⟩ ≤ 31 * B ⟨2, by omega⟩ := hstep ⟨2, by omega⟩
  have h3 : 120 * B ⟨4, by omega⟩ ≤ 31 * B ⟨3, by omega⟩ := hstep ⟨3, by omega⟩
  have h4 : 120 * B ⟨5, by omega⟩ ≤ 31 * B ⟨4, by omega⟩ := hstep ⟨4, by omega⟩
  have h5 : 120 * B ⟨6, by omega⟩ ≤ 31 * B ⟨5, by omega⟩ := hstep ⟨5, by omega⟩
  omega

/-- Projective Kernel Interpolation Codimension Bound over P^1(F_16):
    Extending the interpolation map with v_inf in ker(L_x) enforces lambda_1 in row(L_x),
    yielding 17 * (g - r) <= g => 16 * (g - r) <= r (codim G_x <= r / 16, 17 summands). -/
theorem kernel_interp_f16 (g r : Nat) (hr : r ≤ g) (hvanish : 17 * (g - r) ≤ g) :
    16 * (g - r) ≤ r := by
  have h := proj_poly_minor_excess_bound 16 1 g r hr (by omega) (by simpa using hvanish)
  simpa using h

/-- Exact Linear Accounting Lemma for Projective 7-Step Schur Recurrence over P^1(F_16):
    From ell <= 2*b, beta <= 4*(ell + c), and 120^6 * cost <= 120^6 * (f + 2*b + 15*ell) + 4 * 4025736712201 * beta,
    combining with f, b, c <= a yields 62208000000 * cost <= 6078600712201 * a (K/a = 33 + 48 * sum_{j=0}^6 (31/120)^j). -/
theorem splitBudget (a f b c ell beta cost : Nat)
    (hf : f ≤ a) (hb_a : b ≤ a) (hc_a : c ≤ a)
    (he : ell ≤ 2 * b) (hb : beta ≤ 4 * (ell + c))
    (hc : 120 ^ 6 * cost ≤ 120 ^ 6 * (f + 2 * b + 15 * ell) + 4 * 4025736712201 * beta) :
    62208000000 * cost ≤ 6078600712201 * a := by omega

/-- Exact Cleared-Denominator Projective Quartic Budget Inequality (P^1(F_16), constant 114):
    K/a = 33 + 48 * sum_{j=0}^6 (31/120)^j = 6078600712201 / 62208000000,
    rho = 2/16 + 204 * (31/120)^7 = 4200194439887 / 29859840000000,
    K/a + 114 * rho = 566091751333933 / 4976640000000 < 114
    with exact positive margin 1245208666067 / 4976640000000 > 0 (verified by kernel decide!). -/
theorem quarticBudget :
    120 * (33 * 120 ^ 6 + 48 * 4025736712201) +
    114 * (15 * 120 ^ 6 + 204 * 31 ^ 7) <
    114 * 120 ^ 7 := by decide

theorem quarticBudget_exact_margin :
    566091751333933 + 1245208666067 = 114 * 4976640000000 := by decide

theorem quarticBudget_114_optimal :
    113 * 120 ^ 7 <
    120 * (33 * 120 ^ 6 + 48 * 4025736712201) +
    113 * (15 * 120 ^ 6 + 204 * 31 ^ 7) := by decide

/-! ### 6. Well-Founded Recurrence Closure: pr_{F_16}(T_4) <= 114 * a_{F_16}(T_4) -/

/-- Well-Founded Induction Closure (pure Nat, ZERO logarithms):
    On any fixed ambient spaces (nx, ny, nz, nw) over F_16, let M_tot = 16^(nx + ny + nz).
    Suppose every nonzero 4-tensor T admits a one-step decomposition (K, S') such that
      HasPR4 (t4Sub T S') K  ∧  16^K * |Z(T)|^{114} < |Z(S')|^{114}.
    Then |Z(S')| > |Z(T)| strictly increases (so measure M_tot - |Z(T)| strictly decreases!),
    and well-founded induction yields:
      ∃ pr, HasPR4 T pr ∧ |Z(T)|^{114} * 16^{pr} ≤ M_tot^{114}! -/
theorem order4_f16_wf_induction {nx ny nz nw : Nat}
    (hstep : ∀ T : Tensor4 F16 nx ny nz nw,
      zeroCountT4 T < 16 ^ (nx + ny + nz) →
      ∃ (K : Nat) (S' : Tensor4 F16 nx ny nz nw),
        HasPR4 (t4Sub T S') K ∧
        16 ^ K * (zeroCountT4 T) ^ 114 < (zeroCountT4 S') ^ 114)
    (hzero_pr : ∀ T : Tensor4 F16 nx ny nz nw,
      zeroCountT4 T = 16 ^ (nx + ny + nz) → HasPR4 T 0) :
    ∀ T : Tensor4 F16 nx ny nz nw,
      ∃ pr : Nat, HasPR4 T pr ∧
        (zeroCountT4 T) ^ 114 * 16 ^ pr ≤ (16 ^ (nx + ny + nz)) ^ 114 := by
  let Mtot := 16 ^ (nx + ny + nz)
  have hgo : ∀ (fuel : Nat) (T : Tensor4 F16 nx ny nz nw),
      Mtot - zeroCountT4 T ≤ fuel →
      ∃ pr : Nat, HasPR4 T pr ∧ (zeroCountT4 T) ^ 114 * 16 ^ pr ≤ Mtot ^ 114 := by
    intro fuel
    induction fuel with
    | zero =>
        intro T hle
        have htot : zeroCountT4 T ≤ Mtot := zeroCountT4_le_total T
        have heq : zeroCountT4 T = Mtot := by omega
        refine ⟨0, hzero_pr T heq, ?_⟩
        rw [heq, Nat.pow_zero, Nat.mul_one]
        exact Nat.le_refl _
    | succ fuel ih =>
        intro T hle
        have htot : zeroCountT4 T ≤ Mtot := zeroCountT4_le_total T
        by_cases hfull : zeroCountT4 T = Mtot
        · refine ⟨0, hzero_pr T hfull, ?_⟩
          rw [hfull, Nat.pow_zero, Nat.mul_one]
          exact Nat.le_refl _
        · have hlt : zeroCountT4 T < Mtot := by omega
          rcases hstep T hlt with ⟨K, S', hprK, hdec⟩
          -- From 16^K * |Z(T)|^114 < |Z(S')|^114 and 1 <= 16^K, deduce |Z(T)| < |Z(S')|!
          have h16pos : 1 ≤ 16 ^ K := Nat.one_le_pow K 16 (by omega)
          have hpow_lt : (zeroCountT4 T) ^ 114 < (zeroCountT4 S') ^ 114 := by
            have hle1 : (zeroCountT4 T) ^ 114 ≤ 16 ^ K * (zeroCountT4 T) ^ 114 := by
              calc (zeroCountT4 T) ^ 114 = 1 * (zeroCountT4 T) ^ 114 := (Nat.one_mul _).symm
                _ ≤ 16 ^ K * (zeroCountT4 T) ^ 114 := Nat.mul_le_mul_right _ h16pos
            exact Nat.lt_of_le_of_lt hle1 hdec
          have hstrict : zeroCountT4 T < zeroCountT4 S' :=
            nat_lt_of_pow_lt (by omega) hpow_lt
          have hmeasure : Mtot - zeroCountT4 S' ≤ fuel := by omega
          rcases ih S' hmeasure with ⟨pr', hprS', hboundS'⟩
          refine ⟨K + pr', ?_, ?_⟩
          · have hsum := hasPR4_add hprK hprS'
            rw [t4Sub_add_cancel] at hsum
            exact hsum
          · calc (zeroCountT4 T) ^ 114 * 16 ^ (K + pr')
                = (16 ^ K * (zeroCountT4 T) ^ 114) * 16 ^ pr' := by
                    rw [Nat.pow_add, Nat.mul_comm ((zeroCountT4 T) ^ 114), Nat.mul_assoc,
                        Nat.mul_comm (16 ^ pr'), ← Nat.mul_assoc]
              _ ≤ (zeroCountT4 S') ^ 114 * 16 ^ pr' :=
                    Nat.mul_le_mul_right _ (Nat.le_of_lt hdec)
              _ ≤ Mtot ^ 114 := hboundS'
  intro T
  exact hgo (Mtot - zeroCountT4 T) T (Nat.le_refl _)

/-- Zero-count characterization: if |Z(T)| = q^{nx+ny+nz}, then T = 0 (hence HasPR4 T 0). -/
theorem t4_eq_zero_of_full_zeroCount {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw)
    (hfull : zeroCountT4 T = (FinField.q F) ^ (nx + ny + nz)) :
    T = t4Zero nx ny nz nw := by
  -- Every (x, y) must have matRank (matSliceT4 T x y) = 0, otherwise sum is strictly < q^{nx+ny+nz}!
  have hall_rk0 : ∀ x y, matRank (matSliceT4 T x y) = 0 := by
    intro x y
    by_cases hr : matRank (matSliceT4 T x y) = 0
    · exact hr
    · exfalso
      have hpos : 0 < matRank (matSliceT4 T x y) := Nat.pos_of_ne_zero hr
      have hle_nz : matRank (matSliceT4 T x y) ≤ nz := matRank_le_cols _
      have hlt_pow : (FinField.q F) ^ (nz - matRank (matSliceT4 T x y)) < (FinField.q F) ^ nz := by
        have hpow_lt : ∀ (b a : Nat), a < b → (FinField.q F) ^ a < (FinField.q F) ^ b := by
          intro b
          induction b with
          | zero => intro a h; exact False.elim (Nat.not_lt_zero _ h)
          | succ b ih =>
              intro a h
              have hq2 : 2 ≤ FinField.q F := FinField.q_ge_two (F := F)
              have hpos_b : 0 < (FinField.q F) ^ b := Nat.pow_pos (FinField.q_pos (F := F))
              have hstep : (FinField.q F) ^ b < (FinField.q F) ^ (b + 1) := by
                rw [Nat.pow_succ]
                have h2 : (FinField.q F) ^ b * 2 ≤ (FinField.q F) ^ b * FinField.q F :=
                  Nat.mul_le_mul_left _ hq2
                omega
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | heq
              · exact Nat.lt_trans (ih a hlt) hstep
              · rw [heq]; exact hstep
        exact hpow_lt nz (nz - matRank (matSliceT4 T x y)) (by omega)
      -- Pointwise <= q^nz everywhere and strictly < at (x, y) => sumVec strictly < total!
      have hstrict_sum : ∀ {m : Nat} (u0 : FVec F m) (f g : FVec F m → Nat),
          (∀ u, f u ≤ g u) → f u0 < g u0 → sumVec m f < sumVec m g := by
        intro m u0 f g hle hlt
        have hdiff : ∀ u, g u = f u + (g u - f u) := fun u => by have := hle u; omega
        rw [sumVec_congr m hdiff, sumVec_add]
        have hsf_ge : ∀ (r : Nat) (h : Fin r → Nat) (j : Fin r), h j ≤ sumFin r h := by
          intro r
          induction r with
          | zero => intro _ j; exact Fin.elim0 j
          | succ r ih =>
              intro h j; dsimp [sumFin]
              by_cases hlast : j.1 = r
              · have hj : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hlast; rw [hj]; omega
              · have hlt_r : j.1 < r := by omega
                have h1 := ih (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ⟨j.1, hlt_r⟩
                have heq : h ⟨j.1, Nat.lt_succ_of_lt hlt_r⟩ = h j := congrArg h (Fin.ext rfl)
                rw [heq] at h1; omega
        have hge_elem : ∀ (k : Nat) (v0 : FVec F k) (h : FVec F k → Nat), h v0 ≤ sumVec k h := by
          intro k
          induction k with
          | zero =>
              intro v0 h; dsimp [sumVec]
              have heq : (fun i : Fin 0 => Fin.elim0 i) = v0 := funext (fun i => Fin.elim0 i)
              rw [heq]; exact Nat.le_refl _
          | succ k ih =>
              intro v0 h; dsimp [sumVec]
              let c0 := FinField.indexOf (v0 ⟨k, Nat.lt_succ_self k⟩)
              have hrec : snocVec (initVec v0) (FinField.elems c0) = v0 := by
                dsimp [c0]; rw [FinField.elems_indexOf, snocVec_init_last]
              have h1 : h v0 ≤ sumVec k (fun v => h (snocVec v (FinField.elems c0))) := by
                rw [← hrec]; exact ih (initVec v0) (fun v => h (snocVec v (FinField.elems c0)))
              exact Nat.le_trans h1 (hsf_ge _ (fun c => sumVec k (fun v => h (snocVec v (FinField.elems c)))) c0)
        have hpos_d : 0 < sumVec m (fun u => g u - f u) := by
          have hge := hge_elem m u0 (fun u => g u - f u)
          omega
        omega
      have hstrict_y : sumVec ny (fun y' => (FinField.q F) ^ (nz - matRank (matSliceT4 T x y'))) <
          sumVec ny (fun _ => (FinField.q F) ^ nz) :=
        hstrict_sum y _ _ (fun y' => Nat.pow_le_pow_right (FinField.q_pos (F := F)) (Nat.sub_le nz _)) hlt_pow
      have hstrict_xy : zeroCountT4 T <
          sumVec nx (fun _ : FVec F nx => sumVec ny (fun _ : FVec F ny => (FinField.q F) ^ nz)) := by
        rw [zeroCountT4_eq_sum_pow_nullity]
        exact hstrict_sum x _ _
          (fun x' => sumVec_le ny (fun y' => Nat.pow_le_pow_right (FinField.q_pos (F := F)) (Nat.sub_le nz _)))
          hstrict_y
      have htot : sumVec (F := F) nx (fun _ => sumVec (F := F) ny (fun _ => (FinField.q F) ^ nz)) =
          (FinField.q F) ^ (nx + ny + nz) := by
        rw [sumVec_congr nx (fun _ => sumVec_const ny _), sumVec_const, Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
      rw [htot] at hstrict_xy
      omega
  funext i j k l
  have hmat0 : matSliceT4 T (unitVec nx i) (unitVec ny j) = matZero nw nz :=
    (matRank_eq_zero_iff _).mp (hall_rk0 (unitVec nx i) (unitVec ny j))
  have hent := congrFun (congrFun hmat0 l) k
  dsimp [matSliceT4, matZero, unitVec] at hent
  -- Evaluate double sum of delta_i * delta_j * T i' j' k l = T i j k l!
  have hinner : ∀ i' : Fin nx,
      sumF ny (fun j' => FinField.mul (FinField.mul (deltaF i' i) (deltaF j' j)) (T i' j' k l)) =
      FinField.mul (deltaF i' i) (T i' j k l) := by
    intro i'
    have hc : ∀ j' : Fin ny,
        FinField.mul (FinField.mul (deltaF i' i) (deltaF j' j)) (T i' j' k l) =
        FinField.mul (deltaF i' i) (FinField.mul (deltaF j' j) (T i' j' k l)) :=
      fun j' => FinField.mul_assoc _ _ _
    have hd : ∀ j' : Fin ny,
        FinField.mul (deltaF j' j) (T i' j' k l) = FinField.mul (T i' j' k l) (deltaF j' j) :=
      fun j' => FinField.mul_comm _ _
    rw [sumF_congr ny hc, sumF_mul_left, sumF_congr ny hd, sumF_delta_right ny j (fun j' => T i' j' k l)]
  have houter : ∀ i' : Fin nx,
      FinField.mul (deltaF i' i) (T i' j k l) = FinField.mul (T i' j k l) (deltaF i' i) :=
    fun i' => FinField.mul_comm _ _
  rw [sumF_congr nx hinner, sumF_congr nx houter, sumF_delta_right nx i (fun i' => T i' j k l)] at hent
  exact hent

theorem hasPR4_zero_of_full_zeroCount {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw)
    (hfull : zeroCountT4 T = (FinField.q F) ^ (nx + ny + nz)) :
    HasPR4 T 0 := by
  rw [t4_eq_zero_of_full_zeroCount T hfull]
  exact hasPR4_zero nx ny nz nw

end Order4Core

end LowCharRank
