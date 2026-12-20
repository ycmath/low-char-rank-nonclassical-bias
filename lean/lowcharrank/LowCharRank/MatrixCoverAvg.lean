/-
  LowCharRank.MatrixCoverAvg — Coordinate-free rank-sum overlap inequality
  fused with deterministic fixed-A_0 averaging, proving the sharp
  matrix-space cover bound |M| * cover(M) ≤ 2 * sum_{A ∈ M} rank(A)
  over every finite field F_q.

  Pure-core Lean 4 (v4.35.0): zero mathlib, complete kernel-checked proofs,
  zero choice axioms (strictly within [propext, Quot.sound]).
-/

import LowCharRank.FinFieldCore

namespace LowCharRank

section MatrixCover

variable {F : Type} [FinField F]

/-! ### 1. Power Injectivity & Block Vector/Matrix Operations -/

theorem pow_strict_mono_exp {q : Nat} (hq : 2 ≤ q) : {a b : Nat} → a < b → q ^ a < q ^ b
  | a, b, hlt => by
      have hpos : 0 < q ^ a := Nat.pow_pos (by omega)
      have hk : 1 ≤ b - a := by omega
      have hb : b = a + (b - a) := by omega
      rw [hb, Nat.pow_add]
      have hqk : 2 ≤ q ^ (b - a) := by
        cases hdiff : b - a with
        | zero => omega
        | succ d =>
            rw [Nat.pow_succ]
            have h1 : 1 ≤ q ^ d := Nat.pow_pos (by omega)
            have h2 : 1 * q ≤ q ^ d * q := Nat.mul_le_mul_right q h1
            omega
      have hmul : q ^ a * 2 ≤ q ^ a * q ^ (b - a) := Nat.mul_le_mul_left (q ^ a) hqk
      omega

theorem pow_inj_exp {q a b : Nat} (hq : 2 ≤ q) (h : q ^ a = q ^ b) : a = b := by
  by_cases hlt : a < b
  · have := pow_strict_mono_exp hq hlt; omega
  · by_cases hgt : b < a
    · have := pow_strict_mono_exp hq hgt; omega
    · omega

def fstVec {n1 n2 : Nat} (w : FVec F (n1 + n2)) : FVec F n1 :=
  fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n1 n2)⟩

def sndVec {n1 n2 : Nat} (w : FVec F (n1 + n2)) : FVec F n2 :=
  fun j => w ⟨n1 + j.1, Nat.add_lt_add_left j.2 n1⟩

def concatVec {n1 n2 : Nat} (u : FVec F n1) (v : FVec F n2) : FVec F (n1 + n2) :=
  fun i => if h : i.1 < n1 then u ⟨i.1, h⟩ else v ⟨i.1 - n1, by omega⟩

omit [FinField F] in
theorem fstVec_appendVec {n1 n2 : Nat} (u : FVec F n1) (v : FVec F n2) :
    fstVec (concatVec u v) = u := by
  funext i; dsimp [fstVec, concatVec]; simp [i.2]

omit [FinField F] in
theorem sndVec_appendVec {n1 n2 : Nat} (u : FVec F n1) (v : FVec F n2) :
    sndVec (concatVec u v) = v := by
  funext j; dsimp [sndVec, concatVec]
  have hnot : ¬ (n1 + j.1 < n1) := by omega
  simp only [hnot, dite_false]
  congr 1; exact Fin.ext (by dsimp only; omega)

omit [FinField F] in
theorem appendVec_fst_snd {n1 n2 : Nat} (w : FVec F (n1 + n2)) :
    concatVec (fstVec w) (sndVec w) = w := by
  funext i; dsimp [concatVec, fstVec, sndVec]
  split
  · rfl
  · rename_i h; congr 1; exact Fin.ext (by dsimp only; omega)

omit [FinField F] in
theorem appendVec_snoc {n1 n2 : Nat} (u : FVec F n1) (v : FVec F n2) (a : F) :
    snocVec (concatVec u v) a = concatVec u (snocVec v a) := by
  funext i; dsimp [snocVec, concatVec]
  by_cases h1 : i.1 < n1
  · have h2 : i.1 < n1 + n2 := by omega
    simp only [h2, h1, dite_true]
  · by_cases h2 : i.1 < n1 + n2
    · have h3 : i.1 - n1 < n2 := by omega
      simp only [h2, h1, h3, dite_true, dite_false]
    · have h3 : ¬ (i.1 - n1 < n2) := by omega
      simp only [h2, h1, h3, dite_false]

theorem sumVec_append (n1 : Nat) : (n2 : Nat) → (g : FVec F (n1 + n2) → Nat) →
    sumVec (n1 + n2) g = sumVec n1 (fun u => sumVec n2 (fun v => g (concatVec u v)))
  | 0, g => by
      dsimp [sumVec]
      refine sumVec_congr n1 (fun u => ?_)
      congr 1; funext i; dsimp [concatVec]; simp [i.2]
  | n2 + 1, g => by
      change sumVec ((n1 + n2) + 1) g = _
      dsimp [sumVec]
      have hpush : ∀ (k : Nat) (h : Fin (FinField.q F) → FVec F k → Nat),
          sumFin (FinField.q F) (fun c => sumVec k (fun u => h c u)) =
          sumVec k (fun u => sumFin (FinField.q F) (fun c => h c u)) := by
        intro k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
            intro h; dsimp [sumVec]
            have hswap_fin : ∀ (a b : Nat) (t : Fin a → Fin b → Nat),
                sumFin a (fun i => sumFin b (fun j => t i j)) =
                sumFin b (fun j => sumFin a (fun i => t i j)) := by
              intro a
              induction a with
              | zero => intro b _; simp [sumFin, sumFin_const]
              | succ a iha => intro b t; dsimp [sumFin]; rw [iha, ← sumFin_add]
            rw [hswap_fin]
            exact sumFin_congr _ (fun d => ihk (fun c u => h c (snocVec u (FinField.elems d))))
      have hinner : ∀ c : Fin (FinField.q F),
          sumVec (n1 + n2) (fun w => g (snocVec w (FinField.elems c))) =
          sumVec n1 (fun u => sumVec n2 (fun v => g (concatVec u (snocVec v (FinField.elems c))))) := by
        intro c
        rw [sumVec_append n1 n2 (fun w => g (snocVec w (FinField.elems c)))]
        exact sumVec_congr n1 (fun u => sumVec_congr n2 (fun v => congrArg g (appendVec_snoc u v _)))
      rw [sumFin_congr _ hinner, hpush]

theorem sumVec_mul_right (n : Nat) (f : FVec F n → Nat) (c : Nat) :
    sumVec n (fun v => f v * c) = sumVec n f * c := by
  rw [sumVec_congr n (fun v => Nat.mul_comm (f v) c), sumVec_mul_left, Nat.mul_comm]

theorem sumF_append (n1 : Nat) : (n2 : Nat) → (f : Fin (n1 + n2) → F) →
    sumF (n1 + n2) f =
    FinField.add (sumF n1 (fun i => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n1 n2)⟩))
                 (sumF n2 (fun j => f ⟨n1 + j.1, Nat.add_lt_add_left j.2 n1⟩))
  | 0, f => by
      dsimp [sumF]; rw [FinField.add_zero]
  | n2 + 1, f => by
      change FinField.add (sumF (n1 + n2) (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                          (f ⟨n1 + n2, Nat.lt_succ_self (n1 + n2)⟩) =
             FinField.add (sumF n1 (fun i => f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n1 (n2 + 1))⟩))
                          (FinField.add (sumF n2 (fun j => f ⟨n1 + j.1, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.2) n1⟩))
                                        (f ⟨n1 + n2, Nat.add_lt_add_left (Nat.lt_succ_self n2) n1⟩))
      rw [sumF_append n1 n2 (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), FinField.add_assoc]

def vconcat {m1 m2 n : Nat} (A : FMat F m1 n) (B : FMat F m2 n) : FMat F (m1 + m2) n :=
  fun i j => if h : i.1 < m1 then A ⟨i.1, h⟩ j else B ⟨i.1 - m1, by omega⟩ j

def hconcat {m n1 n2 : Nat} (A : FMat F m n1) (B : FMat F m n2) : FMat F m (n1 + n2) :=
  fun i j => if h : j.1 < n1 then A i ⟨j.1, h⟩ else B i ⟨j.1 - n1, by omega⟩

omit [FinField F] in
theorem matTrans_vconcat {m1 m2 n : Nat} (A : FMat F m1 n) (B : FMat F m2 n) :
    matTrans (vconcat A B) = hconcat (matTrans A) (matTrans B) := rfl

omit [FinField F] in
theorem matTrans_hconcat {m n1 n2 : Nat} (A : FMat F m n1) (B : FMat F m n2) :
    matTrans (hconcat A B) = vconcat (matTrans A) (matTrans B) := rfl

theorem matVecMul_vconcat_eq_zero_iff {m1 m2 n : Nat} (A : FMat F m1 n) (B : FMat F m2 n) (z : FVec F n) :
    matVecMul (vconcat A B) z = vecZero (m1 + m2) ↔
    matVecMul A z = vecZero m1 ∧ matVecMul B z = vecZero m2 := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrFun h ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m1 m2)⟩
      dsimp [matVecMul, vconcat, vecZero] at hi ⊢
      simp only [i.2, dite_true] at hi; exact hi
    · funext j
      have hj := congrFun h ⟨m1 + j.1, Nat.add_lt_add_left j.2 m1⟩
      dsimp [matVecMul, vconcat, vecZero] at hj ⊢
      have hnot : ¬ (m1 + j.1 < m1) := by omega
      simp only [hnot, dite_false] at hj
      have hidx : (⟨m1 + j.1 - m1, by omega⟩ : Fin m2) = j := Fin.ext (by dsimp only; omega)
      rw [hidx] at hj; exact hj
  · rintro ⟨hA, hB⟩
    funext i; dsimp [matVecMul, vconcat, vecZero]
    split
    · rename_i hlt; exact congrFun hA ⟨i.1, hlt⟩
    · rename_i hge; exact congrFun hB ⟨i.1 - m1, by omega⟩

theorem matVecMul_hconcat_append {m n1 n2 : Nat} (A : FMat F m n1) (B : FMat F m n2)
    (u : FVec F n1) (v : FVec F n2) :
    matVecMul (hconcat A B) (concatVec u v) = vecAdd (matVecMul A u) (matVecMul B v) := by
  funext i; dsimp [matVecMul, vecAdd]
  rw [sumF_append n1 n2]
  congr 1
  · refine sumF_congr n1 (fun j => ?_)
    dsimp [hconcat, concatVec]; simp [j.2]
  · refine sumF_congr n2 (fun j => ?_)
    dsimp [hconcat, concatVec]
    have hnot : ¬ (n1 + j.1 < n1) := by omega
    simp only [hnot, dite_false]
    have hidx : (⟨n1 + j.1 - n1, by omega⟩ : Fin n2) = j := Fin.ext (by dsimp only; omega)
    rw [hidx]

theorem matMul_hconcat_vconcat {m k1 k2 n : Nat}
    (A : FMat F m k1) (B : FMat F m k2) (X : FMat F k1 n) (Y : FMat F k2 n) :
    matMul (hconcat A B) (vconcat X Y) = matAdd (matMul A X) (matMul B Y) := by
  funext i j; dsimp [matMul, matAdd]
  rw [sumF_append k1 k2]
  congr 1
  · refine sumF_congr k1 (fun r => ?_)
    dsimp [hconcat, vconcat]; simp [r.2]
  · refine sumF_congr k2 (fun r => ?_)
    dsimp [hconcat, vconcat]
    have hnot : ¬ (k1 + r.1 < k1) := by omega
    simp only [hnot, dite_false]
    have hidx : (⟨k1 + r.1 - k1, by omega⟩ : Fin k2) = r := Fin.ext (by dsimp only; omega)
    rw [hidx]

theorem matAdd_zero_r {m n : Nat} (A : FMat F m n) : matAdd A (matZero m n) = A := by
  funext i j; exact FinField.add_zero (A i j)

theorem matMul_zero_l {m k n : Nat} (B : FMat F k n) : matMul (matZero m k) B = matZero m n := by
  funext i j; dsimp [matMul, matZero]
  rw [sumF_congr k (fun r => FinField.zero_mul (B r j)), sumF_zero]

theorem matMul_add_left {m k n : Nat} (A B : FMat F m k) (C : FMat F k n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j; dsimp [matMul, matAdd]
  rw [sumF_congr k (fun r => FinField.add_mul (A i r) (B i r) (C r j)), sumF_add]

theorem matMul_add_right {m k n : Nat} (A : FMat F m k) (B C : FMat F k n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j; dsimp [matMul, matAdd]
  rw [sumF_congr k (fun r => FinField.mul_add (A i r) (B r j) (C r j)), sumF_add]

theorem matTrans_mul {m k n : Nat} (A : FMat F m k) (B : FMat F k n) :
    matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
  funext i j; dsimp [matTrans, matMul]
  exact sumF_congr k (fun r => FinField.mul_comm _ _)

theorem dotF_matVecMul_trans {m n : Nat} (A : FMat F m n) (y : FVec F m) (z : FVec F n) :
    dotF y (matVecMul A z) = dotF (matVecMul (matTrans A) y) z := by
  dsimp [dotF, matVecMul, matTrans]
  have hl : ∀ i : Fin m, FinField.mul (y i) (sumF n (fun j => FinField.mul (A i j) (z j))) =
      sumF n (fun j => FinField.mul (FinField.mul (A i j) (y i)) (z j)) := by
    intro i; rw [← sumF_mul_left]
    exact sumF_congr n (fun j => by rw [← FinField.mul_assoc, FinField.mul_comm (y i) (A i j)])
  have hr : ∀ j : Fin n, FinField.mul (sumF m (fun i => FinField.mul (A i j) (y i))) (z j) =
      sumF m (fun i => FinField.mul (FinField.mul (A i j) (y i)) (z j)) := by
    intro j; rw [← sumF_mul_right]
  rw [sumF_congr m hl, sumF_swap, sumF_congr n (fun j => (hr j).symm)]

/-! ### 2. Exact Restriction & Projection Rank-Loss Identities -/

/-- Exact kernel-restriction rank formula:
    rank(B * basis(ker A)) + rank(A) = rank([A; B]). -/
theorem matRank_mul_kernelBasis {m1 m2 n : Nat} (A : FMat F m1 n) (B : FMat F m2 n) :
    matRank (matMul B (rrefKernelCert A).basis) + matRank A = matRank (vconcat A B) := by
  let kcA := rrefKernelCert A
  have hcnt_eq : countVec n (fun z => isZeroVec (matVecMul (vconcat A B) z)) =
      countVec kcA.free (fun u => isZeroVec (matVecMul (matMul B kcA.basis) u)) := by
    dsimp [countVec]
    have hsplit : ∀ z : FVec F n,
        (if isZeroVec (matVecMul (vconcat A B) z) = true then 1 else 0) =
        (if isZeroVec (matVecMul A z) = true then
          (if isZeroVec (matVecMul B z) = true then 1 else 0) else 0) := by
      intro z
      by_cases hA : matVecMul A z = vecZero m1
      · rw [(isZeroVec_true_iff _).mpr hA]; simp only [ite_true]
        by_cases hB : matVecMul B z = vecZero m2
        · have hAB := (matVecMul_vconcat_eq_zero_iff A B z).mpr ⟨hA, hB⟩
          rw [(isZeroVec_true_iff _).mpr hB, (isZeroVec_true_iff _).mpr hAB]
        · have hAB : matVecMul (vconcat A B) z ≠ vecZero (m1 + m2) :=
            fun h => hB ((matVecMul_vconcat_eq_zero_iff A B z).mp h).2
          rw [(isZeroVec_false_iff _).mpr hB, (isZeroVec_false_iff _).mpr hAB]
      · have hAB : matVecMul (vconcat A B) z ≠ vecZero (m1 + m2) :=
          fun h => hA ((matVecMul_vconcat_eq_zero_iff A B z).mp h).1
        rw [(isZeroVec_false_iff _).mpr hA, (isZeroVec_false_iff _).mpr hAB]
        simp only [Bool.false_eq_true, ite_false]
    rw [sumVec_congr n hsplit, sumVec_kernel_eq A (fun z => if isZeroVec (matVecMul B z) = true then 1 else 0)]
    refine sumVec_congr kcA.free (fun u => ?_)
    simp only [matMul_vec]; rfl
  rw [countVec_kernel_eq_pow (vconcat A B), countVec_kernel_eq_pow (matMul B kcA.basis)] at hcnt_eq
  have hexp : n - matRank (vconcat A B) = kcA.free - matRank (matMul B kcA.basis) :=
    pow_inj_exp (FinField.q_ge_two (F := F)) hcnt_eq
  have hsz : matRank A + kcA.free = n := kcA.size_eq
  have hle1 : matRank (vconcat A B) ≤ n := matRank_le_cols (vconcat A B)
  have hle2 : matRank (matMul B kcA.basis) ≤ kcA.free := matRank_le_cols (matMul B kcA.basis)
  change matRank (matMul B kcA.basis) + matRank A = matRank (vconcat A B)
  omega

/-- Exact quotient-projection rank formula:
    rank((basis(ker A^T))^T * B) + rank(A) = rank([A | B]). -/
theorem matRank_left_kernelBasis_mul {m n1 n2 : Nat} (A : FMat F m n1) (B : FMat F m n2) :
    matRank (matMul (matTrans (rrefKernelCert (matTrans A)).basis) B) + matRank A =
    matRank (hconcat A B) := by
  have h1 := matRank_mul_kernelBasis (matTrans A) (matTrans B)
  rw [matRank_trans A, ← matTrans_hconcat, matRank_trans (hconcat A B)] at h1
  have h2 : matRank (matMul (matTrans B) (rrefKernelCert (matTrans A)).basis) =
      matRank (matMul (matTrans (rrefKernelCert (matTrans A)).basis) B) := by
    rw [← matRank_trans (matMul (matTrans (rrefKernelCert (matTrans A)).basis) B), matTrans_mul]
    rfl
  rw [← h2]; exact h1

theorem matRank_vconcat_le {m1 m2 n : Nat} (A : FMat F m1 n) (B : FMat F m2 n) :
    matRank (vconcat A B) ≤ matRank A + matRank B := by
  have h1 := matRank_mul_kernelBasis A B
  have h2 := matRank_mul_le_left B (rrefKernelCert A).basis
  omega

theorem matRank_hconcat_le {m n1 n2 : Nat} (A : FMat F m n1) (B : FMat F m n2) :
    matRank (hconcat A B) ≤ matRank A + matRank B := by
  rw [← matRank_trans (hconcat A B), matTrans_hconcat, ← matRank_trans A, ← matRank_trans B]
  exact matRank_vconcat_le (matTrans A) (matTrans B)

theorem matRank_add_le {m n : Nat} (A B : FMat F m n) :
    matRank (matAdd A B) ≤ matRank A + matRank B := by
  have hle : matRank (matAdd A B) ≤ matRank (vconcat A B) := by
    apply rank_le_of_kernel_sub
    intro z hz
    rcases (matVecMul_vconcat_eq_zero_iff A B z).mp hz with ⟨hA, hB⟩
    rw [matVecMul_matAdd, hA, hB, vecAdd_zero_left]
  exact Nat.le_trans hle (matRank_vconcat_le A B)

theorem matRank_vconcat_add_eq {m n : Nat} (A B : FMat F m n) :
    matRank (vconcat (matAdd A B) A) = matRank (vconcat A B) := by
  apply Nat.le_antisymm
  · apply rank_le_of_kernel_sub
    intro z hz
    rcases (matVecMul_vconcat_eq_zero_iff A B z).mp hz with ⟨hA, hB⟩
    apply (matVecMul_vconcat_eq_zero_iff (matAdd A B) A z).mpr
    exact ⟨by rw [matVecMul_matAdd, hA, hB, vecAdd_zero_left], hA⟩
  · apply rank_le_of_kernel_sub
    intro z hz
    rcases (matVecMul_vconcat_eq_zero_iff (matAdd A B) A z).mp hz with ⟨hAB, hA⟩
    rw [matVecMul_matAdd, hA, vecAdd_zero_left] at hAB
    exact (matVecMul_vconcat_eq_zero_iff A B z).mpr ⟨hA, hAB⟩

/-! ### 3. Coordinate-Free Rank-Sum Overlap Inequality -/

/-- Row-space overlap r(A,B) = rank A + rank B - rank [A; B] and
    column-space overlap c(A,B) = rank A + rank B - rank [A | B]. -/
def rowOverlap {m n : Nat} (A B : FMat F m n) : Nat :=
  matRank A + matRank B - matRank (vconcat A B)

def colOverlap {m n : Nat} (A B : FMat F m n) : Nat :=
  matRank A + matRank B - matRank (hconcat A B)

/-- Core cleared-subtraction rank-sum inequality:
    rank([A; B]) + rank([A | B]) ≤ rank(A) + rank(B) + rank(A + B). -/
theorem matRank_vconcat_add_hconcat_le {m n : Nat} (A B : FMat F m n) :
    matRank (vconcat A B) + matRank (hconcat A B) ≤
    matRank A + matRank B + matRank (matAdd A B) := by
  let S : FMat F m n := matAdd A B
  let kcS := rrefKernelCert S
  let H : FMat F m (n + n) := hconcat A B
  let E : FMat F m (n + n) := hconcat A (matZero m n)
  let kcH := rrefKernelCert H
  -- Step 1: rank(A * K_S) + rank(S) = rank([A; B])
  have h1 : matRank (matMul A kcS.basis) + matRank S = matRank (vconcat A B) := by
    rw [matRank_mul_kernelBasis S A, matRank_vconcat_add_eq A B]
  -- Step 2: rank([H; E]) = rank(A) + rank(B)
  have hHE_rank : matRank (vconcat H E) = matRank A + matRank B := by
    have hcnt : countVec (n + n) (fun w => isZeroVec (matVecMul (vconcat H E) w)) =
        countVec n (fun u => isZeroVec (matVecMul A u)) *
        countVec n (fun v => isZeroVec (matVecMul B v)) := by
      dsimp [countVec]
      rw [sumVec_append n n]
      have hterm : ∀ (u v : FVec F n),
          (if isZeroVec (matVecMul (vconcat H E) (concatVec u v)) = true then 1 else 0) =
          (if isZeroVec (matVecMul A u) = true then 1 else 0) *
          (if isZeroVec (matVecMul B v) = true then 1 else 0) := by
        intro u v
        have hHu : matVecMul H (concatVec u v) = vecAdd (matVecMul A u) (matVecMul B v) :=
          matVecMul_hconcat_append A B u v
        have hEu : matVecMul E (concatVec u v) = matVecMul A u := by
          rw [matVecMul_hconcat_append A (matZero m n) u v, matVecMul_zeroMat, vecAdd_zero_right]
        have hiff : matVecMul (vconcat H E) (concatVec u v) = vecZero (m + m) ↔
            matVecMul A u = vecZero m ∧ matVecMul B v = vecZero m := by
          rw [matVecMul_vconcat_eq_zero_iff, hHu, hEu]
          constructor
          · rintro ⟨hsum, hAu⟩; rw [hAu, vecAdd_zero_left] at hsum; exact ⟨hAu, hsum⟩
          · rintro ⟨hAu, hBv⟩; exact ⟨by rw [hAu, hBv, vecAdd_zero_left], hAu⟩
        by_cases hAu : matVecMul A u = vecZero m
        · by_cases hBv : matVecMul B v = vecZero m
          · rw [(isZeroVec_true_iff _).mpr (hiff.mpr ⟨hAu, hBv⟩),
                (isZeroVec_true_iff _).mpr hAu, (isZeroVec_true_iff _).mpr hBv]; rfl
          · have hne : matVecMul (vconcat H E) (concatVec u v) ≠ vecZero (m + m) :=
              fun h => hBv (hiff.mp h).2
            rw [(isZeroVec_false_iff _).mpr hne,
                (isZeroVec_true_iff _).mpr hAu, (isZeroVec_false_iff _).mpr hBv]
            rfl
        · have hne : matVecMul (vconcat H E) (concatVec u v) ≠ vecZero (m + m) :=
            fun h => hAu (hiff.mp h).1
          rw [(isZeroVec_false_iff _).mpr hne, (isZeroVec_false_iff _).mpr hAu]
          simp
      rw [sumVec_congr n (fun u => sumVec_congr n (fun v => hterm u v))]
      rw [sumVec_congr n (fun u => sumVec_mul_left n _ _)]
      exact sumVec_mul_right n _ _
    rw [countVec_kernel_eq_pow (vconcat H E), countVec_kernel_eq_pow A, countVec_kernel_eq_pow B,
        ← Nat.pow_add] at hcnt
    have hexp := pow_inj_exp (FinField.q_ge_two (F := F)) hcnt
    have hA := matRank_le_cols A
    have hB := matRank_le_cols B
    have hHE := matRank_le_cols (vconcat H E)
    omega
  -- Step 3: rank(E * K_H) + rank(H) = rank(A) + rank(B)
  have h2 : matRank (matMul E kcH.basis) + matRank H = matRank A + matRank B := by
    rw [matRank_mul_kernelBasis H E, hHE_rank]
  -- Step 4: J = [K_S; K_S] lies in ker(H), so A * K_S = E * J = (E * K_H) * (C_H * J)
  let J : FMat F (n + n) kcS.free := vconcat kcS.basis kcS.basis
  have hHJ : matMul H J = matZero m kcS.free := by
    dsimp [H, J]
    rw [matMul_hconcat_vconcat, ← matMul_add_left]
    exact kcS.kernel_sound
  have hEJ : matMul E J = matMul A kcS.basis := by
    dsimp [E, J]
    rw [matMul_hconcat_vconcat, matMul_zero_l, matAdd_zero_r]
  have hJ_fact : matMul kcH.basis (matMul kcH.coord J) = J := by
    funext r c
    let col_c : FVec F (n + n) := fun i => J i c
    have hcol_ker : matVecMul H col_c = vecZero m := by
      funext i; exact congrFun (congrFun hHJ i) c
    have hcomp := kcH.kernel_complete col_c hcol_ker
    have hrc := congrFun hcomp r
    dsimp [matMul, matVecMul, col_c] at hrc ⊢
    exact hrc
  have h3 : matRank (matMul A kcS.basis) ≤ matRank (matMul E kcH.basis) := by
    rw [← hEJ, ← hJ_fact, ← matMul_assoc]
    exact matRank_mul_le_left (matMul E kcH.basis) (matMul kcH.coord J)
  dsimp [S, H] at h1 h2
  omega

/-- Overlap form of the coordinate-free rank-sum inequality:
    rank(A) + rank(B) ≤ rank(A + B) + rowOverlap(A, B) + colOverlap(A, B). -/
theorem rank_sum_overlaps {m n : Nat} (A B : FMat F m n) :
    matRank A + matRank B ≤ matRank (matAdd A B) + rowOverlap A B + colOverlap A B := by
  dsimp [rowOverlap, colOverlap]
  have h1 := matRank_vconcat_add_hconcat_le A B
  have h2 := matRank_vconcat_le A B
  have h3 := matRank_hconcat_le A B
  omega

/-! ### 4. Constructive Pivot-Row Compression (rank A rows with identical kernel) -/

/-- Extract the exact `matRank A` pivot rows of `A`, preserving `ker A` exactly. -/
def pivRowsList {m n : Nat} (A : FMat F m n) : List (Fin m) :=
  (List.finRange m).filter (fun i => (rrefKernelCert (matTrans A)).isPivot i)

theorem pivRowsList_length {m n : Nat} (A : FMat F m n) :
    (pivRowsList A).length = matRank A := by
  dsimp [pivRowsList]
  have hcnt : ∀ (k : Nat) (f : Fin k → Bool),
      ((List.finRange k).filter f).length = countFin k f := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro f
        rw [List.finRange_succ_last, List.filter_append, List.length_append]
        dsimp [countFin]; rw [List.filter_map, List.length_map]
        have hih := ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        have hcomp : (f ∘ Fin.castSucc) = (fun i : Fin k => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) := rfl
        rw [hcomp, hih]
        change countFin k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
               (List.filter f [⟨k, Nat.lt_succ_self k⟩]).length =
               countFin k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
               cond (f ⟨k, Nat.lt_succ_self k⟩) 1 0
        cases hfk : f ⟨k, Nat.lt_succ_self k⟩ <;> simp [List.filter, hfk]
  rw [hcnt m _, (rrefKernelCert (matTrans A)).pivot_count]
  exact matRank_trans A

def pivRowsMat {m n : Nat} (A : FMat F m n) : FMat F (matRank A) n :=
  fun r j => A ((pivRowsList A).get ⟨r.1, by rw [pivRowsList_length A]; exact r.2⟩) j

theorem pivRowsMat_ker_fwd {m n : Nat} (A : FMat F m n) (z : FVec F n)
    (hz : matVecMul A z = vecZero m) :
    matVecMul (pivRowsMat A) z = vecZero (matRank A) := by
  funext r
  exact congrFun hz ((pivRowsList A).get ⟨r.1, by rw [pivRowsList_length A]; exact r.2⟩)

theorem pivRowsMat_ker_bwd {m n : Nat} (A : FMat F m n) (z : FVec F n)
    (hz : matVecMul (pivRowsMat A) z = vecZero (matRank A)) :
    matVecMul A z = vecZero m := by
  let kc := rrefKernelCert (matTrans A)
  have hlen : (pivRowsList A).length = kc.rank := by
    rw [pivRowsList_length A]; exact (matRank_trans A).symm
  have hpiv_zero : ∀ p : Fin m, kc.isPivot p = true →
      sumF n (fun j => FinField.mul (A p j) (z j)) = FinField.zero := by
    intro p hp
    have hmem : p ∈ pivRowsList A := List.mem_filter.mpr ⟨List.mem_finRange p, hp⟩
    rcases List.mem_iff_get.mp hmem with ⟨idx, hidx⟩
    have hr := congrFun hz ⟨idx.1, by rw [← pivRowsList_length A]; exact idx.2⟩
    dsimp [matVecMul, pivRowsMat, vecZero] at hr
    have hget : (pivRowsList A)[idx.1] = p := hidx
    rw [hget] at hr; exact hr
  funext i
  let ei : FVec F m := unitVec m i
  let bi : FVec F m := matVecMul kc.basis (matVecMul kc.coord ei)
  let ei' : FVec F m := vecSub ei bi
  have hAT_eq : matVecMul (matTrans A) ei' = matVecMul (matTrans A) ei := by
    dsimp [ei', bi]
    have hsub_mv : matVecMul (matTrans A) (vecSub ei (matVecMul kc.basis (matVecMul kc.coord ei))) =
        vecSub (matVecMul (matTrans A) ei) (matVecMul (matTrans A) (matVecMul kc.basis (matVecMul kc.coord ei))) := by
      funext j; dsimp [matVecMul, vecSub]
      rw [sumF_congr m (fun c => FinField.mul_sub _ _ _), sumF_sub]
    rw [hsub_mv, ← matMul_vec, kc.kernel_sound, matVecMul_zeroMat]
    funext j; exact FinField.sub_zero _
  have hATei : ∀ j : Fin n, matVecMul (matTrans A) ei j = A i j := by
    intro j; dsimp [matVecMul, matTrans, ei, unitVec]; exact sumF_delta_right m i (fun c => A c j)
  have hei'_piv : ∀ c : Fin m, ei' c ≠ FinField.zero → kc.isPivot c = true := by
    intro c hc
    cases hp : kc.isPivot c with
    | true => rfl
    | false =>
        have hfree_or_piv : ∃ a : Fin kc.free, kc.freeCols a = c := by
          let inFree : Fin m → Bool := fun x =>
            match findFin kc.free (fun a => beqFin (kc.freeCols a) x) with
            | some _ => true
            | none => false
          have hdisj : ∀ x : Fin m, kc.isPivot x = true → inFree x = false := by
            intro x hxp; dsimp [inFree]
            cases hf : findFin kc.free (fun a => beqFin (kc.freeCols a) x) with
            | none => rfl
            | some a =>
                have ha := (beqFin_true_iff _ _).mp
                  (findFin_some kc.free (fun b => beqFin (kc.freeCols b) x) a hf)
                rw [← ha, kc.freeCols_not_pivot a] at hxp; cases hxp
          have hinFree_ge : kc.free ≤ countFin m inFree := by
            apply countFin_ge_of_inj kc.free m kc.freeCols kc.freeCols_inj
            intro a; dsimp [inFree]
            cases hf : findFin kc.free (fun b => beqFin (kc.freeCols b) (kc.freeCols a)) with
            | some _ => rfl
            | none =>
                have ha := findFin_none kc.free (fun b => beqFin (kc.freeCols b) (kc.freeCols a)) hf a
                rw [beqFin_self] at ha; cases ha
          have htot : countFin m (fun x => kc.isPivot x || inFree x) = m := by
            have hle := countFin_le_n m (fun x => kc.isPivot x || inFree x)
            rw [countFin_disjoint_add m kc.isPivot inFree hdisj, kc.pivot_count] at hle ⊢
            have hsz := kc.size_eq; omega
          have hc_in : (kc.isPivot c || inFree c) = true := by
            cases hb : (kc.isPivot c || inFree c)
            · have hset := countFin_set_true m c (fun x => kc.isPivot x || inFree x) hb
              have hle := countFin_le_n m (fun x => cond (beqFin x c) true (kc.isPivot x || inFree x))
              omega
            · rfl
          rw [hp] at hc_in; dsimp [inFree] at hc_in
          cases hf : findFin kc.free (fun a => beqFin (kc.freeCols a) c) with
          | none => rw [hf] at hc_in; cases hc_in
          | some a =>
              exact ⟨a, (beqFin_true_iff _ _).mp
                (findFin_some kc.free (fun b => beqFin (kc.freeCols b) c) a hf)⟩
        rcases hfree_or_piv with ⟨a, rfl⟩
        have hbi_a : bi (kc.freeCols a) = ei (kc.freeCols a) := by
          dsimp [bi]
          change sumF kc.free (fun b => FinField.mul (kc.basis (kc.freeCols a) b) (matVecMul kc.coord ei b)) = ei (kc.freeCols a)
          have h1 : ∀ b : Fin kc.free,
              FinField.mul (kc.basis (kc.freeCols a) b) (matVecMul kc.coord ei b) =
              FinField.mul (deltaF a b) (matVecMul kc.coord ei b) := fun b =>
            congrArg (fun x => FinField.mul x _) (kc.basis_free_diag a b)
          rw [sumF_congr kc.free h1, sumF_delta_left]
          dsimp [matVecMul]
          rw [sumF_congr m (fun r => congrArg (fun x => FinField.mul x _) (kc.coord_def a r))]
          rw [sumF_congr m (fun r => by rw [deltaF_comm]), sumF_delta_left]
        have h0 : ei' (kc.freeCols a) = FinField.zero := by
          dsimp [ei', vecSub]; rw [hbi_a, FinField.sub_self]
        exact False.elim (hc h0)
  dsimp [matVecMul, vecZero]
  have hstep1 : sumF n (fun j => FinField.mul (A i j) (z j)) =
      sumF n (fun j => FinField.mul (matVecMul (matTrans A) ei' j) (z j)) := by
    refine sumF_congr n (fun j => ?_)
    rw [hAT_eq, hATei j]
  rw [hstep1]
  dsimp [matVecMul, matTrans]
  have hdist : ∀ j : Fin n,
      FinField.mul (sumF m (fun c => FinField.mul (A c j) (ei' c))) (z j) =
      sumF m (fun c => FinField.mul (ei' c) (FinField.mul (A c j) (z j))) := by
    intro j; rw [← sumF_mul_right]
    exact sumF_congr m (fun c => by rw [FinField.mul_assoc, FinField.mul_left_comm (A c j) (ei' c) (z j)])
  rw [sumF_congr n hdist, sumF_swap]
  have hzero_c : ∀ c : Fin m,
      sumF n (fun j => FinField.mul (ei' c) (FinField.mul (A c j) (z j))) = FinField.zero := by
    intro c; rw [sumF_mul_left]
    by_cases hcz : ei' c = FinField.zero
    · rw [hcz, FinField.zero_mul]
    · rw [hpiv_zero c (hei'_piv c hcz), FinField.mul_zero]
  rw [sumF_congr m hzero_c, sumF_zero]

/-! ### 5. Choice-Free Vector Search & Matrix Space Cover Theorem -/

def findVec : (k : Nat) → (FVec F k → Bool) → Option (FVec F k)
  | 0, p => if p (fun i => Fin.elim0 i) then some (fun i => Fin.elim0 i) else none
  | k + 1, p =>
      match findFin (FinField.q F) (fun c => (findVec k (fun v => p (snocVec v (FinField.elems c)))).isSome) with
      | none => none
      | some c =>
          match findVec k (fun v => p (snocVec v (FinField.elems c))) with
          | some v => some (snocVec v (FinField.elems c))
          | none => none

theorem findVec_some : (k : Nat) → (p : FVec F k → Bool) → (v : FVec F k) →
    findVec k p = some v → p v = true
  | 0, p, v, h => by
      change (if p (fun i => Fin.elim0 i) = true then some (fun i => Fin.elim0 i) else none) = some v at h
      cases hp : p (fun i => Fin.elim0 i)
      · rw [hp] at h; cases h
      · rw [hp] at h; cases h; exact hp
  | k + 1, p, v, h => by
      change (match findFin (FinField.q F) (fun c => (findVec k (fun u => p (snocVec u (FinField.elems c)))).isSome) with
              | none => none
              | some c => match findVec k (fun u => p (snocVec u (FinField.elems c))) with
                          | some u => some (snocVec u (FinField.elems c))
                          | none => none) = some v at h
      cases hf : findFin (FinField.q F) (fun c => (findVec k (fun u => p (snocVec u (FinField.elems c)))).isSome) with
      | none => rw [hf] at h; cases h
      | some c =>
          rw [hf] at h; dsimp only at h
          cases hs : findVec k (fun u => p (snocVec u (FinField.elems c))) with
          | none => rw [hs] at h; cases h
          | some u =>
              rw [hs] at h; cases h
              exact findVec_some k (fun w => p (snocVec w (FinField.elems c))) u hs

theorem findVec_none : (k : Nat) → (p : FVec F k → Bool) →
    findVec k p = none → ∀ v : FVec F k, p v = false
  | 0, p, h, v => by
      change (if p (fun i => Fin.elim0 i) = true then some (fun i => Fin.elim0 i) else none) = none at h
      have hv : v = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
      rw [hv]
      cases hp : p (fun i => Fin.elim0 i)
      · rfl
      · rw [hp] at h; cases h
  | k + 1, p, h, v => by
      change (match findFin (FinField.q F) (fun c => (findVec k (fun u => p (snocVec u (FinField.elems c)))).isSome) with
              | none => none
              | some c => match findVec k (fun u => p (snocVec u (FinField.elems c))) with
                          | some u => some (snocVec u (FinField.elems c))
                          | none => none) = none at h
      cases hf : findFin (FinField.q F) (fun c => (findVec k (fun u => p (snocVec u (FinField.elems c)))).isSome) with
      | some c =>
          have hsome := findFin_some (FinField.q F) (fun c => (findVec k (fun u => p (snocVec u (FinField.elems c)))).isSome) c hf
          rw [hf] at h; dsimp only at h
          cases hs : findVec k (fun u => p (snocVec u (FinField.elems c))) with
          | none => rw [hs] at hsome; cases hsome
          | some u => rw [hs] at h; cases h
      | none =>
          let c0 := FinField.indexOf (v ⟨k, Nat.lt_succ_self k⟩)
          have hc0 := findFin_none (FinField.q F) (fun c => (findVec k (fun u => p (snocVec u (FinField.elems c)))).isSome) hf c0
          have hnone_c0 : findVec k (fun u => p (snocVec u (FinField.elems c0))) = none := by
            cases hs : findVec k (fun u => p (snocVec u (FinField.elems c0))) with
            | none => rfl
            | some u => rw [hs] at hc0; cases hc0
          have hval := findVec_none k (fun u => p (snocVec u (FinField.elems c0))) hnone_c0 (initVec v)
          dsimp [c0] at hval
          rw [FinField.elems_indexOf, snocVec_init_last] at hval
          exact hval

/-- Pure data of a `(c1, c2)` subspace cover (separated from proof for fast kernel checking). -/
structure CoverData (F : Type) (m n : Nat) where
  c1 : Nat
  c2 : Nat
  U : FMat F c1 m
  V : FMat F c2 n

/-- Validity predicate for a `CoverData` on a matrix family `L : F^k → F^{m × n}`. -/
def CoverDataValid {m n k : Nat} (L : FVec F k → FMat F m n) (w : CoverData F m n) : Prop :=
  ∀ (x : FVec F k) (y : FVec F m) (z : FVec F n),
    matVecMul w.U y = vecZero w.c1 → matVecMul w.V z = vecZero w.c2 →
    dotF y (matVecMul (L x) z) = FinField.zero

/-- A `(c1, c2)` subspace cover of a linear family `L : F^k → F^{m × n}`:
    matrices `U : F^{c1 × m}` and `V : F^{c2 × n}` such that
    `U y = 0 ∧ V z = 0 → y^T L(x) z = 0` for all `x ∈ F^k`. -/
def HasMatrixCover {m n k : Nat} (L : FVec F k → FMat F m n) (c1 c2 : Nat) : Prop :=
  ∃ (U : FMat F c1 m) (V : FMat F c2 n),
    ∀ (x : FVec F k) (y : FVec F m) (z : FVec F n),
      matVecMul U y = vecZero c1 → matVecMul V z = vecZero c2 →
      dotF y (matVecMul (L x) z) = FinField.zero

/-- Computable matrix-space cover constructor (pure data, zero proof terms inside recursion). -/
def buildCoverDataAux :
    (d : Nat) → {m n k : Nat} → (L : FVec F k → FMat F m n) → CoverData F m n
  | 0, m, n, _, _ => ⟨0, 0, matZero 0 m, matZero 0 n⟩
  | d + 1, m, n, k, L =>
      match findVec k (fun x => decide (0 < matRank (L x))) with
      | none => ⟨0, 0, matZero 0 m, matZero 0 n⟩
      | some x0 =>
          let A0 := L x0
          let r0 := matRank A0
          let kcA0 := rrefKernelCert A0
          let kcA0T := rrefKernelCert (matTrans A0)
          let K0 : FMat F n kcA0.free := kcA0.basis
          let P0 : FMat F kcA0T.free m := matTrans kcA0T.basis
          let S := sumVec k (fun x => matRank (L x))
          let S_col := sumVec k (fun x => matRank (matMul (L x) K0))
          if 2 * S_col + (FinField.q F) ^ k * r0 ≤ 2 * S then
            let w := buildCoverDataAux d (fun x => matMul (L x) K0)
            ⟨w.c1, r0 + w.c2, w.U, vconcat (pivRowsMat A0) (matMul w.V kcA0.coord)⟩
          else
            let w := buildCoverDataAux d (fun x => matMul P0 (L x))
            ⟨matRank (matTrans A0) + w.c1, w.c2,
             vconcat (pivRowsMat (matTrans A0)) (matMul w.U kcA0T.coord), w.V⟩

theorem buildCoverDataAux_spec :
    (d : Nat) → ∀ {m n k : Nat}, m + n ≤ d →
    (L : FVec F k → FMat F m n) →
    (∀ x y : FVec F k, L (vecAdd x y) = matAdd (L x) (L y)) →
    let w := buildCoverDataAux d L
    CoverDataValid L w ∧
    (FinField.q F) ^ k * (w.c1 + w.c2) ≤ 2 * sumVec k (fun x => matRank (L x))
  | 0, m, n, k, hd, L, _ => by
      dsimp [buildCoverDataAux, CoverDataValid]
      constructor
      · intro x y z _ _
        have hm : m = 0 := by omega
        subst hm; rfl
      · simp
  | d + 1, m, n, k, hd, L, hadd => by
      dsimp only [buildCoverDataAux]
      cases hf : findVec k (fun x => decide (0 < matRank (L x))) with
      | none =>
          dsimp [CoverDataValid]
          constructor
          · intro x y z _ _
            have hfalse := findVec_none k (fun x => decide (0 < matRank (L x))) hf x
            have hr0 : matRank (L x) = 0 := by
              by_cases hpos : 0 < matRank (L x)
              · have ht : decide (0 < matRank (L x)) = true := decide_eq_true hpos
                rw [ht] at hfalse; cases hfalse
              · omega
            have hLx0 : L x = matZero m n := (matRank_eq_zero_iff (L x)).mp hr0
            rw [hLx0, matVecMul_zeroMat]
            dsimp [dotF, vecZero]
            rw [sumF_congr m (fun i => FinField.mul_zero (y i)), sumF_zero]
          · simp
      | some x0 =>
          dsimp only
          let A0 := L x0
          let r0 := matRank A0
          let kcA0 := rrefKernelCert A0
          let kcA0T := rrefKernelCert (matTrans A0)
          let K0 : FMat F n kcA0.free := kcA0.basis
          let P0 : FMat F kcA0T.free m := matTrans kcA0T.basis
          let S := sumVec k (fun x => matRank (L x))
          let S_col := sumVec k (fun x => matRank (matMul (L x) K0))
          let S_row := sumVec k (fun x => matRank (matMul P0 (L x)))
          have hr0_pos : 0 < r0 :=
            of_decide_eq_true (findVec_some k (fun x => decide (0 < matRank (L x))) x0 hf)
          have havg : S_col + S_row + (FinField.q F) ^ k * r0 ≤ 2 * S := by
            have hpoint : ∀ x : FVec F k,
                matRank (matMul (L x) K0) + matRank (matMul P0 (L x)) + r0 ≤
                matRank (L x) + matRank (L (vecAdd x x0)) := by
              intro x
              have h1 := matRank_vconcat_add_hconcat_le A0 (L x)
              have h2 := matRank_mul_kernelBasis A0 (L x)
              have h3 := matRank_left_kernelBasis_mul A0 (L x)
              have hsum_eq : matAdd A0 (L x) = L (vecAdd x x0) := by
                rw [vecAdd_comm x x0, hadd x0 x]
              rw [hsum_eq] at h1
              dsimp [r0, K0, P0, kcA0, kcA0T]
              omega
            have hsum_le := sumVec_le k hpoint
            rw [sumVec_add, sumVec_add, sumVec_const, sumVec_add, sumVec_shift_inv k x0 (fun x => matRank (L x))] at hsum_le
            dsimp [S, S_col, S_row]
            omega
          by_cases hcol : 2 * S_col + (FinField.q F) ^ k * r0 ≤ 2 * S
          · have hcol_exp : 2 * sumVec k (fun x => matRank (matMul (L x) (rrefKernelCert (L x0)).basis)) +
                (FinField.q F) ^ k * matRank (L x0) ≤ 2 * sumVec k (fun x => matRank (L x)) := hcol
            simp only [hcol_exp, ite_true]
            let L' : FVec F k → FMat F m kcA0.free := fun x => matMul (L x) K0
            have hadd' : ∀ x y : FVec F k, L' (vecAdd x y) = matAdd (L' x) (L' y) := by
              intro x y; dsimp [L']; rw [hadd x y, matMul_add_left]
            have hdim' : m + kcA0.free ≤ d := by
              have hsz : r0 + kcA0.free = n := kcA0.size_eq
              omega
            have ih := buildCoverDataAux_spec d hdim' L' hadd'
            let w := buildCoverDataAux d L'
            rcases ih with ⟨hvan', hbd'⟩
            constructor
            · intro x y z hUy hVz
              rcases (matVecMul_vconcat_eq_zero_iff (pivRowsMat A0) (matMul w.V kcA0.coord) z).mp hVz with ⟨hApiv, hV'z⟩
              have hA0z : matVecMul A0 z = vecZero m := pivRowsMat_ker_bwd A0 z hApiv
              have hz_eq : matVecMul K0 (matVecMul kcA0.coord z) = z := kcA0.kernel_complete z hA0z
              rw [matMul_vec] at hV'z
              have h0 := hvan' x y (matVecMul kcA0.coord z) hUy hV'z
              change dotF y (matVecMul (matMul (L x) K0) (matVecMul kcA0.coord z)) = FinField.zero at h0
              rw [matMul_vec, hz_eq] at h0
              exact h0
            · have hbd_c : (FinField.q F) ^ k * (w.c1 + w.c2) ≤ 2 * S_col := hbd'
              have hdist : (FinField.q F) ^ k * (w.c1 + (r0 + w.c2)) =
                  (FinField.q F) ^ k * (w.c1 + w.c2) + (FinField.q F) ^ k * r0 := by
                rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
              change (FinField.q F) ^ k * (w.c1 + (r0 + w.c2)) ≤ 2 * S
              rw [hdist]; omega
          · have hcol_exp : ¬ (2 * sumVec k (fun x => matRank (matMul (L x) (rrefKernelCert (L x0)).basis)) +
                (FinField.q F) ^ k * matRank (L x0) ≤ 2 * sumVec k (fun x => matRank (L x))) := hcol
            simp only [hcol_exp, ite_false]
            let L'' : FVec F k → FMat F kcA0T.free n := fun x => matMul P0 (L x)
            have hadd'' : ∀ x y : FVec F k, L'' (vecAdd x y) = matAdd (L'' x) (L'' y) := by
              intro x y; dsimp [L'']; rw [hadd x y, matMul_add_right]
            have hdim'' : kcA0T.free + n ≤ d := by
              have hsz : matRank (matTrans A0) + kcA0T.free = m := kcA0T.size_eq
              have htr : matRank (matTrans A0) = r0 := matRank_trans A0
              omega
            have ih := buildCoverDataAux_spec d hdim'' L'' hadd''
            let w := buildCoverDataAux d L''
            rcases ih with ⟨hvan'', hbd''⟩
            constructor
            · intro x y z hUy hVz
              rcases (matVecMul_vconcat_eq_zero_iff (pivRowsMat (matTrans A0)) (matMul w.U kcA0T.coord) y).mp hUy with ⟨hATpiv, hU'y⟩
              have hATy : matVecMul (matTrans A0) y = vecZero n := pivRowsMat_ker_bwd (matTrans A0) y hATpiv
              have hy_eq : matVecMul kcA0T.basis (matVecMul kcA0T.coord y) = y := kcA0T.kernel_complete y hATy
              rw [matMul_vec] at hU'y
              have h0 := hvan'' x (matVecMul kcA0T.coord y) z hU'y hVz
              change dotF (matVecMul kcA0T.coord y) (matVecMul (matMul P0 (L x)) z) = FinField.zero at h0
              rw [matMul_vec] at h0
              have hdot := dotF_matVecMul_trans (matTrans kcA0T.basis) (matVecMul kcA0T.coord y) (matVecMul (L x) z)
              change dotF (matVecMul kcA0T.coord y) (matVecMul P0 (matVecMul (L x) z)) =
                     dotF (matVecMul kcA0T.basis (matVecMul kcA0T.coord y)) (matVecMul (L x) z) at hdot
              rw [hy_eq] at hdot
              rw [← hdot]; exact h0
            · have hbd_r : (FinField.q F) ^ k * (w.c1 + w.c2) ≤ 2 * S_row := hbd''
              have htr : matRank (matTrans A0) = r0 := matRank_trans A0
              change (FinField.q F) ^ k * ((matRank (matTrans A0) + w.c1) + w.c2) ≤ 2 * S
              rw [htr]
              have hdist : (FinField.q F) ^ k * ((r0 + w.c1) + w.c2) =
                  (FinField.q F) ^ k * (w.c1 + w.c2) + (FinField.q F) ^ k * r0 := by
                rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; omega
              rw [hdist]; omega

/-- Constructive matrix-space cover builder over any finite field `F_q`. -/
def buildMatrixCover {m n k : Nat} (L : FVec F k → FMat F m n) : CoverData F m n :=
  buildCoverDataAux (m + n) L

theorem buildMatrixCover_spec {m n k : Nat} (L : FVec F k → FMat F m n)
    (hadd : ∀ x y : FVec F k, L (vecAdd x y) = matAdd (L x) (L y)) :
    CoverDataValid L (buildMatrixCover L) ∧
    (FinField.q F) ^ k * ((buildMatrixCover L).c1 + (buildMatrixCover L).c2) ≤
      2 * sumVec k (fun x => matRank (L x)) :=
  buildCoverDataAux_spec (m + n) (Nat.le_refl _) L hadd

/-- **Matrix Space Cover-vs-Average-Rank Theorem (All Finite Fields F_q):**
    Every additive linear space of `m × n` matrices `L : F^k → F^{m × n}` admits
    a `(c1, c2)` subspace cover with `|F^k| * (c1 + c2) ≤ 2 * sum_{x ∈ F^k} rank(L x)`. -/
theorem matrix_space_cover_avg {m n k : Nat} (L : FVec F k → FMat F m n)
    (hadd : ∀ x y : FVec F k, L (vecAdd x y) = matAdd (L x) (L y)) :
    ∃ c1 c2 : Nat, HasMatrixCover L c1 c2 ∧
      (FinField.q F) ^ k * (c1 + c2) ≤ 2 * sumVec k (fun x => matRank (L x)) := by
  have h := buildMatrixCover_spec L hadd
  let w := buildMatrixCover L
  exact ⟨w.c1, w.c2, ⟨w.U, w.V, h.1⟩, h.2⟩

end MatrixCover

end LowCharRank
