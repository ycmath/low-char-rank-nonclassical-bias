/-
  LowCharRank.WeylDefectBridge — Grand Theorem B4:
  Exact Derivative Spectral & Collision-Defect Bridge for Binary Cubics,
  Combined Sharp Original-Phase Lower Bounds
    log_2 A(C) >= max{(1/2) AR(T_C), (1/4) max_h rk(T_C(h))},
  and Infinite-Family Separation Witnesses showing why derivative spectral mass
  (rather than raw original-phase Fourier l1 mass) is the exact algebraic bridge.

  Pure-core Lean 4 (v4.35.0): zero mathlib, complete kernel-checked proofs,
  zero choice axioms (strictly within [propext, Quot.sound]).
-/

import LowCharRank.SliceAnalytic3

namespace LowCharRank

section WeylDefect

/-! ### 1. Exact Integer Sums over F_2^n and Sign Character -/

def sumFinInt : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumFinInt m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨m, Nat.lt_succ_self m⟩

theorem sumFinInt_congr : (m : Nat) → {f g : Fin m → Int} →
    (∀ i, f i = g i) → sumFinInt m f = sumFinInt m g
  | 0, _, _, _ => rfl
  | m + 1, f, g, h => by
      dsimp [sumFinInt]
      rw [sumFinInt_congr m (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨m, Nat.lt_succ_self m⟩]

theorem sumFinInt_add : (m : Nat) → (f g : Fin m → Int) →
    sumFinInt m (fun i => f i + g i) = sumFinInt m f + sumFinInt m g
  | 0, _, _ => rfl
  | m + 1, f, g => by
      dsimp [sumFinInt]
      rw [sumFinInt_add m]
      omega

theorem sumFinInt_const : (m : Nat) → (c : Int) →
    sumFinInt m (fun _ => c) = (m : Int) * c
  | 0, _ => by simp [sumFinInt]
  | m + 1, c => by
      dsimp [sumFinInt]
      rw [sumFinInt_const m c]
      rw [Int.add_mul, Int.one_mul]

theorem sumFinInt_mul_left : (m : Nat) → (c : Int) → (f : Fin m → Int) →
    sumFinInt m (fun i => c * f i) = c * sumFinInt m f
  | 0, _, _ => by simp [sumFinInt]
  | m + 1, c, f => by
      dsimp [sumFinInt]
      rw [sumFinInt_mul_left m c, Int.mul_add]

theorem sumFinInt_mul_right : (m : Nat) → (f : Fin m → Int) → (c : Int) →
    sumFinInt m (fun i => f i * c) = sumFinInt m f * c
  | 0, _, _ => by simp [sumFinInt]
  | m + 1, f, c => by
      dsimp [sumFinInt]
      rw [sumFinInt_mul_right m _ c, Int.add_mul]

theorem sumFinInt_ofNat : (m : Nat) → (f : Fin m → Nat) →
    sumFinInt m (fun i => (f i : Int)) = (sumFin m f : Int)
  | 0, _ => rfl
  | m + 1, f => by
      dsimp [sumFinInt, sumFin]
      rw [sumFinInt_ofNat m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]

theorem sumFinInt_natAbs_le : (m : Nat) → (f : Fin m → Int) →
    (sumFinInt m f).natAbs ≤ sumFin m (fun i => (f i).natAbs)
  | 0, _ => Nat.le_refl 0
  | m + 1, f => by
      dsimp [sumFinInt, sumFin]
      have h1 := Int.natAbs_add_le (sumFinInt m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨m, Nat.lt_succ_self m⟩)
      have h2 := sumFinInt_natAbs_le m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      omega

theorem sumFinInt_swap : (a b : Nat) → (f : Fin a → Fin b → Int) →
    sumFinInt a (fun i => sumFinInt b (fun j => f i j)) =
    sumFinInt b (fun j => sumFinInt a (fun i => f i j))
  | 0, b, _ => by
      dsimp [sumFinInt]
      rw [sumFinInt_const, Int.mul_zero]
  | a + 1, b, f => by
      dsimp [sumFinInt]
      rw [sumFinInt_swap a b, ← sumFinInt_add]

def sumVecInt : (n : Nat) → (FVec F2 n → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | n + 1, f =>
      sumVecInt n (fun v => f (snocVec v false)) +
      sumVecInt n (fun v => f (snocVec v true))

theorem sumVec_F2_succ (n : Nat) (f : FVec F2 (n + 1) → Nat) :
    sumVec (n + 1) f =
      sumVec n (fun v => f (snocVec v false)) +
      sumVec n (fun v => f (snocVec v true)) := by
  dsimp [sumVec, sumFin, FinField.q, FinField.elems]
  simp only [Nat.zero_add]

theorem sumVecInt_congr : (n : Nat) → {f g : FVec F2 n → Int} →
    (∀ v, f v = g v) → sumVecInt n f = sumVecInt n g
  | 0, _, _, h => h _
  | n + 1, _, _, h => by
      dsimp [sumVecInt]
      rw [sumVecInt_congr n (fun v => h _), sumVecInt_congr n (fun v => h _)]

theorem sumVecInt_add : (n : Nat) → (f g : FVec F2 n → Int) →
    sumVecInt n (fun v => f v + g v) = sumVecInt n f + sumVecInt n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      dsimp [sumVecInt]
      rw [sumVecInt_add n, sumVecInt_add n]
      omega

theorem sumVecInt_const : (n : Nat) → (c : Int) →
    sumVecInt n (fun _ => c) = ((2 ^ n : Nat) : Int) * c
  | 0, c => by simp [sumVecInt]
  | n + 1, c => by
      dsimp [sumVecInt]
      rw [sumVecInt_const n c]
      have hpow : (2 : Int) ^ (n + 1) = ((2 ^ n : Nat) : Int) + ((2 ^ n : Nat) : Int) := by
        rw [Int.pow_succ]; change ((2 ^ n : Nat) : Int) * 2 = _; omega
      rw [hpow, Int.add_mul]

theorem sumVecInt_mul_left : (n : Nat) → (c : Int) → (f : FVec F2 n → Int) →
    sumVecInt n (fun v => c * f v) = c * sumVecInt n f
  | 0, _, _ => rfl
  | n + 1, c, f => by
      dsimp [sumVecInt]
      rw [sumVecInt_mul_left n c, sumVecInt_mul_left n c, Int.mul_add]

theorem sumVecInt_mul_right : (n : Nat) → (f : FVec F2 n → Int) → (c : Int) →
    sumVecInt n (fun v => f v * c) = sumVecInt n f * c
  | 0, _, _ => rfl
  | n + 1, f, c => by
      dsimp [sumVecInt]
      rw [sumVecInt_mul_right n _ c, sumVecInt_mul_right n _ c, Int.add_mul]

theorem sumVecInt_ofNat : (n : Nat) → (f : FVec F2 n → Nat) →
    sumVecInt n (fun v => (f v : Int)) = (sumVec n f : Int)
  | 0, _ => rfl
  | n + 1, f => by
      rw [sumVec_F2_succ]
      dsimp [sumVecInt]
      rw [sumVecInt_ofNat n (fun v => f (snocVec v false)),
          sumVecInt_ofNat n (fun v => f (snocVec v true))]

theorem sumVecInt_natAbs_le : (n : Nat) → (f : FVec F2 n → Int) →
    (sumVecInt n f).natAbs ≤ sumVec n (fun v => (f v).natAbs)
  | 0, _ => Nat.le_refl _
  | n + 1, f => by
      rw [sumVec_F2_succ]
      dsimp [sumVecInt]
      have h1 := Int.natAbs_add_le
        (sumVecInt n (fun v => f (snocVec v false)))
        (sumVecInt n (fun v => f (snocVec v true)))
      have h2 := sumVecInt_natAbs_le n (fun v => f (snocVec v false))
      have h3 := sumVecInt_natAbs_le n (fun v => f (snocVec v true))
      omega

theorem sumVecInt_swap : (n1 n2 : Nat) → (f : FVec F2 n1 → FVec F2 n2 → Int) →
    sumVecInt n1 (fun u => sumVecInt n2 (fun v => f u v)) =
    sumVecInt n2 (fun v => sumVecInt n1 (fun u => f u v))
  | 0, n2, _ => rfl
  | n1 + 1, n2, f => by
      dsimp [sumVecInt]
      rw [sumVecInt_swap n1 n2, sumVecInt_swap n1 n2, ← sumVecInt_add]

theorem sumVecInt_shift_inv : (n : Nat) → (a : FVec F2 n) → (f : FVec F2 n → Int) →
    sumVecInt n (fun v => f (vecAdd v a)) = sumVecInt n f
  | 0, a, f => by
      dsimp [sumVecInt]
      congr 1; funext i; exact Fin.elim0 i
  | n + 1, a, f => by
      dsimp [sumVecInt]
      have hstep : ∀ (c : F2) (v : FVec F2 n),
          vecAdd (snocVec v c) a = snocVec (vecAdd v (initVec a)) (FinField.add c (a ⟨n, Nat.lt_succ_self n⟩)) := by
        intro c v; rw [← snocVec_add, snocVec_init_last]
      rw [sumVecInt_congr n (fun v => congrArg f (hstep false v)),
          sumVecInt_congr n (fun v => congrArg f (hstep true v)),
          sumVecInt_shift_inv n (initVec a) (fun v => f (snocVec v (FinField.add false (a ⟨n, Nat.lt_succ_self n⟩)))),
          sumVecInt_shift_inv n (initVec a) (fun v => f (snocVec v (FinField.add true (a ⟨n, Nat.lt_succ_self n⟩))))]
      cases ha : a ⟨n, Nat.lt_succ_self n⟩
      · rfl
      · change sumVecInt n (fun v => f (snocVec v true)) + sumVecInt n (fun v => f (snocVec v false)) = _
        omega

theorem sumVecInt_delta : (n : Nat) → (a : FVec F2 n) → (f : FVec F2 n → Int) →
    sumVecInt n (fun v => if v = a then f v else 0) = f a
  | 0, a, f => by
      dsimp [sumVecInt]
      have heq : (fun i => Fin.elim0 i) = a := by funext i; exact Fin.elim0 i
      rw [heq]; simp
  | n + 1, a, f => by
      dsimp [sumVecInt]
      have hbranch : ∀ (c : F2),
          sumVecInt n (fun v => if snocVec v c = a then f (snocVec v c) else 0) =
          if c = a ⟨n, Nat.lt_succ_self n⟩ then f a else 0 := by
        intro c
        by_cases hc : c = a ⟨n, Nat.lt_succ_self n⟩
        · simp only [hc, ite_true]
          have hcond : ∀ v : FVec F2 n,
              (if snocVec v (a ⟨n, Nat.lt_succ_self n⟩) = a then f (snocVec v (a ⟨n, Nat.lt_succ_self n⟩)) else 0) =
              (if v = initVec a then f (snocVec v (a ⟨n, Nat.lt_succ_self n⟩)) else 0) := by
            intro v
            by_cases hv : v = initVec a
            · subst hv
              have heq : snocVec (initVec a) (a ⟨n, Nat.lt_succ_self n⟩) = a := snocVec_init_last a
              simp only [heq, ite_true]
            · have hne : snocVec v (a ⟨n, Nat.lt_succ_self n⟩) ≠ a := by
                intro heq; apply hv; funext i
                have hi := congrFun heq ⟨i.1, Nat.lt_succ_of_lt i.2⟩
                dsimp [snocVec] at hi; simp [i.2] at hi; exact hi
              simp [hv, hne]
          rw [sumVecInt_congr n hcond, sumVecInt_delta n (initVec a), snocVec_init_last]
        · simp only [hc, ite_false]
          have hzero : ∀ v : FVec F2 n,
              (if snocVec v c = a then f (snocVec v c) else 0) = 0 := by
            intro v
            have hne : snocVec v c ≠ a := by
              intro heq
              have hl := congrFun heq ⟨n, Nat.lt_succ_self n⟩
              dsimp [snocVec] at hl; simp at hl
              exact hc hl
            simp [hne]
          rw [sumVecInt_congr n hzero, sumVecInt_const, Int.mul_zero]
      rw [hbranch false, hbranch true]
      cases a ⟨n, Nat.lt_succ_self n⟩ <;> simp

theorem sumVecInt_kernel_eq {m n : Nat} (A : FMat F2 m n) (g : FVec F2 n → Int) :
    let kc := rrefKernelCert A
    sumVecInt n (fun z => if isZeroVec (matVecMul A z) then g z else 0) =
    sumVecInt kc.free (fun u => g (matVecMul kc.basis u)) := by
  intro kc
  have hlhs : ∀ z : FVec F2 n,
      (if isZeroVec (matVecMul A z) then g z else 0) =
      sumVecInt kc.free (fun u => if matVecMul kc.basis u = z then g z else 0) := by
    intro z
    by_cases hz : matVecMul A z = vecZero m
    · rw [(isZeroVec_true_iff _).mpr hz]; simp only [ite_true]
      let u0 := matVecMul kc.coord z
      have huniq : ∀ u : FVec F2 kc.free, matVecMul kc.basis u = z ↔ u = u0 := by
        intro u; constructor
        · intro hu; dsimp [u0]; rw [← hu, ← matMul_vec, kc.coord_left_inverse, matVecMul_id]
        · intro hu; subst hu; exact kc.kernel_complete z hz
      have hcongr : ∀ u : FVec F2 kc.free,
          (if matVecMul kc.basis u = z then g z else 0) = (if u = u0 then g z else 0) := by
        intro u; by_cases hu : u = u0
        · subst hu
          have heq : matVecMul kc.basis u0 = z := (huniq u0).mpr rfl
          simp only [heq, ite_true]
        · have hne : matVecMul kc.basis u ≠ z := fun h => hu ((huniq u).mp h)
          simp [hu, hne]
      rw [sumVecInt_congr kc.free hcongr, sumVecInt_delta kc.free u0 (fun _ => g z)]
    · rw [(isZeroVec_false_iff _).mpr hz]; simp only [Bool.false_eq_true, ite_false]
      have hzero : ∀ u : FVec F2 kc.free, (if matVecMul kc.basis u = z then g z else 0) = 0 := by
        intro u
        have hne : matVecMul kc.basis u ≠ z := by
          intro heq; apply hz; rw [← heq, ← matMul_vec, kc.kernel_sound, matVecMul_zeroMat]
        simp [hne]
      rw [sumVecInt_congr kc.free hzero, sumVecInt_const, Int.mul_zero]
  rw [sumVecInt_congr n hlhs, sumVecInt_swap]
  refine sumVecInt_congr kc.free (fun u => ?_)
  have hsym : ∀ z : FVec F2 n,
      (if matVecMul kc.basis u = z then g z else 0) = (if z = matVecMul kc.basis u then g z else 0) := by
    intro z; by_cases h : z = matVecMul kc.basis u
    · simp [h]
    · have h' : matVecMul kc.basis u ≠ z := fun heq => h heq.symm
      simp [h, h']
  rw [sumVecInt_congr n hsym, sumVecInt_delta n (matVecMul kc.basis u) g]

theorem sumVecInt_append (n1 : Nat) : (n2 : Nat) → (g : FVec F2 (n1 + n2) → Int) →
    sumVecInt (n1 + n2) g = sumVecInt n1 (fun u => sumVecInt n2 (fun v => g (concatVec u v)))
  | 0, g => by
      dsimp [sumVecInt]
      refine sumVecInt_congr n1 (fun u => ?_)
      congr 1; funext i; dsimp [concatVec]; simp [i.2]
  | n2 + 1, g => by
      change sumVecInt ((n1 + n2) + 1) g = _
      dsimp [sumVecInt]
      rw [sumVecInt_append n1 n2 (fun w => g (snocVec w false)),
          sumVecInt_append n1 n2 (fun w => g (snocVec w true)),
          ← sumVecInt_add]
      refine sumVecInt_congr n1 (fun u => ?_)
      rw [sumVecInt_congr n2 (fun v => congrArg g (appendVec_snoc u v false)),
          sumVecInt_congr n2 (fun v => congrArg g (appendVec_snoc u v true))]

/-! ### 2. Sign Character, Orthogonality, and Exact Walsh Transform -/

def signF2 (b : F2) : Int := if b then -1 else 1

theorem signF2_add (a b : F2) : signF2 (FinField.add a b) = signF2 a * signF2 b := by
  cases a <;> cases b <;> rfl

theorem signF2_sq (a : F2) : signF2 a * signF2 a = 1 := by
  cases a <;> rfl

theorem signF2_natAbs (a : F2) : (signF2 a).natAbs = 1 := by
  cases a <;> rfl

theorem F2_add_self (a : F2) : FinField.add a a = FinField.zero := by
  cases a <;> rfl

theorem vecAdd_self_F2 {n : Nat} (v : FVec F2 n) : vecAdd v v = vecZero n := by
  funext i; exact F2_add_self (v i)

theorem dotF_snoc {n : Nat} (u : FVec F2 n) (c : F2) (v : FVec F2 (n + 1)) :
    dotF (snocVec u c) v = FinField.add (dotF u (initVec v)) (FinField.mul c (v ⟨n, Nat.lt_succ_self n⟩)) := by
  dsimp [dotF, sumF, snocVec, initVec]
  congr 1
  · refine sumF_congr n (fun i => ?_)
    simp [i.2]
  · simp

theorem dotF_add_left {n : Nat} (u v w : FVec F2 n) :
    dotF (vecAdd u v) w = FinField.add (dotF u w) (dotF v w) := by
  dsimp [dotF, vecAdd]
  rw [← sumF_add]
  exact sumF_congr n (fun i => FinField.add_mul (u i) (v i) (w i))

theorem dotF_add_right {n : Nat} (u v w : FVec F2 n) :
    dotF u (vecAdd v w) = FinField.add (dotF u v) (dotF u w) := by
  dsimp [dotF, vecAdd]
  rw [← sumF_add]
  exact sumF_congr n (fun i => FinField.mul_add (u i) (v i) (w i))

theorem dotF_zero_left {n : Nat} (v : FVec F2 n) : dotF (vecZero n) v = FinField.zero := by
  dsimp [dotF, vecZero]
  rw [sumF_congr n (fun i => FinField.zero_mul (v i)), sumF_zero]

theorem dotF_zero_right {n : Nat} (u : FVec F2 n) : dotF u (vecZero n) = FinField.zero := by
  dsimp [dotF, vecZero]
  rw [sumF_congr n (fun i => FinField.mul_zero (u i)), sumF_zero]

theorem dotF_append {n1 n2 : Nat} (u1 v1 : FVec F2 n1) (u2 v2 : FVec F2 n2) :
    dotF (concatVec u1 u2) (concatVec v1 v2) = FinField.add (dotF u1 v1) (dotF u2 v2) := by
  dsimp [dotF]
  rw [sumF_append]
  congr 1
  · refine sumF_congr n1 (fun i => ?_)
    dsimp [concatVec]; simp [i.2]
  · refine sumF_congr n2 (fun j => ?_)
    dsimp [concatVec]
    have hnot : ¬ (n1 + j.1 < n1) := by omega
    simp only [hnot, dite_false]
    have hidx : (⟨n1 + j.1 - n1, by omega⟩ : Fin n2) = j := Fin.ext (by dsimp only; omega)
    rw [hidx]

/-- Exact character orthogonality over `F_2^n`. -/
theorem sumVecInt_char_orth : (n : Nat) → (v : FVec F2 n) →
    sumVecInt n (fun x => signF2 (dotF x v)) = if v = vecZero n then ((2 ^ n : Nat) : Int) else 0
  | 0, v => by
      have hv : v = vecZero 0 := by funext i; exact Fin.elim0 i
      subst hv; rfl
  | n + 1, v => by
      dsimp [sumVecInt]
      have h0 : ∀ u : FVec F2 n, signF2 (dotF (snocVec u false) v) = signF2 (dotF u (initVec v)) := by
        intro u; rw [dotF_snoc]
        change signF2 (xor (dotF u (initVec v)) (false && _)) = _
        simp
      have h1 : ∀ u : FVec F2 n,
          signF2 (dotF (snocVec u true) v) =
          signF2 (v ⟨n, Nat.lt_succ_self n⟩) * signF2 (dotF u (initVec v)) := by
        intro u; rw [dotF_snoc, signF2_add, Int.mul_comm]
        congr 1
      rw [sumVecInt_congr n h0, sumVecInt_congr n h1, sumVecInt_mul_left, sumVecInt_char_orth n (initVec v)]
      cases hlast : v ⟨n, Nat.lt_succ_self n⟩
      · change (if initVec v = vecZero n then ((2 ^ n : Nat) : Int) else 0) +
               1 * (if initVec v = vecZero n then ((2 ^ n : Nat) : Int) else 0) = _
        by_cases hi : initVec v = vecZero n
        · have hvz : v = vecZero (n + 1) := by
            funext i
            by_cases hlt : i.1 < n
            · exact congrFun hi ⟨i.1, hlt⟩
            · have hi_eq : i.1 = n := by have := i.2; omega
              have heq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi_eq
              rw [heq]; exact hlast
          rw [hi, hvz]; simp only [ite_true, Int.one_mul]
          have hpow : (2 : Int) ^ (n + 1) = ((2 ^ n : Nat) : Int) + ((2 ^ n : Nat) : Int) := by
            rw [Int.pow_succ]; change ((2 ^ n : Nat) : Int) * 2 = _; omega
          exact hpow.symm
        · have hvne : v ≠ vecZero (n + 1) := by
            intro heq; apply hi; funext i; exact congrFun heq ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          simp [hi, hvne]
      · have hvne : v ≠ vecZero (n + 1) := by
          intro heq
          have hl := congrFun heq ⟨n, Nat.lt_succ_self n⟩
          rw [hlast] at hl; exact Bool.noConfusion hl
        change (if initVec v = vecZero n then ((2 ^ n : Nat) : Int) else 0) +
               (-1) * (if initVec v = vecZero n then ((2 ^ n : Nat) : Int) else 0) = _
        simp only [hvne, ite_false]
        omega

/-- Homomorphism sign-sum dichotomy over `F_2^k`: either `0` or `2^k`. -/
theorem sumVecInt_hom_dichotomy : (k : Nat) → (h : FVec F2 k → F2) →
    (∀ u v, h (vecAdd u v) = FinField.add (h u) (h v)) →
    sumVecInt k (fun u => signF2 (h u)) = 0 ∨ sumVecInt k (fun u => signF2 (h u)) = ((2 ^ k : Nat) : Int)
  | 0, h, hhom => by
      dsimp [sumVecInt]
      have hz := hhom (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      have heq : vecAdd (F := F2) (fun i : Fin 0 => Fin.elim0 i) (fun i => Fin.elim0 i) = (fun i => Fin.elim0 i) := by
        funext i; exact Fin.elim0 i
      rw [heq, F2_add_self] at hz
      right; rw [hz]; rfl
  | k + 1, h, hhom => by
      dsimp [sumVecInt]
      let h0 : FVec F2 k → F2 := fun u => h (snocVec u false)
      have h0_hom : ∀ u v, h0 (vecAdd u v) = FinField.add (h0 u) (h0 v) := by
        intro u v; dsimp [h0]
        have hsn : snocVec (vecAdd u v) false = vecAdd (snocVec u false) (snocVec v false) := by
          funext i; dsimp [snocVec, vecAdd]
          split
          · rfl
          · rfl
        rw [hsn, hhom]
      let e_last : FVec F2 (k + 1) := snocVec (vecZero k) true
      have h1 : ∀ u : FVec F2 k, signF2 (h (snocVec u true)) = signF2 (h e_last) * signF2 (h0 u) := by
        intro u
        have hsn : snocVec u true = vecAdd (snocVec u false) e_last := by
          funext i; dsimp [e_last, snocVec, vecAdd, vecZero]
          split
          · exact (FinField.add_zero (u _)).symm
          · rfl
        rw [hsn, hhom, signF2_add, Int.mul_comm]
      rw [sumVecInt_congr k h1, sumVecInt_mul_left]
      cases he : h e_last
      · rcases sumVecInt_hom_dichotomy k h0 h0_hom with hzero | hfull
        · left; dsimp [h0] at hzero; rw [hzero]; rfl
        · right; dsimp [h0] at hfull; rw [hfull]
          change ((2 ^ k : Nat) : Int) + 1 * ((2 ^ k : Nat) : Int) = ((2 ^ (k + 1) : Nat) : Int)
          have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
          rw [hpow, Int.one_mul]; rfl
      · left
        change sumVecInt k (fun v => signF2 (h (snocVec v false))) +
               (-1) * sumVecInt k (fun v => signF2 (h (snocVec v false))) = 0
        omega

/-- Exact integer Walsh-Hadamard transform of `f : F_2^n -> F_2`. -/
def walshInt {n : Nat} (f : FVec F2 n → F2) (xi : FVec F2 n) : Int :=
  sumVecInt n (fun x => signF2 (FinField.add (f x) (dotF x xi)))

/-- Exact integer numerator of the Fourier `l_1` norm: `A(f) = fourierL1Num f / 2^n`. -/
def fourierL1Num {n : Nat} (f : FVec F2 n → F2) : Nat :=
  sumVec n (fun xi => (walshInt f xi).natAbs)

/-- Exact integer l1-Weyl collision defect numerator:
    `Delta_min(f) = N^3 * (A(f) - 1) = (2^n)^2 * fourierL1Num f - (2^n)^3`. -/
def collisionDefectNum {n : Nat} (f : FVec F2 n → F2) : Nat :=
  (2 ^ n) ^ 2 * fourierL1Num f - (2 ^ n) ^ 3

/-- First-order discrete derivative `deriv1 f h x = f(x + h) + f(x)`. -/
def deriv1 {n : Nat} (f : FVec F2 n → F2) (h : FVec F2 n) : FVec F2 n → F2 :=
  fun x => FinField.add (f (vecAdd x h)) (f x)

/-! ### 3. Parseval, Inversion, Convolution, Submultiplicativity & Fourth Moment -/

theorem int_natAbs_sq (a : Int) : ((a.natAbs ^ 2 : Nat) : Int) = a * a := by
  have h1 : a.natAbs ^ 2 = a.natAbs * a.natAbs := by rw [Nat.pow_succ, Nat.pow_one]
  rw [h1]
  cases a with
  | ofNat k => rfl
  | negSucc k =>
      have h2 : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
      rw [Int.natAbs_negSucc, h2, Int.neg_mul_neg]
      rfl

theorem int_natAbs_pow4 (a : Int) : ((a.natAbs ^ 4 : Nat) : Int) = a * a * a * a := by
  have h4 : a.natAbs ^ 4 = (a.natAbs ^ 2) * (a.natAbs ^ 2) := by
    rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add]
  rw [h4, Int.natCast_mul, int_natAbs_sq, ← Int.mul_assoc]

/-- Exact integer Parseval identity over `F_2^n`: `sum_xi |W_f(xi)|^2 = (2^n)^2`. -/
theorem parseval_walshInt {n : Nat} (f : FVec F2 n → F2) :
    sumVec n (fun xi => (walshInt f xi).natAbs ^ 2) = (2 ^ n) ^ 2 := by
  apply Int.ofNat.inj
  change ((sumVec n (fun xi => (walshInt f xi).natAbs ^ 2) : Nat) : Int) = (((2 ^ n) ^ 2 : Nat) : Int)
  rw [← sumVecInt_ofNat]
  rw [sumVecInt_congr n (fun xi => int_natAbs_sq (walshInt f xi))]
  have hexp : ∀ xi : FVec F2 n,
      walshInt f xi * walshInt f xi =
      sumVecInt n (fun x => sumVecInt n (fun y =>
        signF2 (FinField.add (f x) (f y)) * signF2 (dotF (vecAdd x y) xi))) := by
    intro xi; dsimp [walshInt]
    rw [← sumVecInt_mul_right]
    refine sumVecInt_congr n (fun x => ?_)
    rw [← sumVecInt_mul_left]
    refine sumVecInt_congr n (fun y => ?_)
    rw [signF2_add, signF2_add, signF2_add, dotF_add_left, signF2_add]
    rw [Int.mul_assoc, Int.mul_left_comm (signF2 (dotF x xi)), ← Int.mul_assoc, ← Int.mul_assoc]
  rw [sumVecInt_congr n hexp, sumVecInt_swap]
  have hinner : ∀ x : FVec F2 n,
      sumVecInt n (fun xi => sumVecInt n (fun y =>
        signF2 (FinField.add (f x) (f y)) * signF2 (dotF (vecAdd x y) xi))) = Int.ofNat (2 ^ n) := by
    intro x
    rw [sumVecInt_swap]
    have hy : ∀ y : FVec F2 n,
        sumVecInt n (fun xi => signF2 (FinField.add (f x) (f y)) * signF2 (dotF (vecAdd x y) xi)) =
        if y = x then Int.ofNat (2 ^ n) else 0 := by
      intro y
      rw [sumVecInt_mul_left]
      have hcomm : ∀ xi : FVec F2 n, dotF (vecAdd x y) xi = dotF xi (vecAdd x y) := by
        intro xi; dsimp [dotF]; exact sumF_congr n (fun i => FinField.mul_comm _ _)
      rw [sumVecInt_congr n (fun xi => congrArg signF2 (hcomm xi)), sumVecInt_char_orth]
      by_cases hyx : y = x
      · subst hyx
        rw [vecAdd_self_F2, F2_add_self]; simp [signF2]
      · have hne : vecAdd x y ≠ vecZero n := by
          intro h0; apply hyx; funext i
          have hi := congrFun h0 i
          dsimp [vecAdd, vecZero] at hi
          cases hx : x i <;> cases hy' : y i <;> rw [hx, hy'] at hi <;> first | rfl | exact Bool.noConfusion hi
        simp [hyx, hne]
    rw [sumVecInt_congr n hy, sumVecInt_delta n x (fun _ => Int.ofNat (2 ^ n))]
  rw [sumVecInt_congr n hinner, sumVecInt_const]
  change ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) = (((2 ^ n) ^ 2 : Nat) : Int)
  rw [← Int.natCast_mul, Nat.pow_succ, Nat.pow_one]

/-- Exact Walsh inversion formula over `F_2^n`. -/
theorem walshInt_inversion {n : Nat} (f : FVec F2 n → F2) (x : FVec F2 n) :
    sumVecInt n (fun xi => walshInt f xi * signF2 (dotF x xi)) =
    Int.ofNat (2 ^ n) * signF2 (f x) := by
  have hexp : ∀ xi : FVec F2 n,
      walshInt f xi * signF2 (dotF x xi) =
      sumVecInt n (fun y => signF2 (f y) * signF2 (dotF xi (vecAdd y x))) := by
    intro xi; dsimp [walshInt]
    rw [← sumVecInt_mul_right]
    refine sumVecInt_congr n (fun y => ?_)
    rw [signF2_add, Int.mul_assoc]
    congr 1
    rw [← signF2_add, dotF_add_right]
    congr 1
    have hc1 : dotF y xi = dotF xi y := sumF_congr n (fun i => FinField.mul_comm _ _)
    have hc2 : dotF x xi = dotF xi x := sumF_congr n (fun i => FinField.mul_comm _ _)
    rw [hc1, hc2]
  rw [sumVecInt_congr n hexp, sumVecInt_swap]
  have hy : ∀ y : FVec F2 n,
      sumVecInt n (fun xi => signF2 (f y) * signF2 (dotF xi (vecAdd y x))) =
      if y = x then Int.ofNat (2 ^ n) * signF2 (f y) else 0 := by
    intro y
    rw [sumVecInt_mul_left, sumVecInt_char_orth]
    by_cases hyx : y = x
    · subst hyx; rw [vecAdd_self_F2]; simp [Int.mul_comm]
    · have hne : vecAdd y x ≠ vecZero n := by
        intro h0; apply hyx; funext i
        have hi := congrFun h0 i
        dsimp [vecAdd, vecZero] at hi
        cases hy' : y i <;> cases hx' : x i <;> rw [hy', hx'] at hi <;> first | rfl | exact Bool.noConfusion hi
      simp [hyx, hne]
  rw [sumVecInt_congr n hy, sumVecInt_delta n x (fun y => Int.ofNat (2 ^ n) * signF2 (f y))]

/-- `fourierL1Num f ≥ 2^n`, i.e., `A(f) ≥ 1` for every Boolean function `f`. -/
theorem fourierL1Num_ge_pow {n : Nat} (f : FVec F2 n → F2) :
    2 ^ n ≤ fourierL1Num f := by
  have hinv := walshInt_inversion f (vecZero n)
  have hzero : ∀ xi : FVec F2 n, walshInt f xi * signF2 (dotF (vecZero n) xi) = walshInt f xi := by
    intro xi; rw [dotF_zero_left]; change walshInt f xi * 1 = _; exact Int.mul_one _
  rw [sumVecInt_congr n hzero] at hinv
  have habs := congrArg Int.natAbs hinv
  rw [Int.natAbs_mul, signF2_natAbs, Nat.mul_one] at habs
  have hnat : (Int.ofNat (2 ^ n)).natAbs = 2 ^ n := rfl
  rw [hnat] at habs
  have hle := sumVecInt_natAbs_le n (walshInt f)
  rw [habs] at hle
  exact hle

/-- Non-truncating identity for the l1-Weyl collision defect numerator. -/
theorem collisionDefectNum_add {n : Nat} (f : FVec F2 n → F2) :
    (2 ^ n) ^ 3 + collisionDefectNum f = (2 ^ n) ^ 2 * fourierL1Num f := by
  dsimp [collisionDefectNum]
  have hge := fourierL1Num_ge_pow f
  have hmul : (2 ^ n) ^ 2 * 2 ^ n ≤ (2 ^ n) ^ 2 * fourierL1Num f := Nat.mul_le_mul_left _ hge
  have hpow3 : (2 ^ n) ^ 3 = (2 ^ n) ^ 2 * 2 ^ n := Nat.pow_succ (2 ^ n) 2
  omega

/-- Exact discrete Walsh convolution identity:
    `2^n * W_{f+g}(xi) = sum_eta W_f(eta) * W_g(xi + eta)`. -/
theorem walshInt_convolution {n : Nat} (f g : FVec F2 n → F2) (xi : FVec F2 n) :
    Int.ofNat (2 ^ n) * walshInt (fun x => FinField.add (f x) (g x)) xi =
    sumVecInt n (fun eta => walshInt f eta * walshInt g (vecAdd xi eta)) := by
  have hexp : ∀ eta : FVec F2 n,
      walshInt f eta * walshInt g (vecAdd xi eta) =
      sumVecInt n (fun x => sumVecInt n (fun y =>
        signF2 (FinField.add (FinField.add (f x) (g y)) (dotF y xi)) *
        signF2 (dotF eta (vecAdd x y)))) := by
    intro eta; dsimp [walshInt]
    rw [← sumVecInt_mul_right]
    refine sumVecInt_congr n (fun x => ?_)
    rw [← sumVecInt_mul_left]
    refine sumVecInt_congr n (fun y => ?_)
    rw [signF2_add, signF2_add, signF2_add, signF2_add, dotF_add_right, signF2_add,
        dotF_add_right, signF2_add]
    have hc1 : dotF x eta = dotF eta x := sumF_congr n (fun i => FinField.mul_comm _ _)
    have hc2 : dotF y eta = dotF eta y := sumF_congr n (fun i => FinField.mul_comm _ _)
    rw [hc1, hc2]
    have hre : ∀ a b c d e : Int, a * b * (c * (d * e)) = a * c * d * (b * e) := by
      intro a b c d e
      rw [Int.mul_assoc a b, Int.mul_left_comm b c, Int.mul_left_comm b d, ← Int.mul_assoc a c,
          ← Int.mul_assoc (a * c) d]
    exact hre _ _ _ _ _
  rw [sumVecInt_congr n hexp, sumVecInt_swap]
  have hx : ∀ x : FVec F2 n,
      sumVecInt n (fun eta => sumVecInt n (fun y =>
        signF2 (FinField.add (FinField.add (f x) (g y)) (dotF y xi)) *
        signF2 (dotF eta (vecAdd x y)))) =
      Int.ofNat (2 ^ n) * signF2 (FinField.add (FinField.add (f x) (g x)) (dotF x xi)) := by
    intro x
    rw [sumVecInt_swap]
    have hy : ∀ y : FVec F2 n,
        sumVecInt n (fun eta =>
          signF2 (FinField.add (FinField.add (f x) (g y)) (dotF y xi)) *
          signF2 (dotF eta (vecAdd x y))) =
        if y = x then Int.ofNat (2 ^ n) * signF2 (FinField.add (FinField.add (f x) (g y)) (dotF y xi)) else 0 := by
      intro y
      rw [sumVecInt_mul_left, sumVecInt_char_orth]
      by_cases hyx : y = x
      · subst hyx; rw [vecAdd_self_F2]; simp [Int.mul_comm]
      · have hne : vecAdd x y ≠ vecZero n := by
          intro h0; apply hyx; funext i
          have hi := congrFun h0 i
          dsimp [vecAdd, vecZero] at hi
          cases hx' : x i <;> cases hy' : y i <;> rw [hx', hy'] at hi <;> first | rfl | exact Bool.noConfusion hi
        simp [hyx, hne]
    rw [sumVecInt_congr n hy, sumVecInt_delta n x]
  rw [sumVecInt_congr n hx, sumVecInt_mul_left]
  rfl

/-- Exact submultiplicativity of Fourier `l_1` norm:
    `2^n * fourierL1Num (f + g) ≤ fourierL1Num f * fourierL1Num g`. -/
theorem fourierL1Num_add_le {n : Nat} (f g : FVec F2 n → F2) :
    2 ^ n * fourierL1Num (fun x => FinField.add (f x) (g x)) ≤
    fourierL1Num f * fourierL1Num g := by
  dsimp [fourierL1Num]
  rw [← sumVec_mul_left]
  have hpt : ∀ xi : FVec F2 n,
      2 ^ n * (walshInt (fun x => FinField.add (f x) (g x)) xi).natAbs ≤
      sumVec n (fun eta => (walshInt f eta).natAbs * (walshInt g (vecAdd xi eta)).natAbs) := by
    intro xi
    have hconv := congrArg Int.natAbs (walshInt_convolution f g xi)
    rw [Int.natAbs_mul] at hconv
    have hnat : (Int.ofNat (2 ^ n)).natAbs = 2 ^ n := rfl
    rw [hnat] at hconv
    rw [hconv]
    have htri := sumVecInt_natAbs_le n (fun eta => walshInt f eta * walshInt g (vecAdd xi eta))
    refine Nat.le_trans htri (Nat.le_of_eq ?_)
    exact sumVec_congr n (fun eta => Int.natAbs_mul _ _)
  have hsum : sumVec n (fun xi => 2 ^ n * (walshInt (fun x => FinField.add (f x) (g x)) xi).natAbs) ≤
      sumVec n (fun xi => sumVec n (fun eta => (walshInt f eta).natAbs * (walshInt g (vecAdd xi eta)).natAbs)) := by
    -- Pointwise monotonicity of sumVec
    have hmono : ∀ (k : Nat) (a b : FVec F2 k → Nat), (∀ v, a v ≤ b v) → sumVec k a ≤ sumVec k b := by
      intro k
      induction k with
      | zero => intro a b h; exact h _
      | succ k ih =>
          intro a b h
          rw [sumVec_F2_succ, sumVec_F2_succ]
          exact Nat.add_le_add (ih _ _ (fun v => h _)) (ih _ _ (fun v => h _))
    exact hmono n _ _ hpt
  refine Nat.le_trans hsum (Nat.le_of_eq ?_)
  rw [sumVec_swap]
  have hinner : ∀ eta : FVec F2 n,
      sumVec n (fun xi => (walshInt f eta).natAbs * (walshInt g (vecAdd xi eta)).natAbs) =
      (walshInt f eta).natAbs * sumVec n (fun xi => (walshInt g xi).natAbs) := by
    intro eta
    rw [sumVec_mul_left, sumVec_shift_inv n eta (fun xi => (walshInt g xi).natAbs)]
  rw [sumVec_congr n hinner]
  have hmulr : ∀ (k c : Nat) (a : FVec F2 k → Nat), sumVec k (fun v => a v * c) = sumVec k a * c := by
    intro k c a
    rw [sumVec_congr k (fun v => Nat.mul_comm (a v) c), sumVec_mul_left, Nat.mul_comm]
  exact hmulr n _ _

theorem fourierL1Num_shift {n : Nat} (f : FVec F2 n → F2) (h : FVec F2 n) :
    fourierL1Num (fun x => f (vecAdd x h)) = fourierL1Num f := by
  dsimp [fourierL1Num]
  refine sumVec_congr n (fun xi => ?_)
  have hw : walshInt (fun x => f (vecAdd x h)) xi = signF2 (dotF h xi) * walshInt f xi := by
    dsimp [walshInt]
    have hre : ∀ x : FVec F2 n,
        signF2 (FinField.add (f (vecAdd x h)) (dotF x xi)) =
        signF2 (dotF h xi) * signF2 (FinField.add (f (vecAdd x h)) (dotF (vecAdd x h) xi)) := by
      intro x
      rw [dotF_add_left, signF2_add, signF2_add, signF2_add]
      have hre : ∀ a b c : Int, c * c = 1 → a * b = c * (a * (b * c)) := by
        intro a b c hc
        rw [Int.mul_left_comm c a, Int.mul_left_comm c b, Int.mul_comm c c, ← Int.mul_assoc b c c,
            Int.mul_assoc b c c, hc, Int.mul_one]
      exact hre _ _ _ (signF2_sq (dotF h xi))
    rw [sumVecInt_congr n hre, sumVecInt_mul_left,
        sumVecInt_shift_inv n h (fun y => signF2 (FinField.add (f y) (dotF y xi)))]
  rw [hw, Int.natAbs_mul, signF2_natAbs, Nat.one_mul]

/-- Exact fourth moment of Walsh transform equals `2^n` times sum of squared derivative biases. -/
theorem walshInt_fourth_moment {n : Nat} (f : FVec F2 n → F2) :
    sumVec n (fun xi => (walshInt f xi).natAbs ^ 4) =
    2 ^ n * sumVec n (fun h => (walshInt (deriv1 f h) (vecZero n)).natAbs ^ 2) := by
  apply Int.ofNat.inj
  change ((sumVec n (fun xi => (walshInt f xi).natAbs ^ 4) : Nat) : Int) =
         ((2 ^ n * sumVec n (fun h => (walshInt (deriv1 f h) (vecZero n)).natAbs ^ 2) : Nat) : Int)
  rw [Int.natCast_mul, ← sumVecInt_ofNat, ← sumVecInt_ofNat]
  rw [sumVecInt_congr n (fun xi => int_natAbs_pow4 (walshInt f xi))]
  rw [sumVecInt_congr n (fun h => int_natAbs_sq (walshInt (deriv1 f h) (vecZero n)))]
  -- First compute W_f(xi)^2 = sum_h sign(dotF h xi) * sum_x sign(deriv1 f h x)
  have hsq : ∀ xi : FVec F2 n,
      walshInt f xi * walshInt f xi =
      sumVecInt n (fun h => signF2 (dotF h xi) * walshInt (deriv1 f h) (vecZero n)) := by
    intro xi; dsimp [walshInt]
    rw [← sumVecInt_mul_right]
    have h1 : ∀ x : FVec F2 n,
        signF2 (FinField.add (f x) (dotF x xi)) *
          sumVecInt n (fun y => signF2 (FinField.add (f y) (dotF y xi))) =
        sumVecInt n (fun h =>
          signF2 (dotF h xi) * signF2 (FinField.add (deriv1 f h x) (dotF x (vecZero n)))) := by
      intro x
      rw [← sumVecInt_shift_inv n x (fun y => signF2 (FinField.add (f y) (dotF y xi)))]
      rw [← sumVecInt_mul_left]
      refine sumVecInt_congr n (fun h => ?_)
      have hcomm_vec : vecAdd h x = vecAdd x h := by funext i; exact FinField.add_comm _ _
      rw [hcomm_vec, dotF_zero_right]
      dsimp [deriv1]
      rw [dotF_add_left, signF2_add, signF2_add, signF2_add, signF2_add, signF2_add]
      change signF2 (f x) * signF2 (dotF x xi) *
               (signF2 (f (vecAdd x h)) * (signF2 (dotF x xi) * signF2 (dotF h xi))) =
             signF2 (dotF h xi) * (signF2 (f (vecAdd x h)) * signF2 (f x) * 1)
      rw [Int.mul_one]
      have hl : ∀ a b c d : Int, a * b * (c * (b * d)) = (b * b) * (d * (c * a)) := by
        intro a b c d
        rw [Int.mul_assoc a b, Int.mul_left_comm b c, ← Int.mul_assoc b b,
            Int.mul_left_comm c (b * b), Int.mul_left_comm a (b * b),
            Int.mul_comm a (c * d), Int.mul_assoc c d a, Int.mul_left_comm c d a]
      rw [hl, signF2_sq, Int.one_mul]
    rw [sumVecInt_congr n h1, sumVecInt_swap]
    refine sumVecInt_congr n (fun h => ?_)
    rw [sumVecInt_mul_left]
  -- Now sum_xi (W_f(xi)^2)^2 = sum_{h1, h2} W_{deriv1 f h1}(0) * W_{deriv1 f h2}(0) * sum_xi sign(dotF (h1+h2) xi)
  have h4eq : ∀ xi : FVec F2 n,
      walshInt f xi * walshInt f xi * walshInt f xi * walshInt f xi =
      (walshInt f xi * walshInt f xi) * (walshInt f xi * walshInt f xi) := by
    intro xi; rw [Int.mul_assoc]
  rw [sumVecInt_congr n h4eq]
  have hexp4 : ∀ xi : FVec F2 n,
      (walshInt f xi * walshInt f xi) * (walshInt f xi * walshInt f xi) =
      sumVecInt n (fun h1 => sumVecInt n (fun h2 =>
        (walshInt (deriv1 f h1) (vecZero n) * walshInt (deriv1 f h2) (vecZero n)) *
        signF2 (dotF xi (vecAdd h1 h2)))) := by
    intro xi
    rw [hsq xi, ← sumVecInt_mul_right]
    refine sumVecInt_congr n (fun h1 => ?_)
    rw [← sumVecInt_mul_left]
    refine sumVecInt_congr n (fun h2 => ?_)
    rw [dotF_add_right, signF2_add]
    have hc1 : dotF h1 xi = dotF xi h1 := sumF_congr n (fun i => FinField.mul_comm _ _)
    have hc2 : dotF h2 xi = dotF xi h2 := sumF_congr n (fun i => FinField.mul_comm _ _)
    rw [hc1, hc2]
    have hre4 : ∀ a b c d : Int, a * b * (c * d) = b * d * (a * c) := by
      intro a b c d
      rw [Int.mul_assoc a b, Int.mul_left_comm b c, ← Int.mul_assoc a c,
          Int.mul_comm (a * c) (b * d)]
    exact hre4 _ _ _ _
  rw [sumVecInt_congr n hexp4, sumVecInt_swap]
  have hh1 : ∀ h1 : FVec F2 n,
      sumVecInt n (fun xi => sumVecInt n (fun h2 =>
        (walshInt (deriv1 f h1) (vecZero n) * walshInt (deriv1 f h2) (vecZero n)) *
        signF2 (dotF xi (vecAdd h1 h2)))) =
      ((2 ^ n : Nat) : Int) * (walshInt (deriv1 f h1) (vecZero n) * walshInt (deriv1 f h1) (vecZero n)) := by
    intro h1
    rw [sumVecInt_swap]
    have hh2 : ∀ h2 : FVec F2 n,
        sumVecInt n (fun xi =>
          (walshInt (deriv1 f h1) (vecZero n) * walshInt (deriv1 f h2) (vecZero n)) *
          signF2 (dotF xi (vecAdd h1 h2))) =
        if h2 = h1 then
          ((2 ^ n : Nat) : Int) * (walshInt (deriv1 f h1) (vecZero n) * walshInt (deriv1 f h2) (vecZero n))
        else 0 := by
      intro h2
      rw [sumVecInt_mul_left, sumVecInt_char_orth]
      by_cases heq : h2 = h1
      · subst heq; rw [vecAdd_self_F2]; simp [Int.mul_comm]
      · have hne : vecAdd h1 h2 ≠ vecZero n := by
          intro h0; apply heq; funext i
          have hi := congrFun h0 i
          dsimp [vecAdd, vecZero] at hi
          cases ha : h1 i <;> cases hb : h2 i <;> rw [ha, hb] at hi <;> first | rfl | exact Bool.noConfusion hi
        simp [heq, hne]
    rw [sumVecInt_congr n hh2, sumVecInt_delta n h1]
  rw [sumVecInt_congr n hh1, sumVecInt_mul_left]

/-! ### 4. Quadratic Flat-Spectrum Theorem & Exact Fourier l1 Formula -/

/-- Coordinate-free specification of a Boolean quadratic `q` with bilinear matrix `M`:
    `q(x + h) + q(x) + q(h) = q(0) + <x, M h>`. -/
def IsQuadWithBilinear {n : Nat} (q : FVec F2 n → F2) (M : FMat F2 n n) : Prop :=
  ∀ x h : FVec F2 n,
    FinField.add (FinField.add (q (vecAdd x h)) (q x)) (q h) =
    FinField.add (q (vecZero n)) (dotF x (matVecMul M h))

theorem isQuad_deriv1 {n : Nat} {q : FVec F2 n → F2} {M : FMat F2 n n}
    (hq : IsQuadWithBilinear q M) (x h : FVec F2 n) :
    deriv1 q h x = FinField.add (FinField.add (q h) (q (vecZero n))) (dotF x (matVecMul M h)) := by
  have h1 := hq x h
  dsimp [deriv1]
  -- Over F2, a + b = c <-> a = b + c
  have h2 := congrArg (fun t => FinField.add t (q h)) h1
  rw [FinField.add_assoc, F2_add_self, FinField.add_zero] at h2
  rw [h2, FinField.add_assoc, FinField.add_comm (dotF x (matVecMul M h)) (q h),
      ← FinField.add_assoc, FinField.add_comm (q (vecZero n)) (q h)]

/-- Exact flat-spectrum dichotomy for every Boolean quadratic `q` with bilinear matrix `M`:
    every `|W_q(xi)|^2` is either `0` or `2^n * 2^(n - matRank M)`. -/
theorem quad_walsh_sq_dichotomy {n : Nat} {q : FVec F2 n → F2} {M : FMat F2 n n}
    (hq : IsQuadWithBilinear q M) (xi : FVec F2 n) :
    (walshInt q xi).natAbs ^ 2 = 0 ∨
    (walshInt q xi).natAbs ^ 2 = 2 ^ n * 2 ^ (n - matRank M) := by
  -- Compute walshInt q xi ^ 2 in Int
  have hsq : walshInt q xi * walshInt q xi =
      Int.ofNat (2 ^ n) *
      sumVecInt n (fun h =>
        if isZeroVec (matVecMul M h) then
          signF2 (FinField.add (FinField.add (q h) (q (vecZero n))) (dotF h xi))
        else 0) := by
    dsimp [walshInt]
    rw [← sumVecInt_mul_right]
    have h1 : ∀ x : FVec F2 n,
        signF2 (FinField.add (q x) (dotF x xi)) *
          sumVecInt n (fun y => signF2 (FinField.add (q y) (dotF y xi))) =
        sumVecInt n (fun h =>
          signF2 (FinField.add (FinField.add (q h) (q (vecZero n))) (dotF h xi)) *
          signF2 (dotF x (matVecMul M h))) := by
      intro x
      rw [← sumVecInt_shift_inv n x (fun y => signF2 (FinField.add (q y) (dotF y xi)))]
      rw [← sumVecInt_mul_left]
      refine sumVecInt_congr n (fun h => ?_)
      have hcomm : vecAdd h x = vecAdd x h := by funext i; exact FinField.add_comm _ _
      rw [hcomm, dotF_add_left]
      have hd := isQuad_deriv1 hq x h
      dsimp [deriv1] at hd
      rw [signF2_add, signF2_add, signF2_add, signF2_add, signF2_add]
      have hsign_d : signF2 (q (vecAdd x h)) * signF2 (q x) =
          signF2 (q h) * signF2 (q (vecZero n)) * signF2 (dotF x (matVecMul M h)) := by
        rw [← signF2_add, hd, signF2_add, signF2_add]
      have hre : ∀ a b c d : Int, b * b = 1 → a * b * (c * (b * d)) = (c * a) * d := by
        intro a b c d hb
        rw [Int.mul_assoc a b, Int.mul_left_comm b c, ← Int.mul_assoc b b, hb, Int.one_mul,
            Int.mul_comm a (c * d), Int.mul_assoc c d a, Int.mul_comm d a, ← Int.mul_assoc c a d]
      rw [hre _ _ _ _ (signF2_sq (dotF x xi)), hsign_d]
      rw [Int.mul_assoc (signF2 (q h) * signF2 (q (vecZero n))),
          Int.mul_comm (signF2 (dotF x (matVecMul M h))), ← Int.mul_assoc]
    rw [sumVecInt_congr n h1, sumVecInt_swap]
    have hh : ∀ h : FVec F2 n,
        sumVecInt n (fun x =>
          signF2 (FinField.add (FinField.add (q h) (q (vecZero n))) (dotF h xi)) *
          signF2 (dotF x (matVecMul M h))) =
        ((2 ^ n : Nat) : Int) *
        (if isZeroVec (matVecMul M h) then
          signF2 (FinField.add (FinField.add (q h) (q (vecZero n))) (dotF h xi))
        else 0) := by
      intro h
      rw [sumVecInt_mul_left, sumVecInt_char_orth]
      by_cases hker : matVecMul M h = vecZero n
      · rw [(isZeroVec_true_iff _).mpr hker]; simp [hker, Int.mul_comm]
      · rw [(isZeroVec_false_iff _).mpr hker]; simp [hker]
    rw [sumVecInt_congr n hh, sumVecInt_mul_left]
    rfl
  -- Transfer kernel sum to F_2^(kc.free) via sumVecInt_kernel_eq
  rw [sumVecInt_kernel_eq M] at hsq
  let kc := rrefKernelCert M
  let g : FVec F2 kc.free → F2 := fun u =>
    FinField.add (FinField.add (q (matVecMul kc.basis u)) (q (vecZero n))) (dotF (matVecMul kc.basis u) xi)
  have hhom : ∀ u v : FVec F2 kc.free, g (vecAdd u v) = FinField.add (g u) (g v) := by
    intro u v
    dsimp [g]
    have hlin : matVecMul kc.basis (vecAdd u v) = vecAdd (matVecMul kc.basis u) (matVecMul kc.basis v) := by
      funext i; dsimp [matVecMul, vecAdd]
      rw [← sumF_add]
      exact sumF_congr kc.free (fun j => FinField.mul_add _ _ _)
    rw [hlin, dotF_add_left]
    have hMker : matVecMul M (matVecMul kc.basis v) = vecZero n := by
      rw [← matMul_vec, kc.kernel_sound, matVecMul_zeroMat]
    have hqadd := hq (matVecMul kc.basis u) (matVecMul kc.basis v)
    rw [hMker, dotF_zero_right, FinField.add_zero] at hqadd
    -- hqadd : (q(Bu + Bv) + q(Bu)) + q(Bv) = q 0, so over F2: q(Bu+Bv) + q 0 = (q(Bu) + q 0) + (q(Bv) + q 0)
    have hq_hom : FinField.add (q (vecAdd (matVecMul kc.basis u) (matVecMul kc.basis v))) (q (vecZero n)) =
        FinField.add (FinField.add (q (matVecMul kc.basis u)) (q (vecZero n)))
                     (FinField.add (q (matVecMul kc.basis v)) (q (vecZero n))) := by
      have hbool : ∀ a b c d : Bool, xor (xor a b) c = d → xor a d = xor (xor b d) (xor c d) := by decide
      exact hbool _ _ _ _ hqadd
    rw [hq_hom]
    have hbool4 : ∀ a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide
    exact hbool4 _ _ _ _
  have hfree : kc.free = n - matRank M := by
    have hsz := kc.size_eq; dsimp [matRank, kc] at hsz ⊢; omega
  rcases sumVecInt_hom_dichotomy kc.free g hhom with hzero | hfull
  · left
    apply Int.ofNat.inj
    change (((walshInt q xi).natAbs ^ 2 : Nat) : Int) = 0
    rw [int_natAbs_sq, hsq]
    change ((2 ^ n : Nat) : Int) * sumVecInt kc.free (fun u => signF2 (g u)) = 0
    rw [hzero, Int.mul_zero]
  · right
    apply Int.ofNat.inj
    change (((walshInt q xi).natAbs ^ 2 : Nat) : Int) = ((2 ^ n * 2 ^ (n - matRank M) : Nat) : Int)
    rw [int_natAbs_sq, hsq]
    change ((2 ^ n : Nat) : Int) * sumVecInt kc.free (fun u => signF2 (g u)) = ((2 ^ n * 2 ^ (n - matRank M) : Nat) : Int)
    rw [hfull, hfree, Int.natCast_mul]

/-- Exact fourth-moment formula for a Boolean quadratic `q` with bilinear matrix `M`:
    `sum_xi |W_q(xi)|^4 = (2^n)^3 * 2^(n - matRank M)`. -/
theorem quad_walsh_fourth_moment {n : Nat} {q : FVec F2 n → F2} {M : FMat F2 n n}
    (hq : IsQuadWithBilinear q M) :
    sumVec n (fun xi => (walshInt q xi).natAbs ^ 4) =
    (2 ^ n) ^ 3 * 2 ^ (n - matRank M) := by
  rw [walshInt_fourth_moment q]
  have hterm : ∀ h : FVec F2 n,
      (walshInt (deriv1 q h) (vecZero n)).natAbs ^ 2 =
      (2 ^ n) ^ 2 * (if isZeroVec (matVecMul M h) then 1 else 0) := by
    intro h
    have hw : walshInt (deriv1 q h) (vecZero n) =
        signF2 (FinField.add (q h) (q (vecZero n))) *
        (if matVecMul M h = vecZero n then ((2 ^ n : Nat) : Int) else 0) := by
      dsimp [walshInt]
      have hx : ∀ x : FVec F2 n,
          signF2 (FinField.add (deriv1 q h x) (dotF x (vecZero n))) =
          signF2 (FinField.add (q h) (q (vecZero n))) * signF2 (dotF x (matVecMul M h)) := by
        intro x; rw [dotF_zero_right, FinField.add_zero, isQuad_deriv1 hq x h, signF2_add]
      rw [sumVecInt_congr n hx, sumVecInt_mul_left, sumVecInt_char_orth]
      rfl
    rw [hw, Int.natAbs_mul, signF2_natAbs, Nat.one_mul]
    by_cases hker : matVecMul M h = vecZero n
    · rw [(isZeroVec_true_iff _).mpr hker]; simp [hker]
    · rw [(isZeroVec_false_iff _).mpr hker]; simp [hker]
  rw [sumVec_congr n hterm, sumVec_mul_left]
  have hcnt := countVec_kernel_eq_pow M
  change 2 ^ n * ((2 ^ n) ^ 2 * countVec n (fun h => isZeroVec (matVecMul M h))) = _
  rw [hcnt]
  change 2 ^ n * ((2 ^ n) ^ 2 * 2 ^ (n - matRank M)) = (2 ^ n) ^ 3 * 2 ^ (n - matRank M)
  rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ n), ← Nat.pow_succ]

/-- Helper: if every `a(v)` satisfies `a(v)^2 = 0 ∨ a(v)^2 = K` (with `K > 0`),
    then `(sum_v a(v))^2 = S * sum_v a(v)^2` where `S = countVec n (fun v => decide (a v ≠ 0))`. -/
theorem flat_spectrum_sum_sq_eq (n K : Nat) (a : FVec F2 n → Nat)
    (hflat : ∀ v, a v ^ 2 = 0 ∨ a v ^ 2 = K) :
    let S := countVec n (fun v => decide (a v ≠ 0))
    (sumVec n a) ^ 2 = S * sumVec n (fun v => a v ^ 2) := by
  intro S
  -- First show any two nonzero values are equal: a v ^ 2 = K = a w ^ 2 => a v = a w!
  have hsq_inj : ∀ x y : Nat, x ^ 2 = y ^ 2 → x = y := by
    intro x y h
    rw [Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_one] at h
    by_cases hlt : x < y
    · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
    · by_cases hgt : y < x
      · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
      · omega
  have hpair : ∀ u v : FVec F2 n, a u ≠ 0 → a v ≠ 0 → a u = a v := by
    intro u v hu hv
    have huK : a u ^ 2 = K := by
      rcases hflat u with h0 | hK
      · rw [Nat.pow_succ, Nat.pow_one] at h0
        rcases Nat.mul_eq_zero.mp h0 with h | h <;> exact False.elim (hu h)
      · exact hK
    have hvK : a v ^ 2 = K := by
      rcases hflat v with h0 | hK
      · rw [Nat.pow_succ, Nat.pow_one] at h0
        rcases Nat.mul_eq_zero.mp h0 with h | h <;> exact False.elim (hv h)
      · exact hK
    exact hsq_inj (a u) (a v) (huK.trans hvK.symm)
  -- Expand both sides as double sums over (u, v) and compare termwise!
  have hsq_exp : ∀ (k : Nat) (g : FVec F2 k → Nat),
      (sumVec k g) ^ 2 = sumVec k (fun u => sumVec k (fun v => g u * g v)) := by
    intro k g
    rw [Nat.pow_succ, Nat.pow_one]
    have hmulr : ∀ (m c : Nat) (h : FVec F2 m → Nat), sumVec m (fun u => h u * c) = sumVec m h * c := by
      intro m c h; rw [sumVec_congr m (fun u => Nat.mul_comm (h u) c), sumVec_mul_left, Nat.mul_comm]
    rw [← hmulr k (sumVec k g) g]
    exact sumVec_congr k (fun u => (sumVec_mul_left k (g u) g).symm)
  rw [hsq_exp n a]
  dsimp [S, countVec]
  have hrhs_exp :
      sumVec n (fun u => if decide (a u ≠ 0) = true then 1 else 0) * sumVec n (fun v => a v ^ 2) =
      sumVec n (fun u => sumVec n (fun v => (if decide (a u ≠ 0) = true then 1 else 0) * a v ^ 2)) := by
    have hmulr : ∀ (m c : Nat) (h : FVec F2 m → Nat), sumVec m (fun u => h u * c) = sumVec m h * c := by
      intro m c h; rw [sumVec_congr m (fun u => Nat.mul_comm (h u) c), sumVec_mul_left, Nat.mul_comm]
    rw [← hmulr n _ _]
    exact sumVec_congr n (fun u => (sumVec_mul_left n _ _).symm)
  rw [hrhs_exp]
  refine sumVec_congr n (fun u => sumVec_congr n (fun v => ?_))
  by_cases hu : a u = 0
  · simp [hu]
  · by_cases hv : a v = 0
    · simp [hv]
    · have huv := hpair u v hu hv
      have hdec : decide (a u ≠ 0) = true := decide_eq_true hu
      rw [hdec]; simp only [ite_true, Nat.one_mul, huv, Nat.pow_two]

/-- Exact cleared-denominator Fourier `l_1` identity for every Boolean quadratic `q`:
    `(fourierL1Num q)^2 = (2^n)^2 * 2^(matRank M)`. -/
theorem quad_fourierL1Num_sq {n : Nat} {q : FVec F2 n → F2} {M : FMat F2 n n}
    (hq : IsQuadWithBilinear q M) :
    (fourierL1Num q) ^ 2 = (2 ^ n) ^ 2 * 2 ^ (matRank M) := by
  let a : FVec F2 n → Nat := fun xi => (walshInt q xi).natAbs
  let K : Nat := 2 ^ n * 2 ^ (n - matRank M)
  let S : Nat := countVec n (fun xi => decide (a xi ≠ 0))
  have hflat : ∀ xi, a xi ^ 2 = 0 ∨ a xi ^ 2 = K := fun xi => quad_walsh_sq_dichotomy hq xi
  have hparseval : sumVec n (fun xi => a xi ^ 2) = (2 ^ n) ^ 2 := parseval_walshInt q
  have hsumK : sumVec n (fun xi => a xi ^ 2) = S * K := by
    dsimp [S, countVec]
    have hmulr : ∀ (m c : Nat) (h : FVec F2 m → Nat), sumVec m (fun u => h u * c) = sumVec m h * c := by
      intro m c h; rw [sumVec_congr m (fun u => Nat.mul_comm (h u) c), sumVec_mul_left, Nat.mul_comm]
    rw [← hmulr n K _]
    refine sumVec_congr n (fun xi => ?_)
    by_cases h0 : a xi = 0
    · simp [h0]
    · have hK : a xi ^ 2 = K := by
        rcases hflat xi with hz | hK
        · rw [Nat.pow_succ, Nat.pow_one] at hz
          rcases Nat.mul_eq_zero.mp hz with h | h <;> exact False.elim (h0 h)
        · exact hK
      have hdec : decide (a xi ≠ 0) = true := decide_eq_true h0
      simp [hdec, hK]
  have hKpos : 0 < K := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hrle : matRank M ≤ n := matRank_le_rows M
  have hpow_split : 2 ^ matRank M * K = (2 ^ n) ^ 2 := by
    dsimp [K]
    rw [Nat.mul_left_comm, ← Nat.pow_add, Nat.add_sub_cancel' hrle, Nat.pow_succ, Nat.pow_one]
  have hS : S = 2 ^ matRank M := by
    have heq : S * K = 2 ^ matRank M * K := by rw [← hsumK, hparseval, ← hpow_split]
    exact Nat.eq_of_mul_eq_mul_right hKpos heq
  have hsq := flat_spectrum_sum_sq_eq n K a hflat
  change (fourierL1Num q) ^ 2 = S * sumVec n (fun xi => a xi ^ 2) at hsq
  rw [hsq, hS, hparseval, Nat.mul_comm]

/-! ### 5. Grand Theorem B4a: Derivative Spectral & Weyl Collision-Defect Bridge -/

/-- A binary cubic `C : F_2^n -> F_2` with alternating third-derivative tensor `T`:
    for every direction `h`, the first derivative `deriv1 C h` is quadratic with
    associated bilinear matrix `slice1 T h`. -/
def IsCubicWithTensor {n : Nat} (C : FVec F2 n → F2) (T : Tensor3 F2 n n n) : Prop :=
  ∀ h : FVec F2 n, IsQuadWithBilinear (deriv1 C h) (slice1 T h)

/-- **Grand Theorem B4a (Exact Derivative Fourth-Moment Spectral Identity):**
    For any binary cubic `C` with third-derivative tensor `T`:
      `(2^n)^3 * |Z(T)| = sum_{h in F_2^n} sum_{xi in F_2^n} |W_{deriv1 C h}(xi)|^4`,
    i.e., `2^{-AR(T_C)} = E_h [2^{-rk(T_C(h))}] = E_h [A(f_h)^{-2}]`. -/
theorem grand_theorem_b4_deriv_spectral_id {n : Nat}
    {C : FVec F2 n → F2} {T : Tensor3 F2 n n n} (hC : IsCubicWithTensor C T) :
    (2 ^ n) ^ 3 * zeroCount T =
    sumVec n (fun h => sumVec n (fun xi => (walshInt (deriv1 C h) xi).natAbs ^ 4)) := by
  rw [zeroCount_eq_sum_a, ← sumVec_mul_left]
  refine sumVec_congr n (fun h => ?_)
  exact (quad_walsh_fourth_moment (hC h)).symm

/-- **Grand Theorem B4a (Pointwise Exact Weyl Collision-Defect Bridge):**
    For every direction `h in F_2^n`, the quadratic derivative `f_h = deriv1 C h`
    satisfies the exact cleared-denominator l1-Weyl defect identities:
      `((2^n)^3 + Delta_min(f_h))^2 = (2^n)^6 * 2^{rk(T(h))}`
    and
      `((2^n)^3 + Delta_min(f_h))^2 * 2^{n - rk(T(h))} = (2^n)^7`,
    and `(fourierL1Num f_h)^2 * 2^{n - rk(T(h))} = (2^n)^3`. -/
theorem grand_theorem_b4_weyl_defect_bridge {n : Nat}
    {C : FVec F2 n → F2} {T : Tensor3 F2 n n n} (hC : IsCubicWithTensor C T)
    (h : FVec F2 n) :
    let N := 2 ^ n
    let r := matRank (slice1 T h)
    (N ^ 3 + collisionDefectNum (deriv1 C h)) ^ 2 = N ^ 6 * 2 ^ r ∧
    (N ^ 3 + collisionDefectNum (deriv1 C h)) ^ 2 * 2 ^ (n - r) = N ^ 7 ∧
    (fourierL1Num (deriv1 C h)) ^ 2 * 2 ^ (n - r) = N ^ 3 := by
  intro N r
  have hfq := quad_fourierL1Num_sq (hC h)
  have hdef := collisionDefectNum_add (deriv1 C h)
  have hrle : r ≤ n := matRank_le_rows (slice1 T h)
  have h2n : 2 ^ r * 2 ^ (n - r) = N := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hrle]
  have hpart3 : (fourierL1Num (deriv1 C h)) ^ 2 * 2 ^ (n - r) = N ^ 3 := by
    rw [hfq, Nat.mul_assoc, h2n, ← Nat.pow_succ]
  have hpart1 : (N ^ 3 + collisionDefectNum (deriv1 C h)) ^ 2 = N ^ 6 * 2 ^ r := by
    rw [hdef, Nat.mul_pow, hfq]
    have hpow4 : (N ^ 2) ^ 2 = N ^ 4 := by rw [← Nat.pow_mul]
    rw [hpow4, ← Nat.mul_assoc, ← Nat.pow_add]
  have hpart2 : (N ^ 3 + collisionDefectNum (deriv1 C h)) ^ 2 * 2 ^ (n - r) = N ^ 7 := by
    rw [hpart1, Nat.mul_assoc, h2n, ← Nat.pow_succ]
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### 6. Grand Theorem B4b: Combined Sharp Original-Phase Lower Bound -/

/-- Pure-Nat Cauchy-Schwarz helper: `(sum_i a_i * b_i)^2 ≤ (sum_i a_i^2) * (sum_i b_i^2)`. -/
theorem cauchy_schwarz_vec (n : Nat) (a b : FVec F2 n → Nat) :
    (sumVec n (fun v => a v * b v)) ^ 2 ≤
    sumVec n (fun v => a v ^ 2) * sumVec n (fun v => b v ^ 2) := by
  -- Prove 2 * x * y ≤ x^2 + y^2 for all Nat
  have ham : ∀ x y : Nat, 2 * (x * y) ≤ x * x + y * y := by
    intro x y
    by_cases h : x ≤ y
    · let d := y - x
      have hy : y = x + d := by omega
      rw [hy]
      have h1 : (x + d) * (x + d) = x * x + 2 * (x * d) + d * d := by
        simp only [Nat.mul_add, Nat.add_mul]
        have : d * x = x * d := Nat.mul_comm d x
        omega
      have h2 : x * (x + d) = x * x + x * d := Nat.mul_add x x d
      rw [h1, h2]; omega
    · let d := x - y
      have hx : x = y + d := by omega
      rw [hx]
      have h1 : (y + d) * (y + d) = y * y + 2 * (y * d) + d * d := by
        simp only [Nat.mul_add, Nat.add_mul]
        have : d * y = y * d := Nat.mul_comm d y
        omega
      have h2 : (y + d) * y = y * y + y * d := by rw [Nat.add_mul, Nat.mul_comm d y]
      rw [h1, h2]; omega
  -- Prove 2 * (sum a_u b_u)^2 ≤ 2 * (sum a_u^2) * (sum b_v^2) termwise via (a_u b_v, a_v b_u)
  have h2 : 2 * (sumVec n (fun v => a v * b v)) ^ 2 ≤
      2 * (sumVec n (fun v => a v ^ 2) * sumVec n (fun v => b v ^ 2)) := by
    have hmulr : ∀ (m c : Nat) (h : FVec F2 m → Nat), sumVec m (fun u => h u * c) = sumVec m h * c := by
      intro m c h; rw [sumVec_congr m (fun u => Nat.mul_comm (h u) c), sumVec_mul_left, Nat.mul_comm]
    have hlhs : 2 * (sumVec n (fun v => a v * b v)) ^ 2 =
        sumVec n (fun u => sumVec n (fun v => 2 * ((a u * b v) * (a v * b u)))) := by
      rw [Nat.pow_succ, Nat.pow_one, ← hmulr n _ _, ← sumVec_mul_left]
      refine sumVec_congr n (fun u => ?_)
      rw [← sumVec_mul_left, ← sumVec_mul_left]
      refine sumVec_congr n (fun v => ?_)
      congr 1
      rw [Nat.mul_assoc (a u), Nat.mul_left_comm (b u) (a v), ← Nat.mul_assoc (a u),
          Nat.mul_assoc (a u) (b v), Nat.mul_left_comm (b v) (a v), ← Nat.mul_assoc (a u)]
      rw [Nat.mul_comm (b u) (b v)]
    have hrhs : 2 * (sumVec n (fun v => a v ^ 2) * sumVec n (fun v => b v ^ 2)) =
        sumVec n (fun u => sumVec n (fun v => (a u * b v) * (a u * b v) + (a v * b u) * (a v * b u))) := by
      have h1 : sumVec n (fun v => a v ^ 2) * sumVec n (fun v => b v ^ 2) =
          sumVec n (fun u => sumVec n (fun v => (a u * b v) * (a u * b v))) := by
        rw [← hmulr n _ _]
        refine sumVec_congr n (fun u => ?_)
        rw [← sumVec_mul_left]
        refine sumVec_congr n (fun v => ?_)
        rw [Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_one]
        rw [Nat.mul_assoc (a u), Nat.mul_left_comm (a u) (b v), ← Nat.mul_assoc (a u), Nat.mul_assoc]
      have h2' : sumVec n (fun v => a v ^ 2) * sumVec n (fun v => b v ^ 2) =
          sumVec n (fun u => sumVec n (fun v => (a v * b u) * (a v * b u))) := by
        rw [h1, sumVec_swap]
      rw [Nat.two_mul]
      conv => lhs; arg 1; rw [h1]
      conv => lhs; arg 2; rw [h2']
      rw [← sumVec_add]
      exact sumVec_congr n (fun u => (sumVec_add n _ _).symm)
    rw [hlhs, hrhs]
    have hmono : ∀ (k : Nat) (f g : FVec F2 k → Nat), (∀ v, f v ≤ g v) → sumVec k f ≤ sumVec k g := by
      intro k
      induction k with
      | zero => intro f g h; exact h _
      | succ k ih =>
          intro f g h
          rw [sumVec_F2_succ, sumVec_F2_succ]
          exact Nat.add_le_add (ih _ _ (fun v => h _)) (ih _ _ (fun v => h _))
    exact hmono n _ _ (fun u => hmono n _ _ (fun v => ham (a u * b v) (a v * b u)))
  omega

/-- Pure-Nat moment inequality `(sum a^2)^2 ≤ (sum a) * (sum a^3)` without square roots! -/
theorem moment_sq_le_one_three (n : Nat) (a : FVec F2 n → Nat) :
    (sumVec n (fun v => a v ^ 2)) ^ 2 ≤
    sumVec n a * sumVec n (fun v => a v ^ 3) := by
  have ham : ∀ x y : Nat, 2 * (x * y) ≤ x * x + y * y := by
    intro x y
    by_cases h : x ≤ y
    · let d := y - x
      have hy : y = x + d := by omega
      have h1 : (x + d) * (x + d) = x * x + 2 * (x * d) + d * d := by
        simp only [Nat.mul_add, Nat.add_mul]
        have : d * x = x * d := Nat.mul_comm d x
        omega
      have h2 : x * (x + d) = x * x + x * d := Nat.mul_add x x d
      rw [hy, h1, h2]; omega
    · let d := x - y
      have hx : x = y + d := by omega
      have h1 : (y + d) * (y + d) = y * y + 2 * (y * d) + d * d := by
        simp only [Nat.mul_add, Nat.add_mul]
        have : d * y = y * d := Nat.mul_comm d y
        omega
      have h2 : (y + d) * y = y * y + y * d := by rw [Nat.add_mul, Nat.mul_comm d y]
      rw [hx, h1, h2]; omega
  have h2 : 2 * (sumVec n (fun v => a v ^ 2)) ^ 2 ≤
      2 * (sumVec n a * sumVec n (fun v => a v ^ 3)) := by
    have hmulr : ∀ (m c : Nat) (h : FVec F2 m → Nat), sumVec m (fun u => h u * c) = sumVec m h * c := by
      intro m c h; rw [sumVec_congr m (fun u => Nat.mul_comm (h u) c), sumVec_mul_left, Nat.mul_comm]
    have hlhs : 2 * (sumVec n (fun v => a v ^ 2)) ^ 2 =
        sumVec n (fun u => sumVec n (fun v => (a u * a v) * (2 * (a u * a v)))) := by
      rw [Nat.pow_succ, Nat.pow_one, ← hmulr n _ _, ← sumVec_mul_left]
      refine sumVec_congr n (fun u => ?_)
      rw [← sumVec_mul_left, ← sumVec_mul_left]
      refine sumVec_congr n (fun v => ?_)
      rw [Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_one]
      have hre : ∀ x y : Nat, 2 * (x * x * (y * y)) = x * y * (2 * (x * y)) := by
        intro x y
        rw [Nat.mul_assoc x x (y * y), Nat.mul_left_comm x y y, ← Nat.mul_assoc x y (x * y),
            Nat.mul_left_comm 2 (x * y) (x * y)]
      exact hre (a u) (a v)
    have hrhs : 2 * (sumVec n a * sumVec n (fun v => a v ^ 3)) =
        sumVec n (fun u => sumVec n (fun v => (a u * a v) * (a u * a u + a v * a v))) := by
      have h1 : sumVec n a * sumVec n (fun v => a v ^ 3) =
          sumVec n (fun u => sumVec n (fun v => (a u * a v) * (a v * a v))) := by
        rw [← hmulr n _ _]
        refine sumVec_congr n (fun u => ?_)
        rw [← sumVec_mul_left]
        refine sumVec_congr n (fun v => ?_)
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        rw [Nat.mul_assoc (a u) (a v) (a v * a v), Nat.mul_comm (a v) (a v * a v)]
      have h2' : sumVec n a * sumVec n (fun v => a v ^ 3) =
          sumVec n (fun u => sumVec n (fun v => (a u * a v) * (a u * a u))) := by
        rw [h1, sumVec_swap]
        refine sumVec_congr n (fun u => sumVec_congr n (fun v => ?_))
        rw [Nat.mul_comm (a v) (a u)]
      rw [Nat.two_mul]
      conv => lhs; arg 1; rw [h2']
      conv => lhs; arg 2; rw [h1]
      rw [← sumVec_add]
      refine sumVec_congr n (fun u => ?_)
      rw [← sumVec_add]
      exact sumVec_congr n (fun v => (Nat.mul_add _ _ _).symm)
    rw [hlhs, hrhs]
    have hmono : ∀ (k : Nat) (f g : FVec F2 k → Nat), (∀ v, f v ≤ g v) → sumVec k f ≤ sumVec k g := by
      intro k
      induction k with
      | zero => intro f g h; exact h _
      | succ k ih =>
          intro f g h
          rw [sumVec_F2_succ, sumVec_F2_succ]
          exact Nat.add_le_add (ih _ _ (fun v => h _)) (ih _ _ (fun v => h _))
    exact hmono n _ _ (fun u => hmono n _ _ (fun v => Nat.mul_le_mul_left (a u * a v) (ham (a u) (a v))))
  omega

/-- Pure-Nat Hölder / interpolation inequality:
    `(sum a^2)^3 ≤ (sum a)^2 * (sum a^4)` (whenever `sum a^2 > 0`). -/
theorem holder_l2_l1_l4 (n : Nat) (a : FVec F2 n → Nat)
    (hpos : 0 < sumVec n (fun v => a v ^ 2)) :
    (sumVec n (fun v => a v ^ 2)) ^ 3 ≤
    (sumVec n a) ^ 2 * sumVec n (fun v => a v ^ 4) := by
  let S1 := sumVec n a
  let S2 := sumVec n (fun v => a v ^ 2)
  let S3 := sumVec n (fun v => a v ^ 3)
  let S4 := sumVec n (fun v => a v ^ 4)
  have h1 : S2 ^ 2 ≤ S1 * S3 := moment_sq_le_one_three n a
  have h2 : S3 ^ 2 ≤ S2 * S4 := by
    have hcs := cauchy_schwarz_vec n a (fun v => a v ^ 2)
    have h3 : sumVec n (fun v => a v * a v ^ 2) = S3 := by
      refine sumVec_congr n (fun v => ?_)
      rw [Nat.mul_comm, ← Nat.pow_succ]
    have h4 : sumVec n (fun v => (a v ^ 2) ^ 2) = S4 := by
      refine sumVec_congr n (fun v => ?_)
      rw [← Nat.pow_mul]
    rw [h3, h4] at hcs
    exact hcs
  -- Square h1: S2^4 ≤ S1^2 * S3^2 ≤ S1^2 * S2 * S4
  have hsq1 : (S2 ^ 2) ^ 2 ≤ (S1 * S3) ^ 2 := by
    rw [Nat.pow_two (S2 ^ 2), Nat.pow_two (S1 * S3)]
    exact Nat.mul_le_mul h1 h1
  rw [← Nat.pow_mul, Nat.mul_pow] at hsq1
  have hchain : S2 ^ 4 ≤ S1 ^ 2 * (S2 * S4) := Nat.le_trans hsq1 (Nat.mul_le_mul_left (S1 ^ 2) h2)
  have hl : S2 ^ 4 = S2 * S2 ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]
  have hr : S1 ^ 2 * (S2 * S4) = S2 * (S1 ^ 2 * S4) := Nat.mul_left_comm (S1 ^ 2) S2 S4
  rw [hl, hr] at hchain
  exact Nat.le_of_mul_le_mul_left hchain hpos

/-- **Grand Theorem B4b (Part 1 — Sharp `(1/2) AR(T_C)` Original-Phase Lower Bound):**
    For any binary cubic `C` with third-derivative tensor `T`:
      `(2^n)^4 ≤ (fourierL1Num C)^2 * |Z(T)|`,
    i.e., `A(C)^2 ≥ 2^{AR(T_C)}` (`log_2 A(C) ≥ (1/2) AR(T_C)`). -/
theorem grand_theorem_b4_ar_lower_bound {n : Nat}
    {C : FVec F2 n → F2} {T : Tensor3 F2 n n n} (hC : IsCubicWithTensor C T) :
    (2 ^ n) ^ 4 ≤ (fourierL1Num C) ^ 2 * zeroCount T := by
  let a : FVec F2 n → Nat := fun xi => (walshInt C xi).natAbs
  have hS2 : sumVec n (fun xi => a xi ^ 2) = (2 ^ n) ^ 2 := parseval_walshInt C
  have hS2_pos : 0 < sumVec n (fun xi => a xi ^ 2) := by
    rw [hS2]; exact Nat.pow_pos (Nat.pow_pos (by omega))
  have hholder := holder_l2_l1_l4 n a hS2_pos
  -- Upper bound sum a^4 via walshInt_fourth_moment + quad_walsh_sq_dichotomy on deriv1 C h at xi = 0!
  have hS4_le : sumVec n (fun xi => a xi ^ 4) ≤ (2 ^ n) ^ 2 * zeroCount T := by
    dsimp [a]
    rw [walshInt_fourth_moment C, zeroCount_eq_sum_a]
    have hpt : ∀ h : FVec F2 n,
        (walshInt (deriv1 C h) (vecZero n)).natAbs ^ 2 ≤
        2 ^ n * 2 ^ (n - matRank (slice1 T h)) := by
      intro h
      rcases quad_walsh_sq_dichotomy (hC h) (vecZero n) with h0 | hK
      · rw [h0]; exact Nat.zero_le _
      · rw [hK]; exact Nat.le_refl _
    have hmono : ∀ (k : Nat) (f g : FVec F2 k → Nat), (∀ v, f v ≤ g v) → sumVec k f ≤ sumVec k g := by
      intro k
      induction k with
      | zero => intro f g h; exact h _
      | succ k ih =>
          intro f g h
          rw [sumVec_F2_succ, sumVec_F2_succ]
          exact Nat.add_le_add (ih _ _ (fun v => h _)) (ih _ _ (fun v => h _))
    have hsum := hmono n _ _ hpt
    rw [sumVec_mul_left] at hsum
    have hmul := Nat.mul_le_mul_left (2 ^ n) hsum
    rw [← Nat.mul_assoc, ← Nat.pow_two] at hmul
    exact hmul
  -- Combine: ((2^n)^2)^3 ≤ L1^2 * ((2^n)^2 * |Z|) -> cancel (2^n)^2!
  have hcomb : ((2 ^ n) ^ 2) ^ 3 ≤ (fourierL1Num C) ^ 2 * ((2 ^ n) ^ 2 * zeroCount T) := by
    have h1 := Nat.le_trans hholder (Nat.mul_le_mul_left _ hS4_le)
    rw [hS2] at h1
    exact h1
  have hl : ((2 ^ n) ^ 2) ^ 3 = (2 ^ n) ^ 2 * (2 ^ n) ^ 4 := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
  have hr : (fourierL1Num C) ^ 2 * ((2 ^ n) ^ 2 * zeroCount T) =
      (2 ^ n) ^ 2 * ((fourierL1Num C) ^ 2 * zeroCount T) :=
    Nat.mul_left_comm _ _ _
  rw [hl, hr] at hcomb
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (Nat.pow_pos (by omega)))

/-- **Grand Theorem B4b (Part 2 — Sharp `(1/4) max_h rk(T_C(h))` Original-Phase Lower Bound):**
    For any binary cubic `C` with third-derivative tensor `T` and EVERY direction `h`:
      `(2^n)^4 * 2^{rk(T(h))} ≤ (fourierL1Num C)^4`,
    i.e., `log_2 A(C) ≥ (1/4) max_h rk(T_C(h))`. -/
theorem grand_theorem_b4_max_rk_lower_bound {n : Nat}
    {C : FVec F2 n → F2} {T : Tensor3 F2 n n n} (hC : IsCubicWithTensor C T)
    (h : FVec F2 n) :
    (2 ^ n) ^ 4 * 2 ^ (matRank (slice1 T h)) ≤ (fourierL1Num C) ^ 4 := by
  have hsub := fourierL1Num_add_le (fun x => C (vecAdd x h)) C
  rw [fourierL1Num_shift C h] at hsub
  -- hsub : 2^n * fourierL1Num (deriv1 C h) ≤ fourierL1Num C * fourierL1Num C
  have hsq : (2 ^ n * fourierL1Num (deriv1 C h)) ^ 2 ≤ (fourierL1Num C * fourierL1Num C) ^ 2 := by
    rw [Nat.pow_succ, Nat.pow_one, Nat.pow_succ, Nat.pow_one]
    exact Nat.mul_le_mul hsub hsub
  rw [Nat.mul_pow] at hsq
  have hfq := quad_fourierL1Num_sq (hC h)
  change (2 ^ n) ^ 2 * (fourierL1Num (deriv1 C h)) ^ 2 ≤ _ at hsq
  rw [hfq, ← Nat.mul_assoc, ← Nat.pow_add] at hsq
  have hr4 : (fourierL1Num C * fourierL1Num C) ^ 2 = (fourierL1Num C) ^ 4 := by
    rw [← Nat.pow_two, ← Nat.pow_mul]
  rw [hr4] at hsq
  exact hsq

/-- **Grand Theorem B4b (Combined Sharp Original-Phase Lower Bound):**
    Packages both `log_2 A(C) ≥ (1/2) AR(T_C)` and `log_2 A(C) ≥ (1/4) max_h rk(T_C(h))`
    in exact cleared-denominator integer form. -/
theorem grand_theorem_b4_combined_lower_bound {n : Nat}
    {C : FVec F2 n → F2} {T : Tensor3 F2 n n n} (hC : IsCubicWithTensor C T) :
    (2 ^ n) ^ 4 ≤ (fourierL1Num C) ^ 2 * zeroCount T ∧
    ∀ h : FVec F2 n, (2 ^ n) ^ 4 * 2 ^ (matRank (slice1 T h)) ≤ (fourierL1Num C) ^ 4 :=
  ⟨grand_theorem_b4_ar_lower_bound hC, grand_theorem_b4_max_rk_lower_bound hC⟩

/-! ### 7. Infinite-Family Separation Witnesses -/

/-- Witness 1 (`x·y ⊕ C(x)` on `F_2^{2m}`): for EVERY `m : Nat` and EVERY Boolean
    function `C : F_2^m -> F_2` (including arbitrary high-SR, high-AR cubics!),
    `f(x, y) = <x, y> + C(x)` is flat-spectrum with exact `fourierL1Num f = 2^m * 2^(2m)`
    (`A(f) = 2^m`), completely blind to `C`! -/
def sepMaskCubic {m : Nat} (C : FVec F2 m → F2) (w : FVec F2 (m + m)) : F2 :=
  FinField.add (dotF (fstVec w) (sndVec w)) (C (fstVec w))

theorem sepMaskCubic_walsh_abs {m : Nat} (C : FVec F2 m → F2) (xi : FVec F2 (m + m)) :
    (walshInt (sepMaskCubic C) xi).natAbs = 2 ^ m := by
  dsimp [walshInt]
  rw [sumVecInt_append m m]
  have hinner : ∀ x : FVec F2 m,
      sumVecInt m (fun y => signF2 (FinField.add (sepMaskCubic C (concatVec x y)) (dotF (concatVec x y) xi))) =
      if x = sndVec xi then Int.ofNat (2 ^ m) * signF2 (FinField.add (C x) (dotF x (fstVec xi))) else 0 := by
    intro x
    have hy : ∀ y : FVec F2 m,
        signF2 (FinField.add (sepMaskCubic C (concatVec x y)) (dotF (concatVec x y) xi)) =
        signF2 (FinField.add (C x) (dotF x (fstVec xi))) * signF2 (dotF y (vecAdd x (sndVec xi))) := by
      intro y
      dsimp [sepMaskCubic]
      rw [fstVec_appendVec, sndVec_appendVec]
      conv => lhs; arg 1; arg 2; rw [← appendVec_fst_snd xi]
      rw [dotF_append, dotF_add_right]
      have hcomm : dotF x y = dotF y x := sumF_congr m (fun i => FinField.mul_comm _ _)
      rw [hcomm, signF2_add, signF2_add, signF2_add, signF2_add, signF2_add]
      have hre : ∀ a b c d : Int, a * b * (c * d) = b * c * (a * d) := by
        intro a b c d
        rw [Int.mul_comm a b, Int.mul_assoc b a (c * d), Int.mul_left_comm a c d, ← Int.mul_assoc b c]
      exact hre _ _ _ _
    rw [sumVecInt_congr m hy, sumVecInt_mul_left, sumVecInt_char_orth]
    by_cases hxs : x = sndVec xi
    · subst hxs; rw [vecAdd_self_F2]; simp [Int.mul_comm]
    · have hne : vecAdd x (sndVec xi) ≠ vecZero m := by
        intro h0; apply hxs; funext i
        have hi := congrFun h0 i
        dsimp [vecAdd, vecZero] at hi
        cases hx' : x i <;> cases hs' : sndVec xi i <;> rw [hx', hs'] at hi <;> first | rfl | exact Bool.noConfusion hi
      simp [hxs, hne]
  rw [sumVecInt_congr m hinner, sumVecInt_delta m (sndVec xi)]
  rw [Int.natAbs_mul, signF2_natAbs, Nat.mul_one]
  rfl

/-- Exact original-phase blindness theorem for `sepMaskCubic`:
    `fourierL1Num (x·y ⊕ C(x)) = 2^m * 2^(2m)` (`A = 2^m`), independent of `C`! -/
theorem sepMaskCubic_fourierL1Num {m : Nat} (C : FVec F2 m → F2) :
    fourierL1Num (sepMaskCubic C) = 2 ^ m * 2 ^ (m + m) := by
  dsimp [fourierL1Num]
  rw [sumVec_congr (m + m) (sepMaskCubic_walsh_abs C), sumVec_const]
  change 2 ^ (m + m) * 2 ^ m = 2 ^ m * 2 ^ (m + m)
  exact Nat.mul_comm _ _

/-- Witness 2 (`t * (y + <x^(1), x^(2)>)` on `F_2^{2m + 2}`, exact Proposition 8.2 witness):
    For EVERY `m : Nat`, `sepBentCubic m (x, y, t) = t * (y + <x^(1), x^(2)>)` has
    `qw_lin(T) ≤ 1` and `SR(T) ≤ 3` (codimension-1 zero box `t = 0`; for `m ≥ 1`, `SR(T) = 3`),
    exact maximum Walsh coefficient `2^(2m + 1)` (`M = 1/2`), AND exact exponential Fourier `l_1` mass
    `fourierL1Num (sepBentCubic m) = (1 + 2^m) * 2^(2m + 2)` (`A = 1 + 2^m`)! -/
def sepBentCubic (m : Nat) (w : FVec F2 (((m + m) + 1) + 1)) : F2 :=
  FinField.mul (w ⟨(m + m) + 1, Nat.lt_succ_self ((m + m) + 1)⟩)
    (FinField.add (w ⟨m + m, by omega⟩)
      (dotF (fstVec (initVec (initVec w))) (sndVec (initVec (initVec w)))))

def sepBentTensor (m : Nat) :
    Tensor3 F2 (((m + m) + 1) + 1) (((m + m) + 1) + 1) (((m + m) + 1) + 1) :=
  fun i j k =>
    let last : Fin (((m + m) + 1) + 1) := ⟨(m + m) + 1, Nat.lt_succ_self ((m + m) + 1)⟩
    let isPair (a b : Fin (((m + m) + 1) + 1)) : Bool :=
      (a.1 < m && b.1 == m + a.1) || (b.1 < m && a.1 == m + b.1)
    (beqFin i last && isPair j k) || (beqFin j last && isPair i k) || (beqFin k last && isPair i j)

/-- `sepBentTensor m` has exact linear quadratic-width `qw_lin ≤ 1` (hence `SR ≤ 3`)
    for EVERY `m : Nat` via the codimension-1 zero box `t = 0`. -/
theorem sepBentTensor_qw_lin_le_1 (m : Nat) : HasQwLinLe (sepBentTensor m) 1 := by
  let n := ((m + m) + 1) + 1
  let last : Fin n := ⟨(m + m) + 1, Nat.lt_succ_self ((m + m) + 1)⟩
  let U : FMat F2 1 n := fun _ i => deltaF i last
  refine ⟨U, ?_⟩
  have hzero_last : ∀ v : FVec F2 n, matVecMul U v = vecZero 1 → v last = false := by
    intro v hv
    have h0 := congrFun hv 0
    dsimp [matVecMul, U, vecZero] at h0
    have hsum : sumF n (fun i => FinField.mul (deltaF i last) (v i)) = v last := by
      have hterm : ∀ i : Fin n, FinField.mul (deltaF i last) (v i) = if beqFin i last then v i else FinField.zero := by
        intro i; dsimp [deltaF]
        cases beqFin i last
        · exact FinField.zero_mul (v i)
        · exact FinField.one_mul (v i)
      rw [sumF_congr n hterm]
      have hgo : ∀ (k : Nat) (f : Fin k → F2) (j0 : Fin k),
          sumF k (fun i => if beqFin i j0 then f i else FinField.zero) = f j0 := by
        intro k
        induction k with
        | zero => intro _ j0; exact Fin.elim0 j0
        | succ k ih =>
            intro f j0; dsimp [sumF]
            by_cases hl : j0.1 = k
            · have hj0 : j0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hl; subst hj0
              have hz : sumF k (fun i => if beqFin (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (k + 1)) ⟨k, Nat.lt_succ_self k⟩
                  then f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else FinField.zero) = FinField.zero := by
                have hc : sumF k (fun i => if beqFin (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (k + 1)) ⟨k, Nat.lt_succ_self k⟩
                    then f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else FinField.zero) = sumF k (fun _ => FinField.zero) :=
                  sumF_congr k (fun i => by
                    have hne : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
                      intro h; have := congrArg Fin.val h; dsimp at this; omega
                    simp [(beqFin_false_iff _ _).mpr hne])
                rw [hc, sumF_zero]
              rw [hz, beqFin_self]; simp [FinField.zero_add]
            · have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ j0 := by
                intro h; exact hl (congrArg Fin.val h).symm
              rw [(beqFin_false_iff _ _).mpr hne]; simp [FinField.add_zero]
              have hsub : ∀ i : Fin k,
                  beqFin (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (k + 1)) j0 = beqFin i ⟨j0.1, by omega⟩ := by
                intro i; dsimp [beqFin]
              rw [sumF_congr k (fun i => by rw [hsub i])]
              exact ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ⟨j0.1, by omega⟩
      exact hgo n v last
    rw [hsum] at h0; exact h0
  intro x y z hx hy hz
  have hxl := hzero_last x hx
  have hyl := hzero_last y hy
  have hzl := hzero_last z hz
  dsimp [evalT]
  have hzero_all : ∀ i j k : Fin n,
      FinField.mul (sepBentTensor m i j k) (FinField.mul (x i) (FinField.mul (y j) (z k))) = FinField.zero := by
    intro i j k
    by_cases hi : i = last
    · subst hi; rw [hxl]; exact Bool.and_false _
    · by_cases hj : j = last
      · subst hj; rw [hyl]; change (sepBentTensor m i last k && (x i && (false && z k))) = false; simp
      · by_cases hk : k = last
        · subst hk; rw [hzl]; change (sepBentTensor m i j last && (x i && (y j && false))) = false; simp
        · have ht : sepBentTensor m i j k = false := by
            dsimp [sepBentTensor]
            have hbi : beqFin i last = false := (beqFin_false_iff i last).mpr hi
            have hbj : beqFin j last = false := (beqFin_false_iff j last).mpr hj
            have hbk : beqFin k last = false := (beqFin_false_iff k last).mpr hk
            dsimp [last] at hbi hbj hbk
            rw [hbi, hbj, hbk]; rfl
          rw [ht]; exact Bool.false_and _
  have hinner : ∀ i j : Fin n,
      sumF n (fun k => FinField.mul (sepBentTensor m i j k) (FinField.mul (x i) (FinField.mul (y j) (z k)))) = FinField.zero := by
    intro i j
    rw [sumF_congr n (fun k => hzero_all i j k), sumF_zero]
  have hmid : ∀ i : Fin n,
      sumF n (fun j => sumF n (fun k => FinField.mul (sepBentTensor m i j k) (FinField.mul (x i) (FinField.mul (y j) (z k))))) = FinField.zero := by
    intro i
    rw [sumF_congr n (fun j => hinner i j), sumF_zero]
  rw [sumF_congr n hmid, sumF_zero]

theorem sepBentTensor_sr_le_3 (m : Nat) : HasSliceRankLe (sepBentTensor m) 3 :=
  sr_le_three_qw_lin (sepBentTensor m) (sepBentTensor_qw_lin_le_1 m)

/-- Exact third-derivative identification for Proposition 8.2:
    `sepBentTensor m` is identically the alternating third-derivative tensor of `sepBentCubic m`
    for every `m : Nat`. -/
theorem sepBentCubic_isCubicWithTensor (m : Nat) :
    IsCubicWithTensor (sepBentCubic m) (sepBentTensor m) := by
  let n := ((m + m) + 1) + 1
  let last : Fin n := ⟨(m + m) + 1, Nat.lt_succ_self ((m + m) + 1)⟩
  let penult : Fin n := ⟨m + m, by omega⟩
  let qForm (w : FVec F2 n) : F2 := dotF (fstVec (initVec (initVec w))) (sndVec (initVec (initVec w)))
  let bForm (u v : FVec F2 n) : F2 :=
    FinField.add (dotF (fstVec (initVec (initVec u))) (sndVec (initVec (initVec v))))
                 (dotF (fstVec (initVec (initVec v))) (sndVec (initVec (initVec u))))
  have hfst_add : ∀ u v : FVec F2 n,
      fstVec (initVec (initVec (vecAdd u v))) =
      vecAdd (fstVec (initVec (initVec u))) (fstVec (initVec (initVec v))) := by
    intro u v; funext i; rfl
  have hsnd_add : ∀ u v : FVec F2 n,
      sndVec (initVec (initVec (vecAdd u v))) =
      vecAdd (sndVec (initVec (initVec u))) (sndVec (initVec (initVec v))) := by
    intro u v; funext i; rfl
  have hq_add : ∀ u v : FVec F2 n,
      qForm (vecAdd u v) = FinField.add (FinField.add (qForm u) (qForm v)) (bForm u v) := by
    intro u v
    dsimp [qForm, bForm]
    rw [hfst_add, hsnd_add, dotF_add_left, dotF_add_right, dotF_add_right]
    -- Reassociate in F2 (Bool xor): ((a + b) + (c + d)) = ((a + d) + (b + c))
    change xor (xor (dotF _ _) (dotF _ _)) (xor (dotF _ _) (dotF _ _)) =
           xor (xor (dotF _ _) (dotF _ _)) (xor (dotF _ _) (dotF _ _))
    cases dotF (fstVec (initVec (initVec u))) (sndVec (initVec (initVec u))) <;>
    cases dotF (fstVec (initVec (initVec u))) (sndVec (initVec (initVec v))) <;>
    cases dotF (fstVec (initVec (initVec v))) (sndVec (initVec (initVec u))) <;>
    cases dotF (fstVec (initVec (initVec v))) (sndVec (initVec (initVec v))) <;> rfl
  have hq_zero : qForm (vecZero n) = false := by
    dsimp [qForm, dotF, fstVec, sndVec, initVec, vecZero]
    rw [sumF_congr m (fun _ => FinField.zero_mul _), sumF_zero]
    rfl
  have hpair_eval : ∀ u v : FVec F2 n,
      sumF n (fun j => sumF n (fun k =>
        FinField.mul (if ((j.1 < m && k.1 == m + j.1) || (k.1 < m && j.1 == m + k.1)) then true else false)
                     (FinField.mul (u j) (v k)))) = bForm u v := by
    intro u v
    have hsplit_inner : ∀ j : Fin n,
        sumF n (fun k =>
          FinField.mul (if ((j.1 < m && k.1 == m + j.1) || (k.1 < m && j.1 == m + k.1)) then true else false)
                       (FinField.mul (u j) (v k))) =
        if h1 : j.1 < m then FinField.mul (u j) (v ⟨m + j.1, by omega⟩)
        else if h2 : j.1 < m + m then FinField.mul (u j) (v ⟨j.1 - m, by omega⟩)
        else FinField.zero := by
      intro j
      split
      · rename_i h1
        let tgt : Fin n := ⟨m + j.1, by omega⟩
        have hterm : ∀ k : Fin n,
            FinField.mul (if ((j.1 < m && k.1 == m + j.1) || (k.1 < m && j.1 == m + k.1)) then true else false)
                         (FinField.mul (u j) (v k)) =
            FinField.mul (deltaF tgt k) (FinField.mul (u j) (v k)) := by
          intro k
          have hk_lt : (k.1 < m && j.1 == m + k.1) = false := by
            cases hkl : decide (k.1 < m)
            · rfl
            · have hk1 : k.1 < m := of_decide_eq_true hkl
              have hne : j.1 ≠ m + k.1 := by omega
              rw [beq_eq_false_iff_ne.mpr hne]; rfl
          have hcond : ((j.1 < m && k.1 == m + j.1) || (k.1 < m && j.1 == m + k.1)) = beqFin tgt k := by
            rw [hk_lt, Bool.or_false, decide_eq_true h1, Bool.true_and]
            change (k.1 == tgt.1) = (tgt.1 == k.1)
            cases heq : (k.1 == tgt.1)
            · have hne : k.1 ≠ tgt.1 := beq_eq_false_iff_ne.mp heq
              exact (beq_eq_false_iff_ne.mpr (Ne.symm hne)).symm
            · have h_eq : k.1 = tgt.1 := beq_iff_eq.mp heq
              rw [h_eq]; exact (Nat.beq_refl _).symm
          rw [hcond]; dsimp [deltaF]; cases beqFin tgt k <;> rfl
        rw [sumF_congr n hterm, sumF_delta_left]
      · rename_i h1
        split
        · rename_i h2
          let tgt : Fin n := ⟨j.1 - m, by omega⟩
          have hterm : ∀ k : Fin n,
              FinField.mul (if ((j.1 < m && k.1 == m + j.1) || (k.1 < m && j.1 == m + k.1)) then true else false)
                           (FinField.mul (u j) (v k)) =
              FinField.mul (deltaF tgt k) (FinField.mul (u j) (v k)) := by
            intro k
            have hcond : ((j.1 < m && k.1 == m + j.1) || (k.1 < m && j.1 == m + k.1)) = beqFin tgt k := by
              rw [decide_eq_false h1, Bool.false_and, Bool.false_or]
              cases hbq : beqFin tgt k
              · have hk : tgt ≠ k := (beqFin_false_iff tgt k).mp hbq
                cases hkl : decide (k.1 < m)
                · rfl
                · have hk1 : k.1 < m := of_decide_eq_true hkl
                  have hne : j.1 ≠ m + k.1 := by
                    intro heq; apply hk; apply Fin.ext; dsimp [tgt]; omega
                  rw [beq_eq_false_iff_ne.mpr hne]; rfl
              · have hk : tgt = k := (beqFin_true_iff tgt k).mp hbq
                subst hk
                have hk1 : tgt.1 < m := by dsimp [tgt]; omega
                have hk2 : j.1 = m + tgt.1 := by dsimp [tgt]; omega
                rw [decide_eq_true hk1, hk2]
                exact (Bool.true_and _).trans (Nat.beq_refl _)
            rw [hcond]; dsimp [deltaF]; cases beqFin tgt k <;> rfl
          rw [sumF_congr n hterm, sumF_delta_left]
        · rename_i h2
          have hterm : ∀ k : Fin n,
              FinField.mul (if ((j.1 < m && k.1 == m + j.1) || (k.1 < m && j.1 == m + k.1)) then true else false)
                           (FinField.mul (u j) (v k)) = FinField.zero := by
            intro k
            have hne : ∀ (hk1 : k.1 < m), j.1 ≠ m + k.1 := fun hk1 => by omega
            have hcond : ((j.1 < m && k.1 == m + j.1) || (k.1 < m && j.1 == m + k.1)) = false := by
              rw [decide_eq_false h1, Bool.false_and, Bool.false_or]
              cases hkl : decide (k.1 < m)
              · rfl
              · have hk1 : k.1 < m := of_decide_eq_true hkl
                rw [beq_eq_false_iff_ne.mpr (hne hk1)]; rfl
            rw [hcond]; exact FinField.zero_mul _
          rw [sumF_congr n hterm, sumF_zero]
    rw [sumF_congr n hsplit_inner]
    -- Peel off last two terms (n = (m+m)+1+1), then split sumF (m+m) into first m and second m
    have hpeel : ∀ (f : Fin n → F2),
        sumF n f = FinField.add (FinField.add (sumF (m + m) (fun j => f ⟨j.1, by omega⟩)) (f penult)) (f last) := by
      intro f; rfl
    rw [hpeel]
    have hpen_z : (if h1 : penult.1 < m then FinField.mul (u penult) (v ⟨m + penult.1, by omega⟩)
                   else if h2 : penult.1 < m + m then FinField.mul (u penult) (v ⟨penult.1 - m, by omega⟩)
                   else FinField.zero) = FinField.zero := by
      split
      · rename_i h1; dsimp [penult] at h1; omega
      · split
        · rename_i h2; dsimp [penult] at h2; omega
        · rfl
    have hlast_z : (if h1 : last.1 < m then FinField.mul (u last) (v ⟨m + last.1, by omega⟩)
                    else if h2 : last.1 < m + m then FinField.mul (u last) (v ⟨last.1 - m, by omega⟩)
                    else FinField.zero) = FinField.zero := by
      split
      · rename_i h1; dsimp [last] at h1; omega
      · split
        · rename_i h2; dsimp [last] at h2; omega
        · rfl
    rw [hpen_z, hlast_z, FinField.add_zero, FinField.add_zero]
    rw [sumF_append m m]
    dsimp [bForm, dotF, fstVec, sndVec, initVec]
    congr 1
    · refine sumF_congr m (fun i => ?_)
      split
      · rfl
      · rename_i h1; exact False.elim (h1 i.2)
    · refine sumF_congr m (fun i => ?_)
      have h1 : ¬ (m + i.1 < m) := by omega
      have h2 : m + i.1 < m + m := by omega
      have hsub : m + i.1 - m = i.1 := by omega
      split
      · rename_i hlt; exact False.elim (h1 hlt)
      · rw [FinField.mul_comm]
        have hidx : (⟨m + i.1 - m, by omega⟩ : Fin n) = ⟨i.1, by omega⟩ := Fin.ext hsub
        rw [hidx]
  -- Now evaluate evalT (sepBentTensor m) h x y = h_last * bForm x y + x_last * bForm h y + y_last * bForm h x
  have hevalT : ∀ h x y : FVec F2 n,
      evalT (sepBentTensor m) h x y =
      FinField.add (FinField.add (FinField.mul (h last) (bForm x y))
                                 (FinField.mul (x last) (bForm h y)))
                   (FinField.mul (y last) (bForm h x)) := by
    intro h x y
    dsimp [evalT, sepBentTensor]
    -- Split by the 3 disjoint cases of which index equals `last` (since isPair a b requires a, b < m+m < last!)
    have hdisj : ∀ i j k : Fin n,
        FinField.mul
          ((beqFin i last && ((j.1 < m && k.1 == m + j.1) || (k.1 < m && j.1 == m + k.1))) ||
           (beqFin j last && ((i.1 < m && k.1 == m + i.1) || (k.1 < m && i.1 == m + k.1))) ||
           (beqFin k last && ((i.1 < m && j.1 == m + i.1) || (j.1 < m && i.1 == m + j.1))))
          (FinField.mul (h i) (FinField.mul (x j) (y k))) =
      FinField.add
        (FinField.add
          (FinField.mul (deltaF last i) (FinField.mul (h i)
            (FinField.mul (if ((j.1 < m && k.1 == m + j.1) || (k.1 < m && j.1 == m + k.1)) then true else false)
                          (FinField.mul (x j) (y k)))))
          (FinField.mul (deltaF last j) (FinField.mul (x j)
            (FinField.mul (if ((i.1 < m && k.1 == m + i.1) || (k.1 < m && i.1 == m + k.1)) then true else false)
                          (FinField.mul (h i) (y k))))))
        (FinField.mul (deltaF last k) (FinField.mul (y k)
          (FinField.mul (if ((i.1 < m && j.1 == m + i.1) || (j.1 < m && i.1 == m + j.1)) then true else false)
                        (FinField.mul (h i) (x j))))) := by
      intro i j k
      have hpair_not_last : ∀ a b : Fin n, beqFin a last = true →
          ((a.1 < m && b.1 == m + a.1) || (b.1 < m && a.1 == m + b.1)) = false := by
        intro a b ha
        have hal : a = last := (beqFin_true_iff a last).mp ha
        subst hal
        have h1 : ¬ (last.1 < m) := by dsimp [last]; omega
        rw [decide_eq_false h1, Bool.false_and, Bool.false_or]
        cases hbl : decide (b.1 < m)
        · rfl
        · have hb1 : b.1 < m := of_decide_eq_true hbl
          have hne : last.1 ≠ m + b.1 := by dsimp [last]; omega
          rw [beq_eq_false_iff_ne.mpr hne]; rfl
      have hpair_sym : ∀ a b : Fin n,
          ((a.1 < m && b.1 == m + a.1) || (b.1 < m && a.1 == m + b.1)) =
          ((b.1 < m && a.1 == m + b.1) || (a.1 < m && b.1 == m + a.1)) := by
        intro a b; exact Bool.or_comm _ _
      have hbeq_comm : ∀ a : Fin n, beqFin last a = beqFin a last := by
        intro a; change (last.1 == a.1) = (a.1 == last.1)
        cases heq : (last.1 == a.1)
        · have hne : last.1 ≠ a.1 := beq_eq_false_iff_ne.mp heq
          exact (beq_eq_false_iff_ne.mpr (Ne.symm hne)).symm
        · have h_eq : last.1 = a.1 := beq_iff_eq.mp heq
          rw [h_eq]; exact (Nat.beq_refl _).symm
      dsimp [deltaF]
      rw [hbeq_comm i, hbeq_comm j, hbeq_comm k]
      cases hi : beqFin i last <;> cases hj : beqFin j last <;> cases hk : beqFin k last
      · simp only [Bool.false_and, Bool.false_or]
        rfl
      · simp only [Bool.false_and, Bool.false_or, Bool.true_and, ite_true]
        cases ((i.1 < m && j.1 == m + i.1) || (j.1 < m && i.1 == m + j.1)) <;>
        cases h i <;> cases x j <;> cases y k <;> rfl
      · simp only [Bool.false_and, Bool.false_or, Bool.or_false, Bool.true_and, ite_true]
        cases ((i.1 < m && k.1 == m + i.1) || (k.1 < m && i.1 == m + k.1)) <;>
        cases h i <;> cases x j <;> cases y k <;> rfl
      · rw [hpair_sym i j, hpair_not_last j i hj, hpair_sym i k, hpair_not_last k i hk, hpair_not_last j k hj]
        simp only [Bool.and_false, Bool.false_or, ite_true]
        change false = xor (xor false (true && (x j && (false && (h i && y k))))) (true && (y k && (false && (h i && x j))))
        simp only [Bool.false_and, Bool.and_false, Bool.false_xor]
      · simp only [Bool.false_and, Bool.or_false, Bool.true_and, ite_true]
        cases ((j.1 < m && k.1 == m + j.1) || (k.1 < m && j.1 == m + k.1)) <;>
        cases h i <;> cases x j <;> cases y k <;> rfl
      · rw [hpair_not_last i j hi, hpair_sym j k, hpair_not_last k j hk, hpair_not_last i k hi]
        simp only [Bool.and_false, Bool.false_or, ite_true]
        change false = xor (xor (true && (h i && (false && (x j && y k)))) false) (true && (y k && (false && (h i && x j))))
        simp only [Bool.false_and, Bool.and_false, Bool.false_xor]
      · rw [hpair_not_last i k hi, hpair_not_last j k hj, hpair_not_last i j hi]
        simp only [Bool.and_false, Bool.false_or, ite_true]
        change false = xor (xor (true && (h i && (false && (x j && y k)))) (true && (x j && (false && (h i && y k))))) false
        simp only [Bool.false_and, Bool.and_false, Bool.false_xor]
      · rw [hpair_not_last i j hi, hpair_not_last i k hi, hpair_not_last j k hj]
        simp only [Bool.and_false, Bool.false_or, ite_true]
        change false = xor (xor (true && (h i && (false && (x j && y k)))) (true && (x j && (false && (h i && y k))))) (true && (y k && (false && (h i && x j))))
        simp only [Bool.false_and, Bool.and_false, Bool.false_xor]
    rw [sumF_congr n (fun i => sumF_congr n (fun j => sumF_congr n (fun k => hdisj i j k)))]
    simp only [sumF_add]
    congr 1
    · congr 1
      · have hs1 : ∀ i : Fin n,
            sumF n (fun j => sumF n (fun k =>
              FinField.mul (deltaF last i) (FinField.mul (h i)
                (FinField.mul (if ((j.1 < m && k.1 == m + j.1) || (k.1 < m && j.1 == m + k.1)) then true else false)
                              (FinField.mul (x j) (y k)))))) =
            FinField.mul (deltaF last i) (FinField.mul (h i) (bForm x y)) := by
          intro i
          have h1 : ∀ j : Fin n,
              sumF n (fun k =>
                FinField.mul (deltaF last i) (FinField.mul (h i)
                  (FinField.mul (if ((j.1 < m && k.1 == m + j.1) || (k.1 < m && j.1 == m + k.1)) then true else false)
                                (FinField.mul (x j) (y k))))) =
              FinField.mul (deltaF last i) (FinField.mul (h i)
                (sumF n (fun k =>
                  FinField.mul (if ((j.1 < m && k.1 == m + j.1) || (k.1 < m && j.1 == m + k.1)) then true else false)
                               (FinField.mul (x j) (y k))))) := by
            intro j
            rw [sumF_mul_left, sumF_mul_left]
          rw [sumF_congr n h1, sumF_mul_left, sumF_mul_left, hpair_eval x y]
        rw [sumF_congr n hs1, sumF_delta_left]
      · rw [sumF_swap n n]
        have hs2 : ∀ j : Fin n,
            sumF n (fun i => sumF n (fun k =>
              FinField.mul (deltaF last j) (FinField.mul (x j)
                (FinField.mul (if ((i.1 < m && k.1 == m + i.1) || (k.1 < m && i.1 == m + k.1)) then true else false)
                              (FinField.mul (h i) (y k)))))) =
            FinField.mul (deltaF last j) (FinField.mul (x j) (bForm h y)) := by
          intro j
          have h1 : ∀ i : Fin n,
              sumF n (fun k =>
                FinField.mul (deltaF last j) (FinField.mul (x j)
                  (FinField.mul (if ((i.1 < m && k.1 == m + i.1) || (k.1 < m && i.1 == m + k.1)) then true else false)
                                (FinField.mul (h i) (y k))))) =
              FinField.mul (deltaF last j) (FinField.mul (x j)
                (sumF n (fun k =>
                  FinField.mul (if ((i.1 < m && k.1 == m + i.1) || (k.1 < m && i.1 == m + k.1)) then true else false)
                               (FinField.mul (h i) (y k))))) := by
            intro i
            rw [sumF_mul_left, sumF_mul_left]
          rw [sumF_congr n h1, sumF_mul_left, sumF_mul_left, hpair_eval h y]
        rw [sumF_congr n hs2, sumF_delta_left]
    · have hsw1 : ∀ i : Fin n,
          sumF n (fun j => sumF n (fun k =>
            FinField.mul (deltaF last k) (FinField.mul (y k)
              (FinField.mul (if ((i.1 < m && j.1 == m + i.1) || (j.1 < m && i.1 == m + j.1)) then true else false)
                            (FinField.mul (h i) (x j)))))) =
          sumF n (fun k => sumF n (fun j =>
            FinField.mul (deltaF last k) (FinField.mul (y k)
              (FinField.mul (if ((i.1 < m && j.1 == m + i.1) || (j.1 < m && i.1 == m + j.1)) then true else false)
                            (FinField.mul (h i) (x j)))))) :=
        fun i => sumF_swap n n _
      rw [sumF_congr n hsw1, sumF_swap n n]
      have hs3 : ∀ k : Fin n,
          sumF n (fun i => sumF n (fun j =>
            FinField.mul (deltaF last k) (FinField.mul (y k)
              (FinField.mul (if ((i.1 < m && j.1 == m + i.1) || (j.1 < m && i.1 == m + j.1)) then true else false)
                            (FinField.mul (h i) (x j)))))) =
          FinField.mul (deltaF last k) (FinField.mul (y k) (bForm h x)) := by
        intro k
        have h1 : ∀ i : Fin n,
            sumF n (fun j =>
              FinField.mul (deltaF last k) (FinField.mul (y k)
                (FinField.mul (if ((i.1 < m && j.1 == m + i.1) || (j.1 < m && i.1 == m + j.1)) then true else false)
                              (FinField.mul (h i) (x j))))) =
            FinField.mul (deltaF last k) (FinField.mul (y k)
              (sumF n (fun j =>
                FinField.mul (if ((i.1 < m && j.1 == m + i.1) || (j.1 < m && i.1 == m + j.1)) then true else false)
                             (FinField.mul (h i) (x j))))) := by
          intro i
          rw [sumF_mul_left, sumF_mul_left]
        rw [sumF_congr n h1, sumF_mul_left, sumF_mul_left, hpair_eval h x]
      rw [sumF_congr n hs3, sumF_delta_left]
  -- Finally prove IsCubicWithTensor via exact Bool expansion of deriv1 (sepBentCubic m) h
  intro h x y
  have hdot : dotF x (matVecMul (slice1 (sepBentTensor m) h) y) = evalT (sepBentTensor m) h x y :=
    (evalT_eq_dotF_slice1 (sepBentTensor m) h x y).symm
  rw [hdot, hevalT]
  have hP : ∀ w : FVec F2 n, sepBentCubic m w = FinField.mul (w last) (FinField.add (w penult) (qForm w)) :=
    fun _ => rfl
  have hzero_vec : vecAdd (vecZero n) h = h := vecAdd_zero_left h
  have hb_add : ∀ a b c : FVec F2 n,
      bForm (vecAdd a b) c = FinField.add (bForm a c) (bForm b c) := by
    intro a b c; dsimp [bForm]
    rw [hfst_add, hsnd_add, dotF_add_left, dotF_add_right]
    change xor (xor (dotF _ _) (dotF _ _)) (xor (dotF _ _) (dotF _ _)) =
           xor (xor (dotF _ _) (dotF _ _)) (xor (dotF _ _) (dotF _ _))
    cases dotF (fstVec (initVec (initVec a))) (sndVec (initVec (initVec c))) <;>
    cases dotF (fstVec (initVec (initVec b))) (sndVec (initVec (initVec c))) <;>
    cases dotF (fstVec (initVec (initVec c))) (sndVec (initVec (initVec a))) <;>
    cases dotF (fstVec (initVec (initVec c))) (sndVec (initVec (initVec b))) <;> rfl
  have hb_sym : ∀ u v : FVec F2 n, bForm u v = bForm v u :=
    fun u v => FinField.add_comm _ _
  dsimp [deriv1]
  rw [hzero_vec, hP, hP, hP, hP, hP, hP, hP, hP]
  have hzl : vecZero n last = false := rfl
  have hzp : vecZero n penult = false := rfl
  rw [hzl, hzp, hq_zero]
  simp only [vecAdd, hq_add, hb_add]
  rw [hb_sym x h, hb_sym y h]
  have hbool : ∀ (hl xl yl hp xp yp qh qx qy bhx bhy bxy : F2),
      FinField.add
        (FinField.add
          (FinField.add
            (FinField.mul (FinField.add (FinField.add xl yl) hl)
              (FinField.add (FinField.add (FinField.add xp yp) hp)
                (FinField.add (FinField.add (FinField.add (FinField.add qx qy) bxy) qh)
                  (FinField.add bhx bhy))))
            (FinField.mul (FinField.add xl yl)
              (FinField.add (FinField.add xp yp)
                (FinField.add (FinField.add qx qy) bxy))))
          (FinField.add
            (FinField.mul (FinField.add xl hl)
              (FinField.add (FinField.add xp hp)
                (FinField.add (FinField.add qx qh) bhx)))
            (FinField.mul xl (FinField.add xp qx))))
        (FinField.add
          (FinField.mul (FinField.add yl hl)
            (FinField.add (FinField.add yp hp)
              (FinField.add (FinField.add qy qh) bhy)))
          (FinField.mul yl (FinField.add yp qy))) =
      FinField.add
        (FinField.add (FinField.mul hl (FinField.add hp qh))
          (FinField.mul false (FinField.add false false)))
        (FinField.add (FinField.add (FinField.mul hl bxy) (FinField.mul xl bhy))
          (FinField.mul yl bhx)) := by
    decide
  exact hbool (h last) (x last) (y last) (h penult) (x penult) (y penult)
              (qForm h) (qForm x) (qForm y) (bForm h x) (bForm h y) (bForm x y)

/-- Exact Walsh spectrum of Proposition 8.2 witness `sepBentCubic m (x, y, t) = t * (y + <x^(1), x^(2)>)`:
    supported on two disjoint blocks `cy = false` (value `2^(2m+1)` at `xi0 = 0`, else `0`)
    and `cy = true` (value `signF2 ct * 2 * walshInt q0 xi0` of magnitude `2^(m+1)` everywhere). -/
theorem sepBentCubic_walsh_exact (m : Nat) (xi0 : FVec F2 (m + m)) (cy ct : F2) :
    walshInt (sepBentCubic m) (snocVec (snocVec xi0 cy) ct) =
    if cy = false then
      if xi0 = vecZero (m + m) then ((2 ^ ((m + m) + 1) : Nat) : Int) else 0
    else
      signF2 ct * (2 * walshInt (sepMaskCubic (fun _ : FVec F2 m => false)) xi0) := by
  let q0 : FVec F2 (m + m) → F2 := sepMaskCubic (fun _ => false)
  have hq0_eq : ∀ u : FVec F2 (m + m), q0 u = dotF (fstVec u) (sndVec u) := by
    intro u; dsimp [q0, sepMaskCubic]; exact FinField.add_zero _
  have hinit_snoc : ∀ {k : Nat} (v : FVec F2 k) (b : F2), initVec (snocVec v b) = v := by
    intro k v b; funext i; dsimp [initVec, snocVec]; simp [i.2]
  have hlast_snoc : ∀ {k : Nat} (v : FVec F2 k) (b : F2), snocVec v b ⟨k, Nat.lt_succ_self k⟩ = b := by
    intro k v b; dsimp [snocVec]; simp
  have hpenult : ∀ (u : FVec F2 (m + m)) (y t : F2),
      snocVec (snocVec u y) t ⟨m + m, by omega⟩ = y := by
    intro u y t
    dsimp [snocVec]
    have hlt : m + m < (m + m) + 1 := Nat.lt_succ_self (m + m)
    simp only [hlt, dite_true]
    have hnot : ¬ (m + m < m + m) := by omega
    simp only [hnot, dite_false]
  -- Expand walshInt over t in {false, true} and y in {false, true}
  dsimp [walshInt]
  change sumVecInt ((m + m) + 1) (fun v =>
      signF2 (FinField.add (sepBentCubic m (snocVec v false))
                           (dotF (snocVec v false) (snocVec (snocVec xi0 cy) ct)))) +
    sumVecInt ((m + m) + 1) (fun v =>
      signF2 (FinField.add (sepBentCubic m (snocVec v true))
                           (dotF (snocVec v true) (snocVec (snocVec xi0 cy) ct)))) = _
  have ht0 : sumVecInt ((m + m) + 1) (fun v =>
      signF2 (FinField.add (sepBentCubic m (snocVec v false))
                           (dotF (snocVec v false) (snocVec (snocVec xi0 cy) ct)))) =
      if cy = false then (if xi0 = vecZero (m + m) then ((2 ^ ((m + m) + 1) : Nat) : Int) else 0) else 0 := by
    have hcongr : ∀ v : FVec F2 ((m + m) + 1),
        signF2 (FinField.add (sepBentCubic m (snocVec v false))
                             (dotF (snocVec v false) (snocVec (snocVec xi0 cy) ct))) =
        signF2 (dotF v (snocVec xi0 cy)) := by
      intro v; dsimp [sepBentCubic]
      rw [hlast_snoc v false, dotF_snoc, hinit_snoc (snocVec xi0 cy) ct]
      change signF2 (xor (false && _) (xor (dotF v (snocVec xi0 cy)) (false && _))) =
             signF2 (dotF v (snocVec xi0 cy))
      simp
    rw [sumVecInt_congr ((m + m) + 1) hcongr, sumVecInt_char_orth]
    by_cases hcy : cy = false
    · subst hcy; simp only [ite_true]
      by_cases hx0 : xi0 = vecZero (m + m)
      · subst hx0
        have hz : snocVec (vecZero (m + m)) false = vecZero ((m + m) + 1) := by
          funext i; dsimp [snocVec, vecZero]; split <;> rfl
        rw [hz]; simp only [ite_true]
      · have hne : snocVec xi0 false ≠ vecZero ((m + m) + 1) := by
          intro h; apply hx0; funext i
          have hi := congrFun h ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          dsimp [snocVec, vecZero] at hi; simp [i.2] at hi; exact hi
        simp only [hx0, hne, ite_false]
    · have hcy_t : cy = true := by cases cy; exact False.elim (hcy rfl); rfl
      subst hcy_t
      have hne : snocVec xi0 true ≠ vecZero ((m + m) + 1) := by
        intro h
        have hl := congrFun h ⟨m + m, Nat.lt_succ_self (m + m)⟩
        rw [hlast_snoc] at hl; cases hl
      simp only [hne, Bool.true_eq_false, ite_false]
  have ht1 : sumVecInt ((m + m) + 1) (fun v =>
      signF2 (FinField.add (sepBentCubic m (snocVec v true))
                           (dotF (snocVec v true) (snocVec (snocVec xi0 cy) ct)))) =
      if cy = false then 0 else signF2 ct * (2 * walshInt q0 xi0) := by
    change sumVecInt (m + m) (fun u =>
        signF2 (FinField.add (sepBentCubic m (snocVec (snocVec u false) true))
                             (dotF (snocVec (snocVec u false) true) (snocVec (snocVec xi0 cy) ct)))) +
      sumVecInt (m + m) (fun u =>
        signF2 (FinField.add (sepBentCubic m (snocVec (snocVec u true) true))
                             (dotF (snocVec (snocVec u true) true) (snocVec (snocVec xi0 cy) ct)))) = _
    have hy0 : ∀ u : FVec F2 (m + m),
        signF2 (FinField.add (sepBentCubic m (snocVec (snocVec u false) true))
                             (dotF (snocVec (snocVec u false) true) (snocVec (snocVec xi0 cy) ct))) =
        signF2 ct * signF2 (FinField.add (q0 u) (dotF u xi0)) := by
      intro u; dsimp [sepBentCubic]
      rw [hlast_snoc _ true, hpenult u false true, hinit_snoc, hinit_snoc, ← hq0_eq u,
          dotF_snoc, hinit_snoc, hlast_snoc, dotF_snoc, hinit_snoc, hlast_snoc]
      change signF2 (xor (true && xor false (q0 u)) (xor (xor (dotF u xi0) (false && cy)) (true && ct))) = _
      simp only [Bool.true_and, Bool.false_and, Bool.false_xor, Bool.xor_false]
      change signF2 (FinField.add (q0 u) (FinField.add (dotF u xi0) ct)) = _
      rw [signF2_add, signF2_add, signF2_add, Int.mul_comm (signF2 (dotF u xi0)) (signF2 ct),
          Int.mul_left_comm (signF2 (q0 u)) (signF2 ct)]
    have hy1 : ∀ u : FVec F2 (m + m),
        signF2 (FinField.add (sepBentCubic m (snocVec (snocVec u true) true))
                             (dotF (snocVec (snocVec u true) true) (snocVec (snocVec xi0 cy) ct))) =
        (-(signF2 cy)) * (signF2 ct * signF2 (FinField.add (q0 u) (dotF u xi0))) := by
      intro u; dsimp [sepBentCubic]
      rw [hlast_snoc _ true, hpenult u true true, hinit_snoc, hinit_snoc, ← hq0_eq u,
          dotF_snoc, hinit_snoc, hlast_snoc, dotF_snoc, hinit_snoc, hlast_snoc]
      change signF2 (xor (true && xor true (q0 u)) (xor (xor (dotF u xi0) (true && cy)) (true && ct))) = _
      simp only [Bool.true_and]
      cases cy <;> cases ct <;> cases q0 u <;> cases dotF u xi0 <;> rfl
    rw [sumVecInt_congr (m + m) hy0, sumVecInt_congr (m + m) hy1,
        sumVecInt_mul_left, sumVecInt_mul_left, sumVecInt_mul_left]
    change signF2 ct * walshInt q0 xi0 + (-(signF2 cy)) * (signF2 ct * walshInt q0 xi0) = _
    cases cy
    · change signF2 ct * walshInt q0 xi0 + (-1) * (signF2 ct * walshInt q0 xi0) = 0
      omega
    · simp only [Bool.true_eq_false, ite_false]
      change signF2 ct * walshInt q0 xi0 + (-(-1)) * (signF2 ct * walshInt q0 xi0) =
             signF2 ct * (2 * walshInt q0 xi0)
      rw [Int.neg_neg, Int.one_mul, ← Int.two_mul, Int.mul_left_comm (2 : Int) (signF2 ct)]
  rw [ht0, ht1]
  cases cy
  · simp only [ite_true, Int.add_zero]; rfl
  · simp only [Bool.true_eq_false, ite_false, Int.zero_add]; rfl

/-- Exact exponential Fourier `l_1` mass AND exact max Walsh coefficient (`M = 1/2`)
    of Proposition 8.2 witness `sepBentCubic m (x, y, t) = t * (y + <x^(1), x^(2)>)` for EVERY `m : Nat`:
    (1) `fourierL1Num (sepBentCubic m) = (1 + 2^m) * 2^(2m + 2)` (`A = 1 + 2^m`),
    (2) `(walshInt (sepBentCubic m) (vecZero _)).natAbs = 2^(2m + 1)` (`M = 1/2`),
    (3) `∀ xi, (walshInt (sepBentCubic m) xi).natAbs ≤ 2^(2m + 1)`! -/
theorem sepBentCubic_fourierL1Num (m : Nat) :
    fourierL1Num (sepBentCubic m) = (1 + 2 ^ m) * 2 ^ (((m + m) + 1) + 1) ∧
    (walshInt (sepBentCubic m) (vecZero (((m + m) + 1) + 1))).natAbs = 2 ^ ((m + m) + 1) ∧
    (∀ xi : FVec F2 (((m + m) + 1) + 1), (walshInt (sepBentCubic m) xi).natAbs ≤ 2 ^ ((m + m) + 1)) := by
  let q0 : FVec F2 (m + m) → F2 := sepMaskCubic (fun _ => false)
  have hq0_abs : ∀ xi0 : FVec F2 (m + m), (walshInt q0 xi0).natAbs = 2 ^ m :=
    sepMaskCubic_walsh_abs (fun _ => false)
  -- 1. Exact fourierL1Num
  have hL1 : fourierL1Num (sepBentCubic m) = (1 + 2 ^ m) * 2 ^ (((m + m) + 1) + 1) := by
    dsimp [fourierL1Num]
    rw [sumVec_F2_succ, sumVec_F2_succ, sumVec_F2_succ]
    have hcy0 : ∀ ct : F2,
        sumVec (F := F2) (m + m) (fun xi0 => (walshInt (sepBentCubic m) (snocVec (snocVec xi0 false) ct)).natAbs) =
        2 ^ ((m + m) + 1) := by
      intro ct
      have hc : ∀ xi0 : FVec F2 (m + m),
          (walshInt (sepBentCubic m) (snocVec (snocVec xi0 false) ct)).natAbs =
          if xi0 = vecZero (m + m) then 2 ^ ((m + m) + 1) else 0 := by
        intro xi0; rw [sepBentCubic_walsh_exact]; simp only [ite_true]
        by_cases h0 : xi0 = vecZero (m + m) <;> simp [h0]
      rw [sumVec_congr (m + m) hc, sumVec_delta (m + m) (vecZero (m + m)) (fun _ => 2 ^ ((m + m) + 1))]
    have hcy1 : ∀ ct : F2,
        sumVec (F := F2) (m + m) (fun xi0 => (walshInt (sepBentCubic m) (snocVec (snocVec xi0 true) ct)).natAbs) =
        2 ^ (m + m) * (2 * 2 ^ m) := by
      intro ct
      have hc : ∀ xi0 : FVec F2 (m + m),
          (walshInt (sepBentCubic m) (snocVec (snocVec xi0 true) ct)).natAbs = 2 * 2 ^ m := by
        intro xi0; rw [sepBentCubic_walsh_exact]
        simp only [Bool.true_eq_false, ite_false]
        rw [Int.natAbs_mul, signF2_natAbs, Nat.one_mul, Int.natAbs_mul, hq0_abs xi0]
        rfl
      rw [sumVec_congr (m + m) hc, sumVec_const]
      rfl
    rw [hcy0 false, hcy1 false, hcy0 true, hcy1 true]
    have hp1 : 2 ^ ((m + m) + 1) = 2 * 2 ^ (m + m) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp2 : 2 ^ (((m + m) + 1) + 1) = 4 * 2 ^ (m + m) := by
      rw [Nat.pow_succ, hp1]; omega
    rw [hp1, hp2, Nat.add_mul, Nat.one_mul]
    have hmul : 2 ^ (m + m) * (2 * 2 ^ m) + 2 ^ (m + m) * (2 * 2 ^ m) = 2 ^ m * (4 * 2 ^ (m + m)) := by
      have h1 : 2 ^ (m + m) * (2 * 2 ^ m) = 2 * (2 ^ m * 2 ^ (m + m)) := by
        rw [Nat.mul_comm (2 ^ (m + m)), Nat.mul_assoc]
      have h2 : 2 ^ m * (4 * 2 ^ (m + m)) = 4 * (2 ^ m * 2 ^ (m + m)) := by
        rw [Nat.mul_left_comm]
      rw [h1, h2]; omega
    omega
  -- 2. Exact value at vecZero (M = 1/2)
  have hzero : (walshInt (sepBentCubic m) (vecZero (((m + m) + 1) + 1))).natAbs = 2 ^ ((m + m) + 1) := by
    have hz : vecZero (((m + m) + 1) + 1) = snocVec (snocVec (vecZero (m + m)) false) false := by
      funext i; dsimp [vecZero, snocVec]
      split
      · split <;> rfl
      · rfl
    rw [hz, sepBentCubic_walsh_exact]
    simp
  -- 3. Upper bound for all xi
  have hmax : ∀ xi : FVec F2 (((m + m) + 1) + 1), (walshInt (sepBentCubic m) xi).natAbs ≤ 2 ^ ((m + m) + 1) := by
    intro xi
    let v := initVec xi
    let ct := xi ⟨(m + m) + 1, Nat.lt_succ_self ((m + m) + 1)⟩
    let xi0 := initVec v
    let cy := v ⟨m + m, Nat.lt_succ_self (m + m)⟩
    have hxi : xi = snocVec (snocVec xi0 cy) ct := by
      have h1 : snocVec v ct = xi := snocVec_init_last xi
      have h2 : snocVec xi0 cy = v := snocVec_init_last v
      rw [h2, h1]
    rw [hxi, sepBentCubic_walsh_exact]
    cases cy
    · simp only [ite_true]
      by_cases h0 : xi0 = vecZero (m + m)
      · simp [h0]
      · simp [h0]
    · simp only [Bool.true_eq_false, ite_false]
      rw [Int.natAbs_mul, signF2_natAbs, Nat.one_mul, Int.natAbs_mul, hq0_abs xi0]
      change 2 * 2 ^ m ≤ 2 ^ ((m + m) + 1)
      have hle : 2 ^ m ≤ 2 ^ (m + m) := by
        rw [Nat.pow_add]
        have hpos : 1 ≤ 2 ^ m := Nat.pow_pos (by omega)
        have := Nat.mul_le_mul_left (2 ^ m) hpos
        omega
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  exact ⟨hL1, hzero, hmax⟩

end WeylDefect

end LowCharRank

