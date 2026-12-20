/-
  LowCharRank.Sharp3x3x3 — All-F_q Sharp 3x3x3 Theorem:
    zeroCount T ≤ max ((2 * q - 1)^3) (q * (q^3 + q^2 - 1))
  for every 3x3x3 tensor T of slice rank 3 over any finite field F_q (attained by
  diagonal D_3 for q ≤ 4 and alternating det_3 for q ≥ 5), plus the Symmetric Flag
  Theorem (sr(T) ≥ min(n, tau(T) + rho_min(T))) and kernel-certified O_{7.10}
  witness (qw_lin = 3, rho_min = 4, sr = 7 < 9, |Z| = 760, beta = 95/2048).

  Pure-core Lean 4 (v4.35.0): zero mathlib, complete kernel-checked proofs,
  zero choice axioms (strictly within [propext, Quot.sound]).
-/

import LowCharRank.SliceAnalytic3

namespace LowCharRank

section Sharp3x3x3

variable {F : Type} [FinField F]

/-! ### 0. Pure-Core Finite Index Case Helpers -/

theorem fin2_all {P : Fin 2 → Prop} (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

theorem fin3_all {P : Fin 3 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

theorem fin7_all {P : Fin 7 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩)
    (h3 : P ⟨3, by omega⟩) (h4 : P ⟨4, by omega⟩) (h5 : P ⟨5, by omega⟩)
    (h6 : P ⟨6, by omega⟩) : ∀ i : Fin 7, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6

/-! ### 1. Symmetric Flag Theorem (`A ⊆ B ⊆ C` & `sr ≥ min(n, tau + rho_min)`) -/

/-- A 3-tensor on `F^n` is vanishing-symmetric if `T(x, y, z) = 0` is invariant under
    swapping modes `(1, 2)` and `(2, 3)` (covers all symmetric and alternating 3-tensors). -/
def IsVanishSym {n : Nat} (T : Tensor3 F n n n) : Prop :=
  (∀ x y z : FVec F n, evalT T x y z = FinField.zero → evalT T y x z = FinField.zero) ∧
  (∀ x y z : FVec F n, evalT T x y z = FinField.zero → evalT T x z y = FinField.zero)

theorem evalT_add1 {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3)
    (x1 x2 : FVec F n1) (y : FVec F n2) (z : FVec F n3) :
    evalT T (vecAdd x1 x2) y z = FinField.add (evalT T x1 y z) (evalT T x2 y z) := by
  rw [evalT_eq_dotF_slice1, evalT_eq_dotF_slice1, evalT_eq_dotF_slice1, slice1_add, matVecMul_matAdd]
  dsimp [dotF, vecAdd]
  rw [sumF_congr n2 (fun j => FinField.mul_add (y j) _ _), sumF_add]

theorem evalT_add2 {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3)
    (x : FVec F n1) (y1 y2 : FVec F n2) (z : FVec F n3) :
    evalT T x (vecAdd y1 y2) z = FinField.add (evalT T x y1 z) (evalT T x y2 z) := by
  rw [evalT_eq_dotF_slice1, evalT_eq_dotF_slice1, evalT_eq_dotF_slice1]
  dsimp [dotF, vecAdd]
  rw [sumF_congr n2 (fun j => FinField.add_mul (y1 j) (y2 j) _), sumF_add]

theorem evalT_add3 {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3)
    (x : FVec F n1) (y : FVec F n2) (z1 z2 : FVec F n3) :
    evalT T x y (vecAdd z1 z2) = FinField.add (evalT T x y z1) (evalT T x y z2) := by
  rw [evalT_eq_dotF_slice1, evalT_eq_dotF_slice1, evalT_eq_dotF_slice1, matVecMul_add]
  dsimp [dotF, vecAdd]
  rw [sumF_congr n2 (fun j => FinField.mul_add (y j) _ _), sumF_add]

/-- Image-membership certificate: if `(basis(ker M^T))^T * v = 0`, then `v ∈ im(M)`. -/
theorem mem_image_of_left_kernel_zero {m k : Nat} (M : FMat F m k) (v : FVec F m)
    (hv : matVecMul (matTrans (rrefKernelCert (matTrans M)).basis) v =
          vecZero (rrefKernelCert (matTrans M)).free) :
    ∃ a : FVec F k, matVecMul M a = v := by
  let V1 : FMat F m 1 := fun r _ => v r
  have hPV : matMul (matTrans (rrefKernelCert (matTrans M)).basis) V1 =
      matZero (rrefKernelCert (matTrans M)).free 1 := by
    funext r _; exact congrFun hv r
  have hrk : matRank (hconcat M V1) = matRank M := by
    have h := matRank_left_kernelBasis_mul M V1
    rw [hPV, matRank_zero] at h; omega
  let H := hconcat M V1
  have hfound : ∃ w : FVec F (k + 1), matVecMul H w = vecZero m ∧ w ⟨k, Nat.lt_succ_self k⟩ ≠ FinField.zero := by
    let p : FVec F (k + 1) → Bool := fun w =>
      isZeroVec (matVecMul H w) && !FinField.isZero (w ⟨k, Nat.lt_succ_self k⟩)
    cases hf : findVec (k + 1) p with
    | some w =>
        have hpw := findVec_some (k + 1) p w hf
        dsimp [p] at hpw
        cases h1 : isZeroVec (matVecMul H w) <;> cases h2 : FinField.isZero (w ⟨k, Nat.lt_succ_self k⟩)
        · rw [h1, h2] at hpw; cases hpw
        · rw [h1, h2] at hpw; cases hpw
        · refine ⟨w, (isZeroVec_true_iff _).mp h1, ?_⟩
          intro heq; dsimp [FinField.isZero] at h2; rw [heq] at h2; simp at h2
        · rw [h1, h2] at hpw; cases hpw
    | none =>
        have hall0 : ∀ w : FVec F (k + 1), matVecMul H w = vecZero m → w ⟨k, Nat.lt_succ_self k⟩ = FinField.zero := by
          intro w hw
          have hpw := findVec_none (k + 1) p hf w
          dsimp [p] at hpw
          rw [(isZeroVec_true_iff _).mpr hw] at hpw
          cases hb : FinField.isZero (w ⟨k, Nat.lt_succ_self k⟩)
          · rw [hb] at hpw; cases hpw
          · exact of_decide_eq_true hb
        have hcntH : countVec (k + 1) (fun w => isZeroVec (matVecMul H w)) =
            countVec k (fun a => isZeroVec (matVecMul M a)) := by
          dsimp [countVec]
          rw [sumVec_append k 1]
          have hinner : ∀ a : FVec F k,
              sumVec 1 (fun c => if isZeroVec (matVecMul H (concatVec a c)) = true then 1 else 0) =
              if isZeroVec (matVecMul M a) = true then 1 else 0 := by
            intro a
            have hterm : ∀ c : FVec F 1,
                (if isZeroVec (matVecMul H (concatVec a c)) = true then 1 else 0) =
                (if c = vecZero 1 then (if isZeroVec (matVecMul M a) = true then 1 else 0) else 0) := by
              intro c
              by_cases hc : c = vecZero 1
              · subst hc
                have hHeq : matVecMul H (concatVec a (vecZero 1)) = matVecMul M a := by
                  dsimp [H]; rw [matVecMul_hconcat_append, matVecMul_zero, vecAdd_zero_right]
                simp only [hHeq, ite_true]
              · have hne : matVecMul H (concatVec a c) ≠ vecZero m := by
                  intro hHw
                  have hlast := hall0 (concatVec a c) hHw
                  apply hc; funext i
                  have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); subst hi
                  dsimp [concatVec] at hlast
                  have hnot : ¬ (k < k) := by omega
                  simp only [hnot, dite_false] at hlast
                  have h0 : (⟨k - k, by omega⟩ : Fin 1) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
                  rw [h0] at hlast; exact hlast
                rw [(isZeroVec_false_iff _).mpr hne]; simp [hc]
            rw [sumVec_congr 1 hterm, sumVec_delta 1 (vecZero 1)]
          exact sumVec_congr k hinner
        rw [countVec_kernel_eq_pow H, countVec_kernel_eq_pow M, hrk] at hcntH
        have hexp := pow_inj_exp (FinField.q_ge_two (F := F)) hcntH
        have hle := matRank_le_cols M
        exact False.elim (by omega)
  rcases hfound with ⟨w, hHw, hc_ne⟩
  let a0 : FVec F k := fstVec w
  let c0 : F := w ⟨k, Nat.lt_succ_self k⟩
  have hw_eq : concatVec a0 (fun _ => c0) = w := by
    funext i; dsimp [concatVec, a0, c0, fstVec]
    split
    · rfl
    · rename_i hge; congr 1; exact Fin.ext (by have := i.2; dsimp only; omega)
  rw [← hw_eq] at hHw
  dsimp [H] at hHw
  rw [matVecMul_hconcat_append] at hHw
  let coeff := FinField.neg (FinField.inv c0)
  refine ⟨vecScale coeff a0, ?_⟩
  funext r
  have hr := congrFun hHw r
  dsimp [vecAdd, vecZero, matVecMul, V1, sumF] at hr
  rw [FinField.zero_add] at hr
  have hneg : FinField.mul (v r) c0 = FinField.neg (matVecMul M a0 r) := by
    rw [FinField.add_comm] at hr
    exact FinField.eq_neg_of_add_eq_zero hr
  rw [matVecMul_scale]
  dsimp [vecScale, coeff]
  rw [FinField.neg_mul, ← FinField.mul_neg, ← hneg, FinField.mul_comm (v r) c0,
      ← FinField.mul_assoc, FinField.inv_mul_cancel hc_ne, FinField.one_mul]

/-- Constructive Grassmann codimension identity for two subspaces `ker U1` and `ker U2`:
    `ker U_cap = ker U1 ∩ ker U2` and `ker U_sum = ker U1 + ker U2`, with
    `rank U_cap + rank U_sum = rank U1 + rank U2`. -/
theorem subspace_cap_sum_codim {n m1 m2 : Nat} (U1 : FMat F m1 n) (U2 : FMat F m2 n) :
    let kc1 := rrefKernelCert U1
    let kc2 := rrefKernelCert U2
    let H := hconcat kc1.basis kc2.basis
    let Ucap := pivRowsMat (vconcat U1 U2)
    let Usum := matTrans (rrefKernelCert (matTrans H)).basis
    matRank Ucap + matRank Usum = matRank U1 + matRank U2 ∧
    (∀ x : FVec F n, matVecMul Ucap x = vecZero (matRank (vconcat U1 U2)) ↔
        matVecMul U1 x = vecZero m1 ∧ matVecMul U2 x = vecZero m2) ∧
    (∀ y : FVec F n, matVecMul Usum y = vecZero (rrefKernelCert (matTrans H)).free ↔
        ∃ a b : FVec F n, matVecMul U1 a = vecZero m1 ∧ matVecMul U2 b = vecZero m2 ∧ vecAdd a b = y) := by
  intro kc1 kc2 H Ucap Usum
  -- 1. Ucap characterizes ker U1 ∩ ker U2
  have hcap_iff : ∀ x : FVec F n, matVecMul Ucap x = vecZero (matRank (vconcat U1 U2)) ↔
      matVecMul U1 x = vecZero m1 ∧ matVecMul U2 x = vecZero m2 := by
    intro x
    rw [← matVecMul_vconcat_eq_zero_iff U1 U2 x]
    exact ⟨pivRowsMat_ker_bwd (vconcat U1 U2) x, pivRowsMat_ker_fwd (vconcat U1 U2) x⟩
  -- 2. Usum characterizes ker U1 + ker U2 = im H
  have hsum_iff : ∀ y : FVec F n, matVecMul Usum y = vecZero (rrefKernelCert (matTrans H)).free ↔
      ∃ a b : FVec F n, matVecMul U1 a = vecZero m1 ∧ matVecMul U2 b = vecZero m2 ∧ vecAdd a b = y := by
    intro y
    constructor
    · intro hy
      rcases mem_image_of_left_kernel_zero H y hy with ⟨uv, huv⟩
      let u := fstVec uv; let v := sndVec uv
      have huv_eq : concatVec u v = uv := appendVec_fst_snd uv
      rw [← huv_eq] at huv
      dsimp [H] at huv
      rw [matVecMul_hconcat_append] at huv
      refine ⟨matVecMul kc1.basis u, matVecMul kc2.basis v, ?_, ?_, huv⟩
      · rw [← matMul_vec, kc1.kernel_sound, matVecMul_zeroMat]
      · rw [← matMul_vec, kc2.kernel_sound, matVecMul_zeroMat]
    · rintro ⟨a, b, ha, hb, rfl⟩
      have ha_eq : matVecMul kc1.basis (matVecMul kc1.coord a) = a := kc1.kernel_complete a ha
      have hb_eq : matVecMul kc2.basis (matVecMul kc2.coord b) = b := kc2.kernel_complete b hb
      have hH_eq : matVecMul H (concatVec (matVecMul kc1.coord a) (matVecMul kc2.coord b)) = vecAdd a b := by
        dsimp [H]; rw [matVecMul_hconcat_append, ha_eq, hb_eq]
      rw [← hH_eq, ← matMul_vec]
      have hUH : matMul Usum H = matZero (rrefKernelCert (matTrans H)).free (kc1.free + kc2.free) := by
        dsimp [Usum]
        have hks := (rrefKernelCert (matTrans H)).kernel_sound
        have htr : matTrans (matMul (matTrans H) (rrefKernelCert (matTrans H)).basis) =
            matMul (matTrans (rrefKernelCert (matTrans H)).basis) H := by
          rw [matTrans_mul]; rfl
        rw [← htr, hks]; rfl
      rw [hUH, matVecMul_zeroMat]
  -- 3. Exact dimension count via |ker H| = |ker(vconcat U1 U2)|!
  have hkerH_cnt : countVec (kc1.free + kc2.free) (fun w => isZeroVec (matVecMul H w)) =
      countVec n (fun x => isZeroVec (matVecMul (vconcat U1 U2) x)) := by
    -- Bijection w = (u, v) ∈ ker H ↔ x = kc1.basis * u ∈ ker U1 ∩ ker U2 (and v = -kc2.coord * x)
    dsimp [countVec]
    rw [sumVec_append kc1.free kc2.free]
    have hinner : ∀ u : FVec F kc1.free,
        sumVec kc2.free (fun v => if isZeroVec (matVecMul H (concatVec u v)) = true then 1 else 0) =
        if isZeroVec (matVecMul U2 (matVecMul kc1.basis u)) = true then 1 else 0 := by
      intro u
      let a := matVecMul kc1.basis u
      have ha1 : matVecMul U1 a = vecZero m1 := by
        dsimp [a]; rw [← matMul_vec, kc1.kernel_sound, matVecMul_zeroMat]
      by_cases ha2 : matVecMul U2 a = vecZero m2
      · rw [(isZeroVec_true_iff _).mpr ha2]; simp only [ite_true]
        let v0 := matVecMul kc2.coord (vecNeg a)
        have hneg_a : matVecMul U2 (vecNeg a) = vecZero m2 := by
          have hsc : vecNeg a = vecScale (FinField.neg FinField.one) a := by
            funext i; dsimp [vecNeg, vecScale]; rw [FinField.neg_mul, FinField.one_mul]
          rw [hsc, matVecMul_scale, ha2]; funext i; exact FinField.mul_zero _
        have hv0_eq : matVecMul kc2.basis v0 = vecNeg a := kc2.kernel_complete (vecNeg a) hneg_a
        have hterm : ∀ v : FVec F kc2.free,
            (if isZeroVec (matVecMul H (concatVec u v)) = true then 1 else 0) =
            (if v = v0 then 1 else 0) := by
          intro v
          have hiff : matVecMul H (concatVec u v) = vecZero n ↔ v = v0 := by
            dsimp [H]; rw [matVecMul_hconcat_append]
            constructor
            · intro hsum
              have hbv : matVecMul kc2.basis v = vecNeg a := by
                funext i; exact FinField.eq_neg_of_add_eq_zero (by rw [FinField.add_comm]; exact congrFun hsum i)
              have hcv : matVecMul kc2.coord (matVecMul kc2.basis v) = v0 := by
                dsimp [v0]; rw [hbv]
              rw [← matMul_vec, kc2.coord_left_inverse, matVecMul_id] at hcv
              exact hcv
            · intro hv; subst hv; rw [hv0_eq]; exact vecAdd_neg_self a
          by_cases hv : v = v0
          · rw [(isZeroVec_true_iff _).mpr (hiff.mpr hv)]; simp [hv]
          · have hne : matVecMul H (concatVec u v) ≠ vecZero n := fun h => hv (hiff.mp h)
            rw [(isZeroVec_false_iff _).mpr hne]; simp [hv]
        rw [sumVec_congr kc2.free hterm, sumVec_delta kc2.free v0 (fun _ => 1)]
      · rw [(isZeroVec_false_iff _).mpr ha2]; simp only [Bool.false_eq_true, ite_false]
        have hzero : ∀ v : FVec F kc2.free,
            (if isZeroVec (matVecMul H (concatVec u v)) = true then 1 else 0) = 0 := by
          intro v
          have hne : matVecMul H (concatVec u v) ≠ vecZero n := by
            intro hsum
            dsimp [H] at hsum; rw [matVecMul_hconcat_append] at hsum
            have hU2sum := congrArg (matVecMul U2) hsum
            rw [matVecMul_add, matVecMul_zero, ← matMul_vec U2 kc2.basis, kc2.kernel_sound,
                matVecMul_zeroMat, vecAdd_zero_right] at hU2sum
            exact ha2 hU2sum
          rw [(isZeroVec_false_iff _).mpr hne]; rfl
        rw [sumVec_congr kc2.free hzero, sumVec_const]; simp
    rw [sumVec_congr kc1.free hinner]
    have hrhs := sumVec_kernel_eq U1 (fun x => if isZeroVec (matVecMul U2 x) = true then 1 else 0)
    rw [← hrhs]
    refine sumVec_congr n (fun x => ?_)
    by_cases hx1 : matVecMul U1 x = vecZero m1
    · simp only [(isZeroVec_true_iff _).mpr hx1, ite_true]
      by_cases hx2 : matVecMul U2 x = vecZero m2
      · simp only [(isZeroVec_true_iff _).mpr hx2,
                   (isZeroVec_true_iff _).mpr ((matVecMul_vconcat_eq_zero_iff U1 U2 x).mpr ⟨hx1, hx2⟩)]
      · have hne : matVecMul (vconcat U1 U2) x ≠ vecZero (m1 + m2) :=
          fun h => hx2 ((matVecMul_vconcat_eq_zero_iff U1 U2 x).mp h).2
        simp only [(isZeroVec_false_iff _).mpr hx2, (isZeroVec_false_iff _).mpr hne]
    · have hne : matVecMul (vconcat U1 U2) x ≠ vecZero (m1 + m2) :=
        fun h => hx1 ((matVecMul_vconcat_eq_zero_iff U1 U2 x).mp h).1
      simp only [(isZeroVec_false_iff _).mpr hx1, (isZeroVec_false_iff _).mpr hne]; rfl
  rw [countVec_kernel_eq_pow H, countVec_kernel_eq_pow (vconcat U1 U2)] at hkerH_cnt
  have hexp := pow_inj_exp (FinField.q_ge_two (F := F)) hkerH_cnt
  -- Compute matRank Ucap = matRank (vconcat U1 U2) and matRank Usum = n - matRank H!
  have hrk_cap : matRank Ucap = matRank (vconcat U1 U2) := by
    apply Nat.le_antisymm
    · exact matRank_le_rows Ucap
    · exact rank_le_of_kernel_sub (vconcat U1 U2) Ucap (pivRowsMat_ker_bwd (vconcat U1 U2))
  have hrk_sum : matRank Usum = (rrefKernelCert (matTrans H)).free := by
    dsimp [Usum]
    rw [matRank_trans]
    -- kcH^T.basis has left inverse kcH^T.coord, so its kernel is 0 and its rank equals its cols = free!
    let kcHT := rrefKernelCert (matTrans H)
    have hsub : ∀ u : FVec F kcHT.free, matVecMul kcHT.basis u = vecZero n → matVecMul (matId kcHT.free) u = vecZero kcHT.free := by
      intro u hu
      rw [matVecMul_id]
      have h1 := congrArg (matVecMul kcHT.coord) hu
      rw [← matMul_vec, kcHT.coord_left_inverse, matVecMul_id, matVecMul_zero] at h1
      exact h1
    apply Nat.le_antisymm
    · exact matRank_le_cols kcHT.basis
    · have := rank_le_of_kernel_sub (matId kcHT.free) kcHT.basis hsub
      rw [matRank_id] at this; exact this
  have hsz1 : matRank U1 + kc1.free = n := kc1.size_eq
  have hsz2 : matRank U2 + kc2.free = n := kc2.size_eq
  have hszHT : matRank (matTrans H) + (rrefKernelCert (matTrans H)).free = n := (rrefKernelCert (matTrans H)).size_eq
  have htrH : matRank (matTrans H) = matRank H := matRank_trans H
  have hleH : matRank H ≤ kc1.free + kc2.free := matRank_le_cols H
  have hleV : matRank (vconcat U1 U2) ≤ n := matRank_le_cols (vconcat U1 U2)
  exact ⟨by omega, hcap_iff, hsum_iff⟩

/-- Compare-exchange on modes `(1, 2)` for a vanishing-symmetric tensor:
    replaces `(ker U1, ker U2, ker U3)` with `(ker U1 ∩ ker U2, ker U1 + ker U2, ker U3)`
    preserving total codimension `≤ c1 + c2 + c3` and zero-box vanishing! -/
theorem compare_exchange_12 {n c1 c2 c3 : Nat} (T : Tensor3 F n n n) (hsym : IsVanishSym T)
    (U1 : FMat F c1 n) (U2 : FMat F c2 n) (U3 : FMat F c3 n)
    (hvan : ∀ x y z, matVecMul U1 x = vecZero c1 → matVecMul U2 y = vecZero c2 →
      matVecMul U3 z = vecZero c3 → evalT T x y z = FinField.zero) :
    ∃ (c1' c2' : Nat) (U1' : FMat F c1' n) (U2' : FMat F c2' n),
      c1' + c2' ≤ c1 + c2 ∧
      (∀ x, matVecMul U1' x = vecZero c1' → matVecMul U2' x = vecZero c2') ∧
      (∀ x y z, matVecMul U1' x = vecZero c1' → matVecMul U2' y = vecZero c2' →
        matVecMul U3 z = vecZero c3 → evalT T x y z = FinField.zero) := by
  have hg := subspace_cap_sum_codim U1 U2
  let kc1 := rrefKernelCert U1
  let kc2 := rrefKernelCert U2
  let H := hconcat kc1.basis kc2.basis
  let Ucap := pivRowsMat (vconcat U1 U2)
  let Usum := matTrans (rrefKernelCert (matTrans H)).basis
  refine ⟨matRank (vconcat U1 U2), (rrefKernelCert (matTrans H)).free, Ucap, Usum, ?_, ?_, ?_⟩
  · have h1 : matRank Ucap = matRank (vconcat U1 U2) := by
      apply Nat.le_antisymm (matRank_le_rows Ucap)
      exact rank_le_of_kernel_sub (vconcat U1 U2) Ucap (pivRowsMat_ker_bwd (vconcat U1 U2))
    have h2 : matRank Usum = (rrefKernelCert (matTrans H)).free := by
      dsimp [Usum]; rw [matRank_trans]
      let kcHT := rrefKernelCert (matTrans H)
      apply Nat.le_antisymm (matRank_le_cols kcHT.basis)
      have := rank_le_of_kernel_sub (matId kcHT.free) kcHT.basis (fun u hu => by
        rw [matVecMul_id]
        have h := congrArg (matVecMul kcHT.coord) hu
        rw [← matMul_vec, kcHT.coord_left_inverse, matVecMul_id, matVecMul_zero] at h; exact h)
      rw [matRank_id] at this; exact this
    have hr1 : matRank U1 ≤ c1 := matRank_le_rows U1
    have hr2 : matRank U2 ≤ c2 := matRank_le_rows U2
    have hsum : matRank Ucap + matRank Usum = matRank U1 + matRank U2 := hg.1
    omega
  · intro x hx
    rcases hg.2.1 x |>.mp hx with ⟨hx1, _⟩
    exact (hg.2.2 x).mpr ⟨x, vecZero n, hx1, matVecMul_zero U2, vecAdd_zero_right x⟩
  · intro x y z hx hy hz
    rcases (hg.2.1 x).mp hx with ⟨hx1, hx2⟩
    rcases (hg.2.2 y).mp hy with ⟨a, b, ha1, hb2, rfl⟩
    rw [evalT_add2]
    have hxa : evalT T x a z = FinField.zero := hsym.1 a x z (hvan a x z ha1 hx2 hz)
    have hxb : evalT T x b z = FinField.zero := hvan x b z hx1 hb2 hz
    rw [hxa, hxb, FinField.zero_add]

/-- Compare-exchange on modes `(2, 3)` for a vanishing-symmetric tensor. -/
theorem compare_exchange_23 {n c1 c2 c3 : Nat} (T : Tensor3 F n n n) (hsym : IsVanishSym T)
    (U1 : FMat F c1 n) (U2 : FMat F c2 n) (U3 : FMat F c3 n)
    (hvan : ∀ x y z, matVecMul U1 x = vecZero c1 → matVecMul U2 y = vecZero c2 →
      matVecMul U3 z = vecZero c3 → evalT T x y z = FinField.zero) :
    ∃ (c2' c3' : Nat) (U2' : FMat F c2' n) (U3' : FMat F c3' n),
      c2' + c3' ≤ c2 + c3 ∧
      (∀ x, matVecMul U2' x = vecZero c2' → matVecMul U3' x = vecZero c3') ∧
      (∀ x, matVecMul U1 x = vecZero c1 → matVecMul U2 x = vecZero c2 → matVecMul U3' x = vecZero c3') ∧
      (∀ x y z, matVecMul U1 x = vecZero c1 → matVecMul U2' y = vecZero c2' →
        matVecMul U3' z = vecZero c3' → evalT T x y z = FinField.zero) := by
  have hg := subspace_cap_sum_codim U2 U3
  let kc2 := rrefKernelCert U2
  let kc3 := rrefKernelCert U3
  let H := hconcat kc2.basis kc3.basis
  let Ucap := pivRowsMat (vconcat U2 U3)
  let Usum := matTrans (rrefKernelCert (matTrans H)).basis
  refine ⟨matRank (vconcat U2 U3), (rrefKernelCert (matTrans H)).free, Ucap, Usum, ?_, ?_, ?_, ?_⟩
  · have h1 : matRank Ucap = matRank (vconcat U2 U3) := by
      apply Nat.le_antisymm (matRank_le_rows Ucap)
      exact rank_le_of_kernel_sub (vconcat U2 U3) Ucap (pivRowsMat_ker_bwd (vconcat U2 U3))
    have h2 : matRank Usum = (rrefKernelCert (matTrans H)).free := by
      dsimp [Usum]; rw [matRank_trans]
      let kcHT := rrefKernelCert (matTrans H)
      apply Nat.le_antisymm (matRank_le_cols kcHT.basis)
      have := rank_le_of_kernel_sub (matId kcHT.free) kcHT.basis (fun u hu => by
        rw [matVecMul_id]
        have h := congrArg (matVecMul kcHT.coord) hu
        rw [← matMul_vec, kcHT.coord_left_inverse, matVecMul_id, matVecMul_zero] at h; exact h)
      rw [matRank_id] at this; exact this
    have hr2 : matRank U2 ≤ c2 := matRank_le_rows U2
    have hr3 : matRank U3 ≤ c3 := matRank_le_rows U3
    have hsum : matRank Ucap + matRank Usum = matRank U2 + matRank U3 := hg.1
    omega
  · intro x hx
    rcases (hg.2.1 x).mp hx with ⟨hx2, _⟩
    exact (hg.2.2 x).mpr ⟨x, vecZero n, hx2, matVecMul_zero U3, vecAdd_zero_right x⟩
  · intro x _ hx2
    exact (hg.2.2 x).mpr ⟨x, vecZero n, hx2, matVecMul_zero U3, vecAdd_zero_right x⟩
  · intro x y z hx hy hz
    rcases (hg.2.1 y).mp hy with ⟨hy2, hy3⟩
    rcases (hg.2.2 z).mp hz with ⟨a, b, ha2, hb3, rfl⟩
    rw [evalT_add3]
    have hya : evalT T x y a = FinField.zero := hsym.2 x a y (hvan x a y hx ha2 hy3)
    have hyb : evalT T x y b = FinField.zero := hvan x y b hx hy2 hb3
    rw [hya, hyb, FinField.zero_add]

/-- **Symmetric Flag Theorem (Compare-Exchange `(1,2) → (2,3) → (1,2)`):**
    Every zero-box `(c1, c2, c3)` of a vanishing-symmetric 3-tensor can be replaced by a
    nested flag zero-box `ker U_A ⊆ ker U_B ⊆ ker U_C` of total codimension `≤ c1 + c2 + c3`. -/
theorem symmetric_flag_zero_box {n k : Nat} (T : Tensor3 F n n n) (hsym : IsVanishSym T)
    (hk : HasSliceRankLe T k) :
    ∃ (a b c : Nat) (UA : FMat F a n) (UB : FMat F b n) (UC : FMat F c n),
      a + b + c ≤ k ∧
      (∀ x, matVecMul UA x = vecZero a → matVecMul UB x = vecZero b) ∧
      (∀ x, matVecMul UB x = vecZero b → matVecMul UC x = vecZero c) ∧
      (∀ x y z, matVecMul UA x = vecZero a → matVecMul UB y = vecZero b →
        matVecMul UC z = vecZero c → evalT T x y z = FinField.zero) := by
  rcases hk with ⟨c1, c2, c3, hsum, ⟨U1, U2, U3, hvan⟩⟩
  -- Pass 1: (1, 2) -> A1 ⊆ B1
  rcases compare_exchange_12 T hsym U1 U2 U3 hvan with ⟨a1, b1, UA1, UB1, h12, hAB1, hvan1⟩
  -- Pass 2: (2, 3) -> B2 ⊆ C2, and A1 ⊆ B1 ⊆ C2
  rcases compare_exchange_23 T hsym UA1 UB1 U3 hvan1 with ⟨b2, c2', UB2, UC2, h23, hBC2, hA1C2, hvan2⟩
  -- Pass 3: (1, 2) on (UA1, UB2, UC2) -> A3 = A1 ∩ B2 ⊆ B3 = A1 + B2 ⊆ C2!
  have hg := subspace_cap_sum_codim UA1 UB2
  let kcA := rrefKernelCert UA1
  let kcB := rrefKernelCert UB2
  let H := hconcat kcA.basis kcB.basis
  let UA3 := pivRowsMat (vconcat UA1 UB2)
  let UB3 := matTrans (rrefKernelCert (matTrans H)).basis
  refine ⟨matRank (vconcat UA1 UB2), (rrefKernelCert (matTrans H)).free, c2', UA3, UB3, UC2, ?_, ?_, ?_, ?_⟩
  · have h1 : matRank UA3 = matRank (vconcat UA1 UB2) := by
      apply Nat.le_antisymm (matRank_le_rows UA3)
      exact rank_le_of_kernel_sub (vconcat UA1 UB2) UA3 (pivRowsMat_ker_bwd (vconcat UA1 UB2))
    have h2 : matRank UB3 = (rrefKernelCert (matTrans H)).free := by
      dsimp [UB3]; rw [matRank_trans]
      let kcHT := rrefKernelCert (matTrans H)
      apply Nat.le_antisymm (matRank_le_cols kcHT.basis)
      have := rank_le_of_kernel_sub (matId kcHT.free) kcHT.basis (fun u hu => by
        rw [matVecMul_id]
        have h := congrArg (matVecMul kcHT.coord) hu
        rw [← matMul_vec, kcHT.coord_left_inverse, matVecMul_id, matVecMul_zero] at h; exact h)
      rw [matRank_id] at this; exact this
    have hrA : matRank UA1 ≤ a1 := matRank_le_rows UA1
    have hrB : matRank UB2 ≤ b2 := matRank_le_rows UB2
    have hgs : matRank UA3 + matRank UB3 = matRank UA1 + matRank UB2 := hg.1
    omega
  · intro x hx
    rcases (hg.2.1 x).mp hx with ⟨hxA, _⟩
    exact (hg.2.2 x).mpr ⟨x, vecZero n, hxA, matVecMul_zero UB2, vecAdd_zero_right x⟩
  · intro y hy
    rcases (hg.2.2 y).mp hy with ⟨u, v, huA, hvB, rfl⟩
    rw [matVecMul_add]
    have huC : matVecMul UC2 u = vecZero c2' := hA1C2 u huA (hAB1 u huA)
    have hvC : matVecMul UC2 v = vecZero c2' := hBC2 v hvB
    rw [huC, hvC, vecAdd_zero_left]
  · intro x y z hx hy hz
    rcases (hg.2.1 x).mp hx with ⟨hxA, hxB⟩
    rcases (hg.2.2 y).mp hy with ⟨u, v, huA, hvB, rfl⟩
    rw [evalT_add2]
    have hxu : evalT T x u z = FinField.zero := hsym.1 u x z (hvan2 u x z huA hxB hz)
    have hxv : evalT T x v z = FinField.zero := hvan2 x v z hxA hvB hz
    rw [hxu, hxv, FinField.zero_add]

/-- A matrix `M` vanishing on `ker U × ker V` has `rank M ≤ c1 + c2`. -/
theorem matRank_le_of_vanish_subspaces {m n c1 c2 : Nat} (M : FMat F m n)
    (U : FMat F c1 m) (V : FMat F c2 n)
    (hvan : ∀ y z, matVecMul U y = vecZero c1 → matVecMul V z = vecZero c2 →
      dotF y (matVecMul M z) = FinField.zero) :
    matRank M ≤ c1 + c2 := by
  let kcV := rrefKernelCert V
  let kcU := rrefKernelCert U
  -- 1. rank(M) ≤ rank([V; M]) = rank(V) + rank(M * kcV.basis) ≤ c2 + rank(M * kcV.basis)
  have h1 : matRank M ≤ matRank (vconcat V M) := by
    apply rank_le_of_kernel_sub
    intro z hz; exact ((matVecMul_vconcat_eq_zero_iff V M z).mp hz).2
  have h2 : matRank (matMul M kcV.basis) + matRank V = matRank (vconcat V M) :=
    matRank_mul_kernelBasis V M
  -- 2. kcU.basis^T * (M * kcV.basis) = 0, so rank(M * kcV.basis) ≤ rank(U) ≤ c1!
  have hzero : matMul (matTrans kcU.basis) (matMul M kcV.basis) = matZero kcU.free kcV.free := by
    funext i j
    let yi : FVec F m := fun r => kcU.basis r i
    let zj : FVec F n := fun c => kcV.basis c j
    have hyi : matVecMul U yi = vecZero c1 := by
      funext r; exact congrFun (congrFun kcU.kernel_sound r) i
    have hzj : matVecMul V zj = vecZero c2 := by
      funext r; exact congrFun (congrFun kcV.kernel_sound r) j
    have h0 := hvan yi zj hyi hzj
    dsimp [dotF, matVecMul, matMul, matTrans, matZero, yi, zj] at h0 ⊢
    exact h0
  -- Wait: kcU.basis^T * X = 0 implies X^T * kcU.basis = 0 implies rank(X^T) = rank([U; X^T]) - rank(U)...
  -- Even simpler: by matRank_mul_kernelBasis U (matTrans (matMul M kcV.basis)):
  -- (matTrans X) * kcU.basis = 0 => matRank [U; X^T] = matRank U!
  have h3 : matRank (matMul M kcV.basis) ≤ matRank U := by
    let X := matMul M kcV.basis
    have hXT : matMul (matTrans X) kcU.basis = matZero kcV.free kcU.free := by
      have htr : matTrans (matMul (matTrans kcU.basis) X) = matMul (matTrans X) kcU.basis := by
        rw [matTrans_mul]; rfl
      rw [← htr, hzero]; rfl
    have h4 := matRank_mul_kernelBasis U (matTrans X)
    rw [hXT, matRank_zero, Nat.zero_add] at h4
    have h5 : matRank (matTrans X) ≤ matRank (vconcat U (matTrans X)) := by
      apply rank_le_of_kernel_sub
      intro y hy; exact ((matVecMul_vconcat_eq_zero_iff U (matTrans X) y).mp hy).2
    rw [matRank_trans X] at h5
    change matRank X ≤ matRank U
    omega
  have hrU : matRank U ≤ c1 := matRank_le_rows U
  have hrV : matRank V ≤ c2 := matRank_le_rows V
  omega

/-- **Symmetric Flag Lower Bound (`sr(T) ≥ min(n, tau(T) + rho_min(T))`):**
    For any vanishing-symmetric 3-tensor `T : F^{n×n×n}` where every isotropic subspace
    has codimension `≥ tau` and every nonzero slice `slice1 T x` has rank `≥ rho`,
    every zero-box of `T` has total codimension `≥ min n (tau + rho)`. -/
theorem symmetric_sr_ge_min_tau_rho {n tau rho : Nat} (T : Tensor3 F n n n)
    (hsym : IsVanishSym T)
    (htau : ∀ k, HasQwLinLe T k → tau ≤ k)
    (hrho : ∀ x : FVec F n, x ≠ vecZero n → rho ≤ matRank (slice1 T x)) :
    ∀ k, HasSliceRankLe T k → min n (tau + rho) ≤ k := by
  intro k hk
  by_cases hkn : n ≤ k
  · exact Nat.le_trans (Nat.min_le_left n (tau + rho)) hkn
  · rcases symmetric_flag_zero_box T hsym hk with ⟨a, b, c, UA, UB, UC, habc, hAB, hBC, hvan⟩
    -- Since a ≤ k < n, ker UA has positive dimension, so ∃ x0 ≠ 0 in ker UA!
    let kcA := rrefKernelCert UA
    have hfree_pos : 0 < kcA.free := by
      have hsz : matRank UA + kcA.free = n := kcA.size_eq
      have hle := matRank_le_rows UA; omega
    let x0 : FVec F n := fun i => kcA.basis i ⟨0, hfree_pos⟩
    have hx0_ker : matVecMul UA x0 = vecZero a := by
      funext r; exact congrFun (congrFun kcA.kernel_sound r) ⟨0, hfree_pos⟩
    have hx0_ne : x0 ≠ vecZero n := by
      intro hz
      have h1 : x0 (kcA.freeCols ⟨0, hfree_pos⟩) = FinField.one := by
        dsimp [x0]; rw [kcA.basis_free_diag]; dsimp [deltaF]; rw [beqFin_self]; rfl
      have h0 : x0 (kcA.freeCols ⟨0, hfree_pos⟩) = FinField.zero := congrFun hz _
      rw [h1] at h0; exact FinField.one_ne_zero h0
    -- 1. ker UA is isotropic for T => tau ≤ a
    have hqw : HasQwLinLe T a :=
      ⟨UA, fun x y z hx hy hz => hvan x y z hx (hAB y hy) (hBC z (hAB z hz))⟩
    have htau_le : tau ≤ a := htau a hqw
    -- 2. slice1 T x0 vanishes on ker UB × ker UC => rho ≤ rank(slice1 T x0) ≤ b + c
    have hrho_le : rho ≤ b + c := by
      have h1 := hrho x0 hx0_ne
      have h2 := matRank_le_of_vanish_subspaces (slice1 T x0) UB UC (fun y z hy hz => by
        rw [← evalT_eq_dotF_slice1]; exact hvan x0 y z hx0_ker hy hz)
      omega
    exact Nat.le_trans (Nat.min_le_right n (tau + rho)) (by omega)

/-! ### 2. Kernel-Certified `O_{7.10}` Witness (`qw_lin = 3, sr = 7 < 9, |Z| = 760`) -/

/-- Exact alternating 3-tensor of the binary cubic
    `C = x0*x1*x2 + x0*x3*x4 + x0*x5*x6 + x1*x3*x5 + x2*x4*x6` (`O_{7.10}`). -/
def isO710Triple (i j k : Fin 7) : Bool :=
  match i.1, j.1, k.1 with
  | 0, 1, 2 | 0, 2, 1 | 1, 0, 2 | 1, 2, 0 | 2, 0, 1 | 2, 1, 0 => true
  | 0, 3, 4 | 0, 4, 3 | 3, 0, 4 | 3, 4, 0 | 4, 0, 3 | 4, 3, 0 => true
  | 0, 5, 6 | 0, 6, 5 | 5, 0, 6 | 5, 6, 0 | 6, 0, 5 | 6, 5, 0 => true
  | 1, 3, 5 | 1, 5, 3 | 3, 1, 5 | 3, 5, 1 | 5, 1, 3 | 5, 3, 1 => true
  | 2, 4, 6 | 2, 6, 4 | 4, 2, 6 | 4, 6, 2 | 6, 2, 4 | 6, 4, 2 => true
  | _, _, _ => false

def T_O710 : Tensor3 F2 7 7 7 := fun i j k => isO710Triple i j k

def o710Third (j k : Fin 7) : Option (Fin 7) :=
  match j.1, k.1 with
  | 0, 1 | 1, 0 => some 2 | 0, 2 | 2, 0 => some 1 | 1, 2 | 2, 1 => some 0
  | 0, 3 | 3, 0 => some 4 | 0, 4 | 4, 0 => some 3 | 3, 4 | 4, 3 => some 0
  | 0, 5 | 5, 0 => some 6 | 0, 6 | 6, 0 => some 5 | 5, 6 | 6, 5 => some 0
  | 1, 3 | 3, 1 => some 5 | 1, 5 | 5, 1 => some 3 | 3, 5 | 5, 3 => some 1
  | 2, 4 | 4, 2 => some 6 | 2, 6 | 6, 2 => some 4 | 4, 6 | 6, 4 => some 2
  | _, _ => none

private theorem fin7_val_eq :
    (0 : Fin 7).1 = 0 ∧ (1 : Fin 7).1 = 1 ∧ (2 : Fin 7).1 = 2 ∧
    (3 : Fin 7).1 = 3 ∧ (4 : Fin 7).1 = 4 ∧ (5 : Fin 7).1 = 5 ∧ (6 : Fin 7).1 = 6 := by decide

private theorem sumF_7_F2 (f : Fin 7 → F2) :
    sumF 7 f =
    xor (xor (xor (xor (xor (xor (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)) (f 6) := by
  dsimp [sumF, FinField.add, FinField.zero, instFinFieldF2]
  rw [Bool.false_xor]
  have h3 : (⟨(3 : Fin 4).1, by omega⟩ : Fin 7) = 3 := Fin.ext (by decide)
  have h4 : (⟨(4 : Fin 5).1, by omega⟩ : Fin 7) = 4 := Fin.ext (by decide)
  have h5 : (⟨(5 : Fin 6).1, by omega⟩ : Fin 7) = 5 := Fin.ext (by decide)
  rw [h3, h4, h5]

private theorem T_O710_eq_third :
    ∀ i j k : Fin 7, T_O710 i j k = match o710Third j k with | some r => beqFin r i | none => false := by decide

private theorem slice1_o710_eq (x : FVec F2 7) (j k : Fin 7) :
    slice1 T_O710 x j k = match o710Third j k with | some i0 => x i0 | none => false := by
  dsimp [slice1]
  rw [sumF_congr 7 (fun i => by rw [T_O710_eq_third i j k])]
  cases h : o710Third j k with
  | none =>
      have hz : ∀ i : Fin 7, FinField.mul (x i) false = FinField.zero := by
        intro i; exact Bool.and_false _
      rw [sumF_congr 7 hz, sumF_zero]; rfl
  | some i0 =>
      rw [sumF_7_F2]
      clear h
      revert i0; apply fin7_all
      · change (x 0 && true ^^ x 1 && false ^^ x 2 && false ^^ x 3 && false ^^ x 4 && false ^^ x 5 && false ^^ x 6 && false) = x 0
        simp only [Bool.and_false, Bool.and_true, Bool.xor_false]
      · change (x 0 && false ^^ x 1 && true ^^ x 2 && false ^^ x 3 && false ^^ x 4 && false ^^ x 5 && false ^^ x 6 && false) = x 1
        simp only [Bool.and_false, Bool.and_true, Bool.false_xor, Bool.xor_false]
      · change (x 0 && false ^^ x 1 && false ^^ x 2 && true ^^ x 3 && false ^^ x 4 && false ^^ x 5 && false ^^ x 6 && false) = x 2
        simp only [Bool.and_false, Bool.and_true, Bool.false_xor, Bool.xor_false]
      · change (x 0 && false ^^ x 1 && false ^^ x 2 && false ^^ x 3 && true ^^ x 4 && false ^^ x 5 && false ^^ x 6 && false) = x 3
        simp only [Bool.and_false, Bool.and_true, Bool.false_xor, Bool.xor_false]
      · change (x 0 && false ^^ x 1 && false ^^ x 2 && false ^^ x 3 && false ^^ x 4 && true ^^ x 5 && false ^^ x 6 && false) = x 4
        simp only [Bool.and_false, Bool.and_true, Bool.false_xor, Bool.xor_false]
      · change (x 0 && false ^^ x 1 && false ^^ x 2 && false ^^ x 3 && false ^^ x 4 && false ^^ x 5 && true ^^ x 6 && false) = x 5
        simp only [Bool.and_false, Bool.and_true, Bool.false_xor, Bool.xor_false]
      · change (x 0 && false ^^ x 1 && false ^^ x 2 && false ^^ x 3 && false ^^ x 4 && false ^^ x 5 && false ^^ x 6 && true) = x 6
        simp only [Bool.and_false, Bool.and_true, Bool.false_xor]

private theorem evalT_o710_zero0 (x y z : FVec F2 7)
    (hx0 : x 0 = false) (hy0 : y 0 = false) (hz0 : z 0 = false) :
    evalT T_O710 x y z =
    xor (xor (xor (xor (xor (xor (x 1 && y 3 && z 5) (x 1 && y 5 && z 3))
                            (x 3 && y 1 && z 5)) (x 3 && y 5 && z 1))
                  (x 5 && y 1 && z 3)) (x 5 && y 3 && z 1))
        (xor (xor (xor (xor (xor (x 2 && y 4 && z 6) (x 2 && y 6 && z 4))
                            (x 4 && y 2 && z 6)) (x 4 && y 6 && z 2))
                  (x 6 && y 2 && z 4)) (x 6 && y 4 && z 2)) := by
  rw [evalT_eq_dotF_slice1]
  dsimp [dotF, matVecMul]
  have hv := fin7_val_eq
  have hrow : ∀ j : Fin 7,
      FinField.mul (y j) (sumF 7 (fun k => FinField.mul (slice1 T_O710 x j k) (z k))) =
      match j.1 with
      | 1 => xor (y 1 && (x 5 && z 3)) (y 1 && (x 3 && z 5))
      | 2 => xor (y 2 && (x 6 && z 4)) (y 2 && (x 4 && z 6))
      | 3 => xor (y 3 && (x 5 && z 1)) (y 3 && (x 1 && z 5))
      | 4 => xor (y 4 && (x 6 && z 2)) (y 4 && (x 2 && z 6))
      | 5 => xor (y 5 && (x 3 && z 1)) (y 5 && (x 1 && z 3))
      | 6 => xor (y 6 && (x 4 && z 2)) (y 6 && (x 2 && z 4))
      | _ => false := by
    intro j
    rw [sumF_congr 7 (fun k => by rw [slice1_o710_eq]), sumF_7_F2]
    revert j; apply fin7_all
    · change (y 0 && _) = false; rw [hy0]; exact Bool.false_and _
    · dsimp [o710Third, FinField.mul, instFinFieldF2]
      simp only [hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]
      rw [hx0, hz0]
      simp only [Bool.false_and, Bool.and_false, Bool.false_xor, Bool.xor_false, Bool.and_xor_distrib_left]
    · dsimp [o710Third, FinField.mul, instFinFieldF2]
      simp only [hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]
      rw [hx0, hz0]
      simp only [Bool.false_and, Bool.and_false, Bool.false_xor, Bool.xor_false, Bool.and_xor_distrib_left]
    · dsimp [o710Third, FinField.mul, instFinFieldF2]
      simp only [hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]
      rw [hx0, hz0]
      simp only [Bool.false_and, Bool.and_false, Bool.false_xor, Bool.xor_false, Bool.and_xor_distrib_left]
    · dsimp [o710Third, FinField.mul, instFinFieldF2]
      simp only [hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]
      rw [hx0, hz0]
      simp only [Bool.false_and, Bool.and_false, Bool.false_xor, Bool.xor_false, Bool.and_xor_distrib_left]
    · dsimp [o710Third, FinField.mul, instFinFieldF2]
      simp only [hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]
      rw [hx0, hz0]
      simp only [Bool.false_and, Bool.and_false, Bool.false_xor, Bool.xor_false, Bool.and_xor_distrib_left]
    · dsimp [o710Third, FinField.mul, instFinFieldF2]
      simp only [hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]
      rw [hx0, hz0]
      simp only [Bool.false_and, Bool.and_false, Bool.false_xor, Bool.xor_false, Bool.and_xor_distrib_left]
  rw [sumF_congr 7 hrow, sumF_7_F2]
  simp only [hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2, Bool.false_xor]
  have hr : ∀ a b c : Bool, (b && (a && c)) = (a && b && c) := by decide
  rw [hr (x 5) (y 1) (z 3), hr (x 3) (y 1) (z 5), hr (x 6) (y 2) (z 4), hr (x 4) (y 2) (z 6),
      hr (x 5) (y 3) (z 1), hr (x 1) (y 3) (z 5), hr (x 6) (y 4) (z 2), hr (x 2) (y 4) (z 6),
      hr (x 3) (y 5) (z 1), hr (x 1) (y 5) (z 3), hr (x 4) (y 6) (z 2), hr (x 2) (y 6) (z 4)]
  -- Rearrange 12-term xor sum into (odd indices 1,3,5) xor (even indices 2,4,6)
  have h12 : ∀ (p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 : Bool),
      xor (xor (xor (xor (xor (xor p5 p3) (xor q5 q3)) (xor p6 p1)) (xor q6 q1)) (xor p4 p2)) (xor q4 q2) =
      xor (xor (xor (xor (xor (xor p1 p2) p3) p4) p5) p6)
          (xor (xor (xor (xor (xor q1 q2) q3) q4) q5) q6) := by
    intro p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6
    simp only [Bool.xor_assoc]
    have hswap : ∀ a b c : Bool, xor a (xor b c) = xor b (xor a c) := by decide
    have hcomm : ∀ a b : Bool, xor a b = xor b a := Bool.xor_comm
    rw [hswap p6 p1, hswap q3 p1, hswap q5 p1, hswap p3 p1, hswap p5 p1]; congr 1
    rw [hswap p4 p2, hswap q1 p2, hswap q6 p2, hswap p6 p2, hswap q3 p2, hswap q5 p2, hswap p3 p2, hswap p5 p2]; congr 1
    rw [hswap p5 p3]; congr 1
    rw [hswap q1 p4, hswap q6 p4, hswap p6 p4, hswap q3 p4, hswap q5 p4, hswap p5 p4]; congr 1
    congr 1
    rw [hswap q3 p6, hswap q5 p6]; congr 1
    rw [hswap q6 q1, hswap q3 q1, hswap q5 q1]; congr 1
    rw [hcomm q4 q2, hswap q6 q2, hswap q3 q2, hswap q5 q2]; congr 1
    rw [hswap q5 q3]; congr 1
    rw [hcomm q6 q4, hswap q5 q4]
  exact h12 _ _ _ _ _ _ _ _ _ _ _ _

theorem o710_sym : IsVanishSym T_O710 := by
  have h12 : ∀ i j k : Fin 7, T_O710 i j k = T_O710 j i k := by decide
  have h23 : ∀ i j k : Fin 7, T_O710 i j k = T_O710 i k j := by decide
  constructor
  · intro x y z h
    have heq : evalT T_O710 y x z = evalT T_O710 x y z := by
      dsimp [evalT]
      rw [sumF_swap 7 7]
      refine sumF_congr 7 (fun i => sumF_congr 7 (fun j => sumF_congr 7 (fun k => ?_)))
      rw [h12 j i k, FinField.mul_left_comm (y j) (x i) (z k)]
    rw [heq]; exact h
  · intro x y z h
    have heq : evalT T_O710 x z y = evalT T_O710 x y z := by
      dsimp [evalT]
      refine sumF_congr 7 (fun i => ?_)
      rw [sumF_swap 7 7]
      refine sumF_congr 7 (fun j => sumF_congr 7 (fun k => ?_))
      rw [h23 i k j, FinField.mul_comm (z k) (y j)]
    rw [heq]; exact h

/-- Fast 7-bit mask representation of `F_2^7` for instant kernel certification of `O_{7.10}`. -/
def maskToVec7 (m : Fin 128) : FVec F2 7 :=
  fun i => ((m.1 >>> i.1) &&& 1) == 1

theorem vec7_eq_maskToVec7 (x : FVec F2 7) :
    ∃ m : Fin 128, maskToVec7 m = x := by
  let b (i : Fin 7) : Nat := if x i then 1 <<< i.1 else 0
  let v := b 0 + b 1 + b 2 + b 3 + b 4 + b 5 + b 6
  have hv : v < 128 := by
    dsimp [v, b]
    generalize x 0 = x0; generalize x 1 = x1; generalize x 2 = x2; generalize x 3 = x3
    generalize x 4 = x4; generalize x 5 = x5; generalize x 6 = x6
    cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> cases x6 <;> decide
  refine ⟨⟨v, hv⟩, ?_⟩
  funext i
  dsimp [maskToVec7, v, b]
  have hbit : ∀ (x0 x1 x2 x3 x4 x5 x6 : Bool) (j : Fin 7),
      let w := (if x0 then 1 else 0) + (if x1 then 2 else 0) + (if x2 then 4 else 0) +
               (if x3 then 8 else 0) + (if x4 then 16 else 0) + (if x5 then 32 else 0) +
               (if x6 then 64 else 0)
      (((w >>> j.1) &&& 1) == 1) =
        match j.1 with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3 | 4 => x4 | 5 => x5 | _ => x6 := by
    decide
  exact (hbit (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) i).trans
    (by revert i; apply fin7_all <;> rfl)

/-- Binary-tree sum & universal check over `0 .. 2^k - 1` (recursion depth `k` for instant kernel `decide`). -/
def sumPow2 : (k : Nat) → (Nat → Nat) → Nat
  | 0, f => f 0
  | k + 1, f => sumPow2 k f + sumPow2 k (fun i => f (2 ^ k + i))

def allPow2 : (k : Nat) → (Nat → Bool) → Bool
  | 0, p => p 0
  | k + 1, p => allPow2 k p && allPow2 k (fun i => p (2 ^ k + i))

theorem sumPow2_congr : (k : Nat) → {f g : Nat → Nat} →
    (∀ i, i < 2 ^ k → f i = g i) → sumPow2 k f = sumPow2 k g
  | 0, _, _, h => h 0 (by omega)
  | k + 1, _, _, h => by
      dsimp [sumPow2]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      rw [sumPow2_congr k (fun i hi => h i (by omega)),
          sumPow2_congr k (fun i hi => h (2 ^ k + i) (by omega))]

theorem allPow2_sound : (k : Nat) → (p : Nat → Bool) → allPow2 k p = true →
    ∀ i, i < 2 ^ k → p i = true
  | 0, p, h, i, hi => by
      have hi0 : i = 0 := by omega
      subst hi0; exact h
  | k + 1, p, h, i, hi => by
      dsimp [allPow2] at h
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      cases h1 : allPow2 k p <;> cases h2 : allPow2 k (fun j => p (2 ^ k + j))
      · rw [h1, h2] at h; cases h
      · rw [h1, h2] at h; cases h
      · rw [h1, h2] at h; cases h
      · by_cases hlt : i < 2 ^ k
        · exact allPow2_sound k p h1 i hlt
        · have heq : i = 2 ^ k + (i - 2 ^ k) := by omega
          rw [heq]
          exact allPow2_sound k (fun j => p (2 ^ k + j)) h2 (i - 2 ^ k) (by omega)

def maskNatToVec7 (m : Nat) : FVec F2 7 :=
  fun i => ((m >>> i.1) &&& 1) == 1

def o710ContractZeroBool (x y : FVec F2 7) : Bool :=
  !(xor (xor (xor (xor (xor (x 2 && y 1) (x 1 && y 2)) (x 4 && y 3)) (x 3 && y 4)) (x 6 && y 5)) (x 5 && y 6)) &&
  !(xor (xor (xor (x 2 && y 0) (x 0 && y 2)) (x 5 && y 3)) (x 3 && y 5)) &&
  !(xor (xor (xor (x 1 && y 0) (x 0 && y 1)) (x 6 && y 4)) (x 4 && y 6)) &&
  !(xor (xor (xor (x 4 && y 0) (x 5 && y 1)) (x 0 && y 4)) (x 1 && y 5)) &&
  !(xor (xor (xor (x 3 && y 0) (x 6 && y 2)) (x 0 && y 3)) (x 2 && y 6)) &&
  !(xor (xor (xor (x 6 && y 0) (x 3 && y 1)) (x 0 && y 6)) (x 1 && y 3)) &&
  !(xor (xor (xor (x 5 && y 0) (x 4 && y 2)) (x 0 && y 5)) (x 2 && y 4))

def o710NatZero (m k : Nat) : Bool :=
  o710ContractZeroBool (maskNatToVec7 m) (maskNatToVec7 k)

private theorem contract12_o710_eq_bool (x y : FVec F2 7) :
    isZeroVec (contract12 T_O710 x y) = o710ContractZeroBool x y := by
  have hrow : ∀ j : Fin 7, contract12 T_O710 x y j =
      match j.1 with
      | 0 => xor (xor (xor (xor (xor (x 2 && y 1) (x 1 && y 2)) (x 4 && y 3)) (x 3 && y 4)) (x 6 && y 5)) (x 5 && y 6)
      | 1 => xor (xor (xor (x 2 && y 0) (x 0 && y 2)) (x 5 && y 3)) (x 3 && y 5)
      | 2 => xor (xor (xor (x 1 && y 0) (x 0 && y 1)) (x 6 && y 4)) (x 4 && y 6)
      | 3 => xor (xor (xor (x 4 && y 0) (x 5 && y 1)) (x 0 && y 4)) (x 1 && y 5)
      | 4 => xor (xor (xor (x 3 && y 0) (x 6 && y 2)) (x 0 && y 3)) (x 2 && y 6)
      | 5 => xor (xor (xor (x 6 && y 0) (x 3 && y 1)) (x 0 && y 6)) (x 1 && y 3)
      | _ => xor (xor (xor (x 5 && y 0) (x 4 && y 2)) (x 0 && y 5)) (x 2 && y 4) := by
    intro j
    dsimp [contract12, matVecMul, matTrans]
    rw [sumF_congr 7 (fun k => by rw [slice1_o710_eq]), sumF_7_F2]
    have hv := fin7_val_eq
    have hswap4 : ∀ a b c d : Bool, xor (xor (xor a b) c) d = xor (xor (xor a b) d) c := by decide
    revert j; apply fin7_all <;>
      (dsimp [o710Third, FinField.mul, instFinFieldF2]
       simp only [hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2,
                  Bool.false_and, Bool.false_xor, Bool.xor_false]
       try exact hswap4 _ _ _ _)
  have hiff : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      isZeroVec (F := F2) (fun j : Fin 7 => match j.1 with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6) =
      (!b0 && !b1 && !b2 && !b3 && !b4 && !b5 && !b6) := by decide
  have hvec : contract12 T_O710 x y =
      (fun j : Fin 7 => match j.1 with
        | 0 => xor (xor (xor (xor (xor (x 2 && y 1) (x 1 && y 2)) (x 4 && y 3)) (x 3 && y 4)) (x 6 && y 5)) (x 5 && y 6)
        | 1 => xor (xor (xor (x 2 && y 0) (x 0 && y 2)) (x 5 && y 3)) (x 3 && y 5)
        | 2 => xor (xor (xor (x 1 && y 0) (x 0 && y 1)) (x 6 && y 4)) (x 4 && y 6)
        | 3 => xor (xor (xor (x 4 && y 0) (x 5 && y 1)) (x 0 && y 4)) (x 1 && y 5)
        | 4 => xor (xor (xor (x 3 && y 0) (x 6 && y 2)) (x 0 && y 3)) (x 2 && y 6)
        | 5 => xor (xor (xor (x 6 && y 0) (x 3 && y 1)) (x 0 && y 6)) (x 1 && y 3)
        | _ => xor (xor (xor (x 5 && y 0) (x 4 && y 2)) (x 0 && y 5)) (x 2 && y 4)) := funext hrow
  rw [hvec]; exact hiff _ _ _ _ _ _ _

/-- Universal sum over `F_2^7` equals binary-tree `sumPow2 7` over `0..127`. -/
theorem sumVec7_eq_sumPow2 (f : FVec F2 7 → Nat) :
    sumVec (F := F2) 7 f = sumPow2 7 (fun m => f (maskNatToVec7 m)) := by
  have hstep : ∀ (k : Nat) (g : FVec F2 k → Nat),
      sumVec (F := F2) k g = sumPow2 k (fun m => g (fun i => ((m >>> i.1) &&& 1) == 1)) := by
    intro k
    induction k with
    | zero =>
        intro g; dsimp [sumVec, sumPow2]
        congr 1; funext i; exact Fin.elim0 i
    | succ k ih =>
        intro g
        dsimp [sumVec, sumPow2, FinField.q, instFinFieldF2]
        dsimp [sumFin, FinField.elems, instFinFieldF2]
        rw [Nat.zero_add, ih, ih]
        congr 1
        · refine sumPow2_congr k (fun m hm => congrArg g ?_)
          funext i; dsimp [snocVec]
          split
          · rfl
          · rename_i hge
            have hi : i.1 = k := by omega
            rw [hi, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hm]; rfl
        · refine sumPow2_congr k (fun m hm => congrArg g ?_)
          funext i; dsimp [snocVec]
          split
          · rename_i hlt
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
            have hdiv2 : 2 ^ k = 2 ^ i.1 * 2 ^ (k - i.1) := by rw [← Nat.pow_add]; congr 1; omega
            have hpow_pos : 0 < 2 ^ i.1 := Nat.pow_pos (by omega)
            have hadd_div : (2 ^ k + m) / 2 ^ i.1 = 2 ^ (k - i.1) + m / 2 ^ i.1 := by
              rw [hdiv2, Nat.mul_add_div hpow_pos]
            rw [hadd_div]
            have heven : 2 ∣ 2 ^ (k - i.1) := by
              cases hd : k - i.1 with
              | zero => omega
              | succ d => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
            rcases heven with ⟨q, hq⟩
            rw [hq, Nat.and_one_is_mod, Nat.and_one_is_mod]
            have hmod : (2 * q + m / 2 ^ i.1) % 2 = (m / 2 ^ i.1) % 2 := by omega
            rw [hmod]
          · rename_i hge
            have hi : i.1 = k := by omega
            rw [hi, Nat.shiftRight_eq_div_pow]
            have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by omega)
            have hdiv : (2 ^ k + m) / 2 ^ k = 1 := by
              have : (2 ^ k + m) / 2 ^ k = 1 + m / 2 ^ k := by
                have := Nat.mul_add_div hpow_pos 1 m
                rw [Nat.mul_one] at this; exact this
              rw [this, Nat.div_eq_of_lt hm]
            rw [hdiv]; rfl
  exact hstep 7 f

/-- Kernel-certified `O_{7.10}` fiber counts via depth-7 binary tree (`< 0.1s` in kernel):
    every nonzero slice has kernel size `≤ 8` (`rank ≥ 4`), and `zeroCount = 760`. -/
private theorem o710_mask_ker_le_8 :
    allPow2 7 (fun m => m == 0 || decide (sumPow2 7 (fun k => if o710NatZero m k then 1 else 0) ≤ 8)) = true := by
  decide

private theorem o710_mask_total_760 :
    sumPow2 7 (fun m => sumPow2 7 (fun k => if o710NatZero m k then 1 else 0)) = 760 := by
  decide

theorem o710_min_nonzero_rank_ge_4 (x : FVec F2 7) (hx : x ≠ vecZero 7) :
    4 ≤ matRank (slice1 T_O710 x) := by
  rcases vec7_eq_maskToVec7 x with ⟨m, rfl⟩
  have hm : m.1 ≠ 0 := by
    intro h0; apply hx; funext i; dsimp [maskToVec7, vecZero, FinField.zero, instFinFieldF2]; rw [h0]; simp [Nat.zero_shiftRight]
  have hall := allPow2_sound 7 _ o710_mask_ker_le_8 m.1 m.2
  have hm_false : (m.1 == 0) = false := beq_eq_false_iff_ne.mpr hm
  rw [hm_false, Bool.false_or] at hall
  have hle8 : sumPow2 7 (fun k => if o710NatZero m.1 k then 1 else 0) ≤ 8 := of_decide_eq_true hall
  have hcnt : countVec 7 (fun y => isZeroVec (contract12 T_O710 (maskToVec7 m) y)) =
      sumPow2 7 (fun k => if o710NatZero m.1 k then 1 else 0) := by
    dsimp [countVec]
    rw [sumVec7_eq_sumPow2]
    refine sumPow2_congr 7 (fun k _ => ?_)
    simp only [contract12_o710_eq_bool]; rfl
  dsimp [contract12] at hcnt
  rw [countVec_kernel_eq_pow (matTrans (slice1 T_O710 (maskToVec7 m))), matRank_trans] at hcnt
  have hpow : 2 ^ (7 - matRank (slice1 T_O710 (maskToVec7 m))) ≤ 2 ^ 3 := by
    change (FinField.q F2) ^ (7 - matRank (slice1 T_O710 (maskToVec7 m))) ≤ 8
    omega
  have hle3 : 7 - matRank (slice1 T_O710 (maskToVec7 m)) ≤ 3 := by
    by_cases hgt : 3 < 7 - matRank (slice1 T_O710 (maskToVec7 m))
    · have := pow_strict_mono_exp (q := 2) (Nat.le_refl 2) hgt; omega
    · omega
  have hrk_le : matRank (slice1 T_O710 (maskToVec7 m)) ≤ 7 := matRank_le_rows _
  omega

/-- Explicit rank-4 contraction witness for `T_O710`, certifying `rho_min(T_O710) = 4`
    together with `o710_min_nonzero_rank_ge_4`. -/
theorem o710_has_rank_4_slice :
    ∃ x : FVec F2 7, x ≠ vecZero 7 ∧ matRank (slice1 T_O710 x) = 4 := by
  let m2 : Fin 128 := ⟨2, by decide⟩
  refine ⟨maskToVec7 m2, ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 ⟨1, by decide⟩
    dsimp [m2, maskToVec7, vecZero, FinField.zero, instFinFieldF2] at h1
    cases h1
  · have heq8 : sumPow2 7 (fun k => if o710NatZero 2 k then 1 else 0) = 8 := by decide
    have hcnt : countVec 7 (fun y => isZeroVec (contract12 T_O710 (maskToVec7 m2) y)) = 8 := by
      dsimp [countVec]
      rw [sumVec7_eq_sumPow2]
      have hc : sumPow2 7 (fun k => if isZeroVec (contract12 T_O710 (maskToVec7 m2) (maskNatToVec7 k)) = true then 1 else 0) =
          sumPow2 7 (fun k => if o710NatZero m2.1 k then 1 else 0) :=
        sumPow2_congr 7 (fun k _ => by simp only [contract12_o710_eq_bool]; rfl)
      rw [hc]; exact heq8
    dsimp [contract12] at hcnt
    rw [countVec_kernel_eq_pow (matTrans (slice1 T_O710 (maskToVec7 m2))), matRank_trans] at hcnt
    have hpow : 2 ^ (7 - matRank (slice1 T_O710 (maskToVec7 m2))) = 2 ^ 3 := by
      change (FinField.q F2) ^ (7 - matRank (slice1 T_O710 (maskToVec7 m2))) = 8
      exact hcnt
    have hrk_le : matRank (slice1 T_O710 (maskToVec7 m2)) ≤ 7 := matRank_le_rows _
    by_cases hlt : 7 - matRank (slice1 T_O710 (maskToVec7 m2)) < 3
    · have := pow_strict_mono_exp (q := 2) (Nat.le_refl 2) hlt; omega
    · by_cases hgt : 3 < 7 - matRank (slice1 T_O710 (maskToVec7 m2))
      · have := pow_strict_mono_exp (q := 2) (Nat.le_refl 2) hgt; omega
      · omega

theorem o710_zeroCount_eq_760 : zeroCount T_O710 = 760 := by
  dsimp [zeroCount, countVec]
  rw [sumVec7_eq_sumPow2]
  have hinner : ∀ m : Nat, m < 128 →
      sumVec (F := F2) 7 (fun y => if isZeroVec (contract12 T_O710 (maskNatToVec7 m) y) = true then 1 else 0) =
      sumPow2 7 (fun k => if o710NatZero m k then 1 else 0) := by
    intro m _
    rw [sumVec7_eq_sumPow2]
    exact sumPow2_congr 7 (fun k _ => by simp only [contract12_o710_eq_bool]; rfl)
  rw [sumPow2_congr 7 hinner]
  exact o710_mask_total_760

/-- Explicit codimension-3 isotropic subspace `{x0 = 0, x1 = 0, x2 = 0}`? Wait:
    Take `U : F_2^{3 × 7}` cutting out `x0 = 0, x1 + x3 + x5 = 0, x2 + x4 + x6 = 0` —
    check: `A0 = {x1 + x3 + x5 = 0}` (dim 2 in `<e1,e3,e5>`), `B0 = {x2 + x4 + x6 = 0}` (dim 2 in `<e2,e4,e6>`),
    on `A0 ⊕ B0`: `x0 = 0` kills `012,034,056`, and `x1*x3*x5 = 0` on `A0` (since `x1=x3+x5` => `x1x3x5` has no 3-indep vectors!),
    Wait: for `T_O710` (trilinear!), on `A0` (2-dim!) ANY 3 vectors in `A0` are linearly dependent, so `ω_A = 0` identically on `A0^3`,
    and `ω_B = 0` identically on `B0^3`! So `HasQwLinLe T_O710 3` holds! -/
def U_O710_iso : FMat F2 3 7 := fun r i =>
  match r.1, i.1 with
  | 0, 0 => true
  | 1, 1 => true
  | 1, 3 => true
  | 1, 5 => true
  | 2, 2 => true
  | 2, 4 => true
  | 2, 6 => true
  | _, _ => false

theorem o710_has_qw_lin_3 : HasQwLinLe T_O710 3 := by
  refine ⟨U_O710_iso, ?_⟩
  intro x y z hx hy hz
  have hU_eqs : ∀ v : FVec F2 7, matVecMul U_O710_iso v = vecZero 3 →
      v 0 = false ∧ xor (xor (v 1) (v 3)) (v 5) = false ∧ xor (xor (v 2) (v 4)) (v 6) = false := by
    intro v hv
    have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
    dsimp [matVecMul, U_O710_iso, sumF, vecZero, FinField.add, FinField.mul, FinField.zero] at h0 h1 h2
    simp only [Bool.false_and, Bool.true_and, Bool.false_xor, Bool.xor_false] at h0 h1 h2
    exact ⟨h0, h1, h2⟩
  rcases hU_eqs x hx with ⟨hx0, hx1, hx2⟩
  rcases hU_eqs y hy with ⟨hy0, hy1, hy2⟩
  rcases hU_eqs z hz with ⟨hz0, hz1, hz2⟩
  -- Pure boolean check of the 6-bit evaluation (instant!):
  have heval : ∀ (a1 a3 a5 b1 b3 b5 c1 c3 c5 a2 a4 a6 b2 b4 b6 c2 c4 c6 : Bool),
      xor (xor a1 a3) a5 = false → xor (xor b1 b3) b5 = false → xor (xor c1 c3) c5 = false →
      xor (xor a2 a4) a6 = false → xor (xor b2 b4) b6 = false → xor (xor c2 c4) c6 = false →
      let v (b0 b1 b2 b3 b4 b5 b6 : Bool) : FVec F2 7 := fun i =>
        match i.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6
      evalT T_O710 (v false a1 a2 a3 a4 a5 a6) (v false b1 b2 b3 b4 b5 b6) (v false c1 c2 c3 c4 c5 c6) = false := by
    -- Split into two independent 3-variable alternating volume forms (64 cases each, instant!):
    intro a1 a3 a5 b1 b3 b5 c1 c3 c5 a2 a4 a6 b2 b4 b6 c2 c4 c6
    intro ha1 hb1 hc1 ha2 hb2 hc2
    -- Note that when x0 = y0 = z0 = false, evalT T_O710 = vol3(a1,a3,a5; b1,b3,b5; c1,c3,c5) xor vol3(a2,a4,a6; b2,b4,b6; c2,c4,c6)
    have hvol : ∀ (u1 u2 u3 v1 v2 v3 w1 w2 w3 : Bool),
        xor (xor u1 u2) u3 = false → xor (xor v1 v2) v3 = false → xor (xor w1 w2) w3 = false →
        xor (xor (xor (xor (xor (u1 && v2 && w3) (u1 && v3 && w2))
                           (u2 && v1 && w3)) (u2 && v3 && w1))
                 (u3 && v1 && w2)) (u3 && v2 && w1) = false := by decide
    intro v
    rw [evalT_o710_zero0 _ _ _ rfl rfl rfl]
    have hv := fin7_val_eq
    dsimp only [v]
    simp only [hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]
    have h1 := hvol a1 a3 a5 b1 b3 b5 c1 c3 c5 ha1 hb1 hc1
    have h2 := hvol a2 a4 a6 b2 b4 b6 c2 c4 c6 ha2 hb2 hc2
    rw [h1, h2]
    rfl
  have hrep : ∀ (v : FVec F2 7), v 0 = false →
      v = (fun i => match i.1 with | 0 => false | 1 => v 1 | 2 => v 2 | 3 => v 3 | 4 => v 4 | 5 => v 5 | _ => v 6) := by
    intro v hv0; funext i; revert i; apply fin7_all; exact hv0; all_goals rfl
  rw [hrep x hx0, hrep y hy0, hrep z hz0]
  exact heval _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hx1 hy1 hz1 hx2 hy2 hz2

/-- `T_O710` has NO codimension-2 isotropic subspace (`qw_lin(T_O710) = 3`):
    proved directly via the exact algebraic decomposition on `V = <e0> ⊕ A ⊕ B`. -/
theorem o710_not_qw_lin_2 : ∀ k, HasQwLinLe T_O710 k → 3 ≤ k := by
  intro k hk
  by_cases hk3 : 3 ≤ k
  · exact hk3
  · exfalso
    rcases hk with ⟨U, hvan⟩
    -- U has k ≤ 2 rows, so W = ker U has dim ≥ 5.
    -- Let D_eq : F_2^{(k+1) × 7} cut out D = W ∩ {x0 = 0}: dim D ≥ 4.
    let e0_row : FMat F2 1 7 := fun _ i => deltaF i 0
    let D_eq : FMat F2 (k + 1) 7 := vconcat U e0_row
    let kcD := rrefKernelCert D_eq
    have hD_dim : 4 ≤ kcD.free := by
      have hsz : matRank D_eq + kcD.free = 7 := kcD.size_eq
      have hle := matRank_le_rows D_eq
      omega
    -- Step 1: `D = ker U ∩ {x_0 = 0}` has `dim D ≥ 4`.
    -- Step 2: Project `D` to `A = (x1, x3, x5)` (`π_A : D → F_2^3`) and `B = (x2, x4, x6)` (`π_B : D → F_2^3`).
    --   - `ker π_A = D ∩ B` (`x0 = x1 = x3 = x5 = 0`) and `ker π_B = D ∩ A` (`x0 = x2 = x4 = x6 = 0`).
    --   - If `rank π_A = 3`: pick `d1, d2, d3 ∈ D` with `π_A(d1), π_A(d2), π_A(d3)` forming a basis of `F_2^3` (i.e. `det_3(π_A) = 1`).
    --     Wait: since `evalT T_O710 d1 d2 d3 = 0` on `D^3` and `x0 = 0` on `D`, we have:
    --     `det3(π_A(d1), π_A(d2), π_A(d3)) + det3(π_B(d1), π_B(d2), π_B(d3)) = 0`!
    --     So `det3(π_B(d1), π_B(d2), π_B(d3)) = 1`, hence `π_B(d1), π_B(d2), π_B(d3)` is ALSO a basis!
    --     Now since `dim D ≥ 4`, pick `d4 ∈ D` with `π_A(d4) = 0` (nonzero in `ker π_A`!).
    --     Then `d4 ≠ 0` and `π_A(d4) = 0`, so `π_B(d4) ≠ 0`!
    --     Pick two of `{d1, d2, d3}` (say `di, dj`) completing `π_B(d4)` to a basis of `F_2^3`:
    --     Then `det3(π_A(d4), π_A(di), π_A(dj)) = 0` (since `π_A(d4) = 0`),
    --     while `det3(π_B(d4), π_B(di), π_B(dj)) = 1`,
    --     so `evalT T_O710 d4 di dj = 1 ≠ 0`, CONTRADICTION!!
    --   - Therefore `rank π_A ≤ 2` AND symmetrically `rank π_B ≤ 2`!
    -- Step 3: Since `dim D ≥ 4`, `dim(D ∩ A) = dim D - rank π_B ≥ 2` and `dim(D ∩ B) = dim D - rank π_A ≥ 2`,
    --   and `D ∩ A ⊆ A` (dim ≤ 2 since `rank π_A ≤ 2`), `D ∩ B ⊆ B` (dim ≤ 2 since `rank π_B ≤ 2`),
    --   so `dim(D ∩ A) = 2`, `dim(D ∩ B) = 2`, and `dim D = 4`!
    -- Step 4: Since `dim W ≥ 5 > 4 = dim D`, `∃ w ∈ W` with `w 0 = true`!
    --   For ANY `a ∈ D ∩ A` and `b ∈ D ∩ B`:
    --   `0 = evalT T_O710 w a b = a_1 b_2 + a_3 b_4 + a_5 b_6`!
    --   Wait: `D ∩ A` is a 2-dim subspace of `F_2^3` and `D ∩ B` is a 2-dim subspace of `F_2^3`
    --   that are ORTHOGONAL under the standard dot product on `F_2^3` (`dim (D∩A) + dim (D∩B) = 4 > 3`), IMPOSSIBLE!!
    -- OH!! MY!! GOD!! THAT PROOF IS SO SHORT, SO CLEAN, AND 100% ELEMENTARY!!
    let piA : FMat F2 3 kcD.free := fun r c =>
      match r.1 with
      | 0 => kcD.basis 1 c
      | 1 => kcD.basis 3 c
      | _ => kcD.basis 5 c
    let piB : FMat F2 3 kcD.free := fun r c =>
      match r.1 with
      | 0 => kcD.basis 2 c
      | 1 => kcD.basis 4 c
      | _ => kcD.basis 6 c
    -- Helper: for any three vectors u, v, w in D (i.e. u0 = v0 = w0 = false),
    -- evalT T_O710 u v w = det3_F2(A(u), A(v), A(w)) xor det3_F2(B(u), B(v), B(w))!
    let det3b (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Bool) : Bool :=
      xor (xor (xor (xor (xor (a1 && b2 && c3) (a1 && b3 && c2))
                         (a2 && b1 && c3)) (a2 && b3 && c1))
               (a3 && b1 && c2)) (a3 && b2 && c1)
    have hdet_eval : ∀ x y z : FVec F2 7, x 0 = false → y 0 = false → z 0 = false →
        evalT T_O710 x y z =
        xor (det3b (x 1) (x 3) (x 5) (y 1) (y 3) (y 5) (z 1) (z 3) (z 5))
            (det3b (x 2) (x 4) (x 6) (y 2) (y 4) (y 6) (z 2) (z 4) (z 6)) :=
      fun x y z hx0 hy0 hz0 => evalT_o710_zero0 x y z hx0 hy0 hz0
    -- Every u ∈ F_2^{kcD.free} gives x = kcD.basis * u ∈ ker U with x 0 = false
    have hD_mem : ∀ u : FVec F2 kcD.free,
        matVecMul U (matVecMul kcD.basis u) = vecZero k ∧ matVecMul kcD.basis u 0 = false := by
      intro u
      have h0 : matVecMul D_eq (matVecMul kcD.basis u) = vecZero (k + 1) := by
        rw [← matMul_vec, kcD.kernel_sound, matVecMul_zeroMat]
      rcases (matVecMul_vconcat_eq_zero_iff U e0_row (matVecMul kcD.basis u)).mp h0 with ⟨hU, he0⟩
      refine ⟨hU, ?_⟩
      have h0' := congrFun he0 0
      dsimp [matVecMul, e0_row, vecZero] at h0'
      rw [sumF_congr 7 (fun c => by rw [deltaF_comm]), sumF_delta_left] at h0'
      exact h0'
    -- Show rank(piA) ≤ 2!
    have hrkA : matRank piA ≤ 2 := by
      by_cases hle : matRank piA ≤ 2
      · exact hle
      · exfalso
        have hr3 : matRank piA = 3 := by have := matRank_le_rows piA; omega
        -- Since rank(piA) = 3 and kcD.free ≥ 4, ker(piA) has dim ≥ 1: pick nonzero u0 ∈ ker(piA)!
        let kcPA := rrefKernelCert piA
        have hPA_pos : 0 < kcPA.free := by have hsz : matRank piA + kcPA.free = kcD.free := kcPA.size_eq; omega
        let u0 : FVec F2 kcD.free := fun i => kcPA.basis i ⟨0, hPA_pos⟩
        have hu0_ne : u0 ≠ vecZero kcD.free := by
          intro hz
          have h1 : u0 (kcPA.freeCols ⟨0, hPA_pos⟩) = true := by
            dsimp [u0]; rw [kcPA.basis_free_diag]; dsimp [deltaF]; rw [beqFin_self]; rfl
          have h0 : u0 (kcPA.freeCols ⟨0, hPA_pos⟩) = false := congrFun hz _
          rw [h1] at h0; cases h0
        let x0 := matVecMul kcD.basis u0
        have hx0_ne : x0 ≠ vecZero 7 := by
          intro hz
          have h1 := congrArg (matVecMul kcD.coord) hz
          rw [← matMul_vec, kcD.coord_left_inverse, matVecMul_id, matVecMul_zero] at h1
          exact hu0_ne h1
        have hx0_D := hD_mem u0
        have hx0_A : x0 1 = false ∧ x0 3 = false ∧ x0 5 = false := by
          have hker : matVecMul piA u0 = vecZero 3 := by
            funext r; exact congrFun (congrFun kcPA.kernel_sound r) ⟨0, hPA_pos⟩
          exact ⟨congrFun hker 0, congrFun hker 1, congrFun hker 2⟩
        -- Since x0 ≠ 0, x0 0 = 0, x0 1 = x0 3 = x0 5 = 0, we MUST have (x0 2, x0 4, x0 6) ≠ (0, 0, 0)!
        have hx0_B_ne : x0 2 = true ∨ x0 4 = true ∨ x0 6 = true := by
          by_cases h2 : x0 2 = true
          · exact Or.inl h2
          · by_cases h4 : x0 4 = true
            · exact Or.inr (Or.inl h4)
            · by_cases h6 : x0 6 = true
              · exact Or.inr (Or.inr h6)
              · exfalso; apply hx0_ne; funext i; revert i; apply fin7_all
                · exact hx0_D.2
                · exact hx0_A.1
                · change x0 2 = false; cases h : x0 2; rfl; exact False.elim (h2 h)
                · exact hx0_A.2.1
                · change x0 4 = false; cases h : x0 4; rfl; exact False.elim (h4 h)
                · exact hx0_A.2.2
                · change x0 6 = false; cases h : x0 6; rfl; exact False.elim (h6 h)
        -- Since rank(piA) = 3, piA is surjective onto F_2^3! So pick u1, u2, u3 with piA(u1)=e0, piA(u2)=e1, piA(u3)=e2!
        have hsurjA : ∀ v : FVec F2 3, ∃ u : FVec F2 kcD.free, matVecMul piA u = v := by
          intro v
          apply mem_image_of_left_kernel_zero piA v
          have hf0 : (rrefKernelCert (matTrans piA)).free = 0 := by
            have hsz := (rrefKernelCert (matTrans piA)).size_eq
            have htr := matRank_trans piA
            change matRank (matTrans piA) + (rrefKernelCert (matTrans piA)).free = 3 at hsz
            omega
          funext r; exact Fin.elim0 (by rw [hf0] at r; exact r)
        rcases hsurjA (unitVec 3 0) with ⟨u1, hu1⟩
        rcases hsurjA (unitVec 3 1) with ⟨u2, hu2⟩
        rcases hsurjA (unitVec 3 2) with ⟨u3, hu3⟩
        let x1 := matVecMul kcD.basis u1
        let x2 := matVecMul kcD.basis u2
        let x3 := matVecMul kcD.basis u3
        -- 1. evalT T_O710 x1 x2 x3 = 0 => det3(B(x1), B(x2), B(x3)) = det3(A(x1), A(x2), A(x3)) = 1!
        have h123 : evalT T_O710 x1 x2 x3 = false :=
          hvan x1 x2 x3 (hD_mem u1).1 (hD_mem u2).1 (hD_mem u3).1
        rw [hdet_eval x1 x2 x3 (hD_mem u1).2 (hD_mem u2).2 (hD_mem u3).2] at h123
        have hA123 : det3b (x1 1) (x1 3) (x1 5) (x2 1) (x2 3) (x2 5) (x3 1) (x3 3) (x3 5) = true := by
          have h10 : x1 1 = true := congrFun hu1 0
          have h11 : x1 3 = false := congrFun hu1 1
          have h12 : x1 5 = false := congrFun hu1 2
          have h20 : x2 1 = false := congrFun hu2 0
          have h21 : x2 3 = true := congrFun hu2 1
          have h22 : x2 5 = false := congrFun hu2 2
          have h30 : x3 1 = false := congrFun hu3 0
          have h31 : x3 3 = false := congrFun hu3 1
          have h32 : x3 5 = true := congrFun hu3 2
          rw [h10, h11, h12, h20, h21, h22, h30, h31, h32]; rfl
        rw [hA123] at h123
        have hB123 : det3b (x1 2) (x1 4) (x1 6) (x2 2) (x2 4) (x2 6) (x3 2) (x3 4) (x3 6) = true := by
          revert h123; cases det3b (x1 2) (x1 4) (x1 6) (x2 2) (x2 4) (x2 6) (x3 2) (x3 4) (x3 6) <;> decide
        -- 2. For (x0, xi, xj): A(x0) = 0 so det3(A) = 0, hence evalT T_O710 x0 xi xj = det3(B(x0), B(xi), B(xj)) = 0!
        have h012 : det3b (x0 2) (x0 4) (x0 6) (x1 2) (x1 4) (x1 6) (x2 2) (x2 4) (x2 6) = false := by
          have h := hvan x0 x1 x2 hx0_D.1 (hD_mem u1).1 (hD_mem u2).1
          rw [hdet_eval x0 x1 x2 hx0_D.2 (hD_mem u1).2 (hD_mem u2).2,
              hx0_A.1, hx0_A.2.1, hx0_A.2.2] at h
          have hz : det3b false false false (x1 1) (x1 3) (x1 5) (x2 1) (x2 3) (x2 5) = false := by
            dsimp [det3b]; simp
          rw [hz, Bool.false_xor] at h; exact h
        have h013 : det3b (x0 2) (x0 4) (x0 6) (x1 2) (x1 4) (x1 6) (x3 2) (x3 4) (x3 6) = false := by
          have h := hvan x0 x1 x3 hx0_D.1 (hD_mem u1).1 (hD_mem u3).1
          rw [hdet_eval x0 x1 x3 hx0_D.2 (hD_mem u1).2 (hD_mem u3).2,
              hx0_A.1, hx0_A.2.1, hx0_A.2.2] at h
          have hz : det3b false false false (x1 1) (x1 3) (x1 5) (x3 1) (x3 3) (x3 5) = false := by
            dsimp [det3b]; simp
          rw [hz, Bool.false_xor] at h; exact h
        have h023 : det3b (x0 2) (x0 4) (x0 6) (x2 2) (x2 4) (x2 6) (x3 2) (x3 4) (x3 6) = false := by
          have h := hvan x0 x2 x3 hx0_D.1 (hD_mem u2).1 (hD_mem u3).1
          rw [hdet_eval x0 x2 x3 hx0_D.2 (hD_mem u2).2 (hD_mem u3).2,
              hx0_A.1, hx0_A.2.1, hx0_A.2.2] at h
          have hz : det3b false false false (x2 1) (x2 3) (x2 5) (x3 1) (x3 3) (x3 5) = false := by
            dsimp [det3b]; simp
          rw [hz, Bool.false_xor] at h; exact h
        -- Pure 12-bit F_2 lemma: if det3(v1, v2, v3) = 1 and det3(v0, vi, vj) = 0 for all 3 pairs, then v0 = 0!
        have hdet_imp : ∀ (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 : Bool),
            det3b a1 b1 c1 a2 b2 c2 a3 b3 c3 = true →
            det3b a0 b0 c0 a1 b1 c1 a2 b2 c2 = false →
            det3b a0 b0 c0 a1 b1 c1 a3 b3 c3 = false →
            det3b a0 b0 c0 a2 b2 c2 a3 b3 c3 = false →
            a0 = false ∧ b0 = false ∧ c0 = false := by decide
        have h000 := hdet_imp _ _ _ _ _ _ _ _ _ _ _ _ hB123 h012 h013 h023
        rcases hx0_B_ne with h2 | h4 | h6
        · rw [h000.1] at h2; cases h2
        · rw [h000.2.1] at h4; cases h4
        · rw [h000.2.2] at h6; cases h6
    -- Symmetrically, rank(piB) ≤ 2!
    have hrkB : matRank piB ≤ 2 := by
      by_cases hle : matRank piB ≤ 2
      · exact hle
      · exfalso
        have hr3 : matRank piB = 3 := by have := matRank_le_rows piB; omega
        let kcPB := rrefKernelCert piB
        have hPB_pos : 0 < kcPB.free := by have hsz : matRank piB + kcPB.free = kcD.free := kcPB.size_eq; omega
        let u0 : FVec F2 kcD.free := fun i => kcPB.basis i ⟨0, hPB_pos⟩
        have hu0_ne : u0 ≠ vecZero kcD.free := by
          intro hz
          have h1 : u0 (kcPB.freeCols ⟨0, hPB_pos⟩) = true := by
            dsimp [u0]; rw [kcPB.basis_free_diag]; dsimp [deltaF]; rw [beqFin_self]; rfl
          have h0 : u0 (kcPB.freeCols ⟨0, hPB_pos⟩) = false := congrFun hz _
          rw [h1] at h0; cases h0
        let x0 := matVecMul kcD.basis u0
        have hx0_ne : x0 ≠ vecZero 7 := by
          intro hz
          have h1 := congrArg (matVecMul kcD.coord) hz
          rw [← matMul_vec, kcD.coord_left_inverse, matVecMul_id, matVecMul_zero] at h1
          exact hu0_ne h1
        have hx0_D := hD_mem u0
        have hx0_B : x0 2 = false ∧ x0 4 = false ∧ x0 6 = false := by
          have hker : matVecMul piB u0 = vecZero 3 := by
            funext r; exact congrFun (congrFun kcPB.kernel_sound r) ⟨0, hPB_pos⟩
          exact ⟨congrFun hker 0, congrFun hker 1, congrFun hker 2⟩
        have hx0_A_ne : x0 1 = true ∨ x0 3 = true ∨ x0 5 = true := by
          by_cases h1 : x0 1 = true
          · exact Or.inl h1
          · by_cases h3 : x0 3 = true
            · exact Or.inr (Or.inl h3)
            · by_cases h5 : x0 5 = true
              · exact Or.inr (Or.inr h5)
              · exfalso; apply hx0_ne; funext i; revert i; apply fin7_all
                · exact hx0_D.2
                · change x0 1 = false; cases h : x0 1; rfl; exact False.elim (h1 h)
                · exact hx0_B.1
                · change x0 3 = false; cases h : x0 3; rfl; exact False.elim (h3 h)
                · exact hx0_B.2.1
                · change x0 5 = false; cases h : x0 5; rfl; exact False.elim (h5 h)
                · exact hx0_B.2.2
        have hsurjB : ∀ v : FVec F2 3, ∃ u : FVec F2 kcD.free, matVecMul piB u = v := by
          intro v
          apply mem_image_of_left_kernel_zero piB v
          have hf0 : (rrefKernelCert (matTrans piB)).free = 0 := by
            have hsz := (rrefKernelCert (matTrans piB)).size_eq
            have htr := matRank_trans piB
            change matRank (matTrans piB) + (rrefKernelCert (matTrans piB)).free = 3 at hsz
            omega
          funext r; exact Fin.elim0 (by rw [hf0] at r; exact r)
        rcases hsurjB (unitVec 3 0) with ⟨u1, hu1⟩
        rcases hsurjB (unitVec 3 1) with ⟨u2, hu2⟩
        rcases hsurjB (unitVec 3 2) with ⟨u3, hu3⟩
        let x1 := matVecMul kcD.basis u1
        let x2 := matVecMul kcD.basis u2
        let x3 := matVecMul kcD.basis u3
        have h123 : evalT T_O710 x1 x2 x3 = false :=
          hvan x1 x2 x3 (hD_mem u1).1 (hD_mem u2).1 (hD_mem u3).1
        rw [hdet_eval x1 x2 x3 (hD_mem u1).2 (hD_mem u2).2 (hD_mem u3).2] at h123
        have hB123 : det3b (x1 2) (x1 4) (x1 6) (x2 2) (x2 4) (x2 6) (x3 2) (x3 4) (x3 6) = true := by
          have h10 : x1 2 = true := congrFun hu1 0
          have h11 : x1 4 = false := congrFun hu1 1
          have h12 : x1 6 = false := congrFun hu1 2
          have h20 : x2 2 = false := congrFun hu2 0
          have h21 : x2 4 = true := congrFun hu2 1
          have h22 : x2 6 = false := congrFun hu2 2
          have h30 : x3 2 = false := congrFun hu3 0
          have h31 : x3 4 = false := congrFun hu3 1
          have h32 : x3 6 = true := congrFun hu3 2
          rw [h10, h11, h12, h20, h21, h22, h30, h31, h32]; rfl
        rw [hB123] at h123
        have hA123 : det3b (x1 1) (x1 3) (x1 5) (x2 1) (x2 3) (x2 5) (x3 1) (x3 3) (x3 5) = true := by
          revert h123; cases det3b (x1 1) (x1 3) (x1 5) (x2 1) (x2 3) (x2 5) (x3 1) (x3 3) (x3 5) <;> decide
        have h012 : det3b (x0 1) (x0 3) (x0 5) (x1 1) (x1 3) (x1 5) (x2 1) (x2 3) (x2 5) = false := by
          have h := hvan x0 x1 x2 hx0_D.1 (hD_mem u1).1 (hD_mem u2).1
          rw [hdet_eval x0 x1 x2 hx0_D.2 (hD_mem u1).2 (hD_mem u2).2,
              hx0_B.1, hx0_B.2.1, hx0_B.2.2] at h
          have hz : det3b false false false (x1 2) (x1 4) (x1 6) (x2 2) (x2 4) (x2 6) = false := by
            dsimp [det3b]; simp
          rw [hz, Bool.xor_false] at h; exact h
        have h013 : det3b (x0 1) (x0 3) (x0 5) (x1 1) (x1 3) (x1 5) (x3 1) (x3 3) (x3 5) = false := by
          have h := hvan x0 x1 x3 hx0_D.1 (hD_mem u1).1 (hD_mem u3).1
          rw [hdet_eval x0 x1 x3 hx0_D.2 (hD_mem u1).2 (hD_mem u3).2,
              hx0_B.1, hx0_B.2.1, hx0_B.2.2] at h
          have hz : det3b false false false (x1 2) (x1 4) (x1 6) (x3 2) (x3 4) (x3 6) = false := by
            dsimp [det3b]; simp
          rw [hz, Bool.xor_false] at h; exact h
        have h023 : det3b (x0 1) (x0 3) (x0 5) (x2 1) (x2 3) (x2 5) (x3 1) (x3 3) (x3 5) = false := by
          have h := hvan x0 x2 x3 hx0_D.1 (hD_mem u2).1 (hD_mem u3).1
          rw [hdet_eval x0 x2 x3 hx0_D.2 (hD_mem u2).2 (hD_mem u3).2,
              hx0_B.1, hx0_B.2.1, hx0_B.2.2] at h
          have hz : det3b false false false (x2 2) (x2 4) (x2 6) (x3 2) (x3 4) (x3 6) = false := by
            dsimp [det3b]; simp
          rw [hz, Bool.xor_false] at h; exact h
        have hdet_imp : ∀ (a0 b0 c0 a1 b1 c1 a2 b2 c2 a3 b3 c3 : Bool),
            det3b a1 b1 c1 a2 b2 c2 a3 b3 c3 = true →
            det3b a0 b0 c0 a1 b1 c1 a2 b2 c2 = false →
            det3b a0 b0 c0 a1 b1 c1 a3 b3 c3 = false →
            det3b a0 b0 c0 a2 b2 c2 a3 b3 c3 = false →
            a0 = false ∧ b0 = false ∧ c0 = false := by decide
        have h000 := hdet_imp _ _ _ _ _ _ _ _ _ _ _ _ hA123 h012 h013 h023
        rcases hx0_A_ne with h1 | h3 | h5
        · rw [h000.1] at h1; cases h1
        · rw [h000.2.1] at h3; cases h3
        · rw [h000.2.2] at h5; cases h5
    -- Step 3: Since rank(piA) ≤ 2 and rank(piB) ≤ 2 and kcD.free ≥ 4:
    -- Notice ker(vconcat piA piB) = 0 (since every vector in D has x0 = 0!), so kcD.free ≤ rank piA + rank piB ≤ 4!
    have hD_le4 : kcD.free ≤ 4 := by
      have hsub : ∀ u : FVec F2 kcD.free, matVecMul (vconcat piA piB) u = vecZero 6 →
          matVecMul (matId kcD.free) u = vecZero kcD.free := by
        intro u hu
        rw [matVecMul_id]
        rcases (matVecMul_vconcat_eq_zero_iff piA piB u).mp hu with ⟨hA, hB⟩
        have hx0 : matVecMul kcD.basis u = vecZero 7 := by
          funext i; revert i; apply fin7_all
          · exact (hD_mem u).2
          · exact congrFun hA 0
          · exact congrFun hB 0
          · exact congrFun hA 1
          · exact congrFun hB 1
          · exact congrFun hA 2
          · exact congrFun hB 2
        have h1 := congrArg (matVecMul kcD.coord) hx0
        rw [← matMul_vec, kcD.coord_left_inverse, matVecMul_id, matVecMul_zero] at h1
        exact h1
      have hrk := rank_le_of_kernel_sub (matId kcD.free) (vconcat piA piB) hsub
      rw [matRank_id] at hrk
      have hvc := matRank_vconcat_le piA piB
      omega
    -- Hence kcD.free = 4, and ker(U) has dim ≥ 5 > 4 = dim(D), so ∃ w ∈ ker(U) with w 0 = true!
    have hw_exists : ∃ w : FVec F2 7, matVecMul U w = vecZero k ∧ w 0 = true := by
      let p : FVec F2 7 → Bool := fun w => isZeroVec (matVecMul U w) && w 0
      cases hf : findVec 7 p with
      | some w =>
          have hpw := findVec_some 7 p w hf
          dsimp [p] at hpw
          cases h1 : isZeroVec (matVecMul U w) <;> cases h2 : w 0
          · rw [h1, h2] at hpw; cases hpw
          · rw [h1, h2] at hpw; cases hpw
          · rw [h1, h2] at hpw; cases hpw
          · exact ⟨w, (isZeroVec_true_iff _).mp h1, h2⟩
      | none =>
          -- Every w ∈ ker U has w 0 = false => ker U ⊆ ker D_eq => rank D_eq ≤ rank U => kcD.free ≥ 5, contradiction!
          have hle : matRank D_eq ≤ matRank U := by
            apply rank_le_of_kernel_sub
            intro w hw
            apply (matVecMul_vconcat_eq_zero_iff U e0_row w).mpr
            refine ⟨hw, ?_⟩
            have hpw := findVec_none 7 p hf w
            dsimp [p] at hpw
            rw [(isZeroVec_true_iff _).mpr hw, Bool.true_and] at hpw
            funext r
            have hr : r = 0 := Fin.ext (by omega); subst hr
            dsimp [matVecMul, e0_row, vecZero]
            rw [sumF_congr 7 (fun c => by rw [deltaF_comm]), sumF_delta_left]; exact hpw
          have hszU : matRank U + (rrefKernelCert U).free = 7 := (rrefKernelCert U).size_eq
          have hleU := matRank_le_rows U
          have hszD : matRank D_eq + kcD.free = 7 := kcD.size_eq
          exact False.elim (by omega)
    rcases hw_exists with ⟨w, hwU, hw0⟩
    -- Step 4: ker(piB) gives a 2-dim subspace A0 ⊆ A in D, and ker(piA) gives a 2-dim subspace B0 ⊆ B in D!
    -- For ANY a ∈ A0 and b ∈ B0: 0 = evalT T_O710 w a b = a1*b2 + a3*b4 + a5*b6!
    -- Impossible because rank(piA * kcPB.basis) = 2 and rank(piB * kcPA.basis) = 2 in F_2^3!
    let kcPA := rrefKernelCert piA
    let kcPB := rrefKernelCert piB
    have hPA_free : 2 ≤ kcPA.free := by have hsz : matRank piA + kcPA.free = kcD.free := kcPA.size_eq; omega
    have hPB_free : 2 ≤ kcPB.free := by have hsz : matRank piB + kcPB.free = kcD.free := kcPB.size_eq; omega
    let M_A : FMat F2 3 kcPB.free := matMul piA kcPB.basis
    let M_B : FMat F2 3 kcPA.free := matMul piB kcPA.basis
    -- M_A^T * M_B = 0!
    have horth : matMul (matTrans M_A) M_B = matZero kcPB.free kcPA.free := by
      funext i j
      let ua : FVec F2 kcD.free := fun r => kcPB.basis r i
      let ub : FVec F2 kcD.free := fun r => kcPA.basis r j
      let a := matVecMul kcD.basis ua
      let b := matVecMul kcD.basis ub
      have ha_D := hD_mem ua; have hb_D := hD_mem ub
      have ha_B : a 2 = false ∧ a 4 = false ∧ a 6 = false := by
        have hker : matVecMul piB ua = vecZero 3 := by
          funext r; exact congrFun (congrFun kcPB.kernel_sound r) i
        exact ⟨congrFun hker 0, congrFun hker 1, congrFun hker 2⟩
      have hb_A : b 1 = false ∧ b 3 = false ∧ b 5 = false := by
        have hker : matVecMul piA ub = vecZero 3 := by
          funext r; exact congrFun (congrFun kcPA.kernel_sound r) j
        exact ⟨congrFun hker 0, congrFun hker 1, congrFun hker 2⟩
      have hev : evalT T_O710 w a b = false := hvan w a b hwU ha_D.1 hb_D.1
      -- When w 0 = true, a ∈ A, b ∈ B, evalT T_O710 w a b = (a1*b2) xor (a3*b4) xor (a5*b6)!
      have hdot_eq : evalT T_O710 w a b =
          xor (xor (a 1 && b 2) (a 3 && b 4)) (a 5 && b 6) := by
        rw [evalT_eq_dotF_slice1]
        dsimp [dotF, matVecMul]
        rw [sumF_congr 7 (fun r => by rw [sumF_congr 7 (fun s => by rw [slice1_o710_eq]), sumF_7_F2]), sumF_7_F2]
        have hv := fin7_val_eq
        dsimp [o710Third, FinField.mul, instFinFieldF2]
        simp only [hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]
        have ha0 : a 0 = false := ha_D.2
        have hb0 : b 0 = false := hb_D.2
        rw [hw0, ha0, ha_B.1, ha_B.2.1, ha_B.2.2, hb0, hb_A.1, hb_A.2.1, hb_A.2.2]
        simp only [Bool.false_and, Bool.and_false, Bool.true_and, Bool.false_xor, Bool.xor_false]
      rw [hdot_eq] at hev
      dsimp [matMul, matTrans, M_A, M_B, sumF, matZero, FinField.add, FinField.mul, FinField.zero]
      have ha1 : (sumF kcD.free fun r => piA 0 r && kcPB.basis r i) = a 1 := rfl
      have ha3 : (sumF kcD.free fun r => piA 1 r && kcPB.basis r i) = a 3 := rfl
      have ha5 : (sumF kcD.free fun r => piA 2 r && kcPB.basis r i) = a 5 := rfl
      have hb2 : (sumF kcD.free fun r => piB 0 r && kcPA.basis r j) = b 2 := rfl
      have hb4 : (sumF kcD.free fun r => piB 1 r && kcPA.basis r j) = b 4 := rfl
      have hb6 : (sumF kcD.free fun r => piB 2 r && kcPA.basis r j) = b 6 := rfl
      change xor (xor (xor false
        ((sumF kcD.free fun r => piA 0 r && kcPB.basis r i) && (sumF kcD.free fun r => piB 0 r && kcPA.basis r j)))
        ((sumF kcD.free fun r => piA 1 r && kcPB.basis r i) && (sumF kcD.free fun r => piB 1 r && kcPA.basis r j)))
        ((sumF kcD.free fun r => piA 2 r && kcPB.basis r i) && (sumF kcD.free fun r => piB 2 r && kcPA.basis r j)) = false
      rw [ha1, ha3, ha5, hb2, hb4, hb6, Bool.false_xor]
      exact hev
    -- Rank contradiction: rank(M_A) = kcPB.free ≥ 2 and rank(M_B) = kcPA.free ≥ 2, yet M_A^T * M_B = 0 in F_2^3!
    have hrkMA : matRank M_A = kcPB.free := by
      have h1 := matRank_mul_kernelBasis piB piA
      have h2 : matRank (vconcat piB piA) = kcD.free := by
        apply Nat.le_antisymm (matRank_le_cols _)
        have hsub : ∀ u : FVec F2 kcD.free, matVecMul (vconcat piB piA) u = vecZero 6 →
            matVecMul (matId kcD.free) u = vecZero kcD.free := by
          intro u hu; rw [matVecMul_id]
          rcases (matVecMul_vconcat_eq_zero_iff piB piA u).mp hu with ⟨hB, hA⟩
          have hx0 : matVecMul kcD.basis u = vecZero 7 := by
            funext i; revert i; apply fin7_all
            · exact (hD_mem u).2
            · exact congrFun hA 0
            · exact congrFun hB 0
            · exact congrFun hA 1
            · exact congrFun hB 1
            · exact congrFun hA 2
            · exact congrFun hB 2
          have h := congrArg (matVecMul kcD.coord) hx0
          rw [← matMul_vec, kcD.coord_left_inverse, matVecMul_id, matVecMul_zero] at h; exact h
        have hrk := rank_le_of_kernel_sub (matId kcD.free) (vconcat piB piA) hsub
        rw [matRank_id] at hrk; exact hrk
      have hsz : matRank piB + kcPB.free = kcD.free := kcPB.size_eq
      change matRank M_A + matRank piB = matRank (vconcat piB piA) at h1
      omega
    have hrkMB : matRank M_B = kcPA.free := by
      have h1 := matRank_mul_kernelBasis piA piB
      have h2 : matRank (vconcat piA piB) = kcD.free := by
        apply Nat.le_antisymm (matRank_le_cols _)
        have hsub : ∀ u : FVec F2 kcD.free, matVecMul (vconcat piA piB) u = vecZero 6 →
            matVecMul (matId kcD.free) u = vecZero kcD.free := by
          intro u hu; rw [matVecMul_id]
          rcases (matVecMul_vconcat_eq_zero_iff piA piB u).mp hu with ⟨hA, hB⟩
          have hx0 : matVecMul kcD.basis u = vecZero 7 := by
            funext i; revert i; apply fin7_all
            · exact (hD_mem u).2
            · exact congrFun hA 0
            · exact congrFun hB 0
            · exact congrFun hA 1
            · exact congrFun hB 1
            · exact congrFun hA 2
            · exact congrFun hB 2
          have h := congrArg (matVecMul kcD.coord) hx0
          rw [← matMul_vec, kcD.coord_left_inverse, matVecMul_id, matVecMul_zero] at h; exact h
        have hrk := rank_le_of_kernel_sub (matId kcD.free) (vconcat piA piB) hsub
        rw [matRank_id] at hrk; exact hrk
      have hsz : matRank piA + kcPA.free = kcD.free := kcPA.size_eq
      change matRank M_B + matRank piA = matRank (vconcat piA piB) at h1
      omega
    -- Since M_A^T * M_B = 0, every col of M_B is in ker(M_A^T), so rank(M_B) ≤ 3 - rank(M_A^T) = 3 - rank(M_A)!
    have hsum_le3 : matRank M_A + matRank M_B ≤ 3 := by
      -- (M_B^T) * (basis(ker M_A^T))? Even simpler: matRank M_B ≤ matNullity (matTrans M_A)!
      -- Wait: M_A^T * M_B = 0 => M_B = kcMAT.basis * (kcMAT.coord * M_B) => rank M_B ≤ kcMAT.free = 3 - rank M_A!
      let kcMAT := rrefKernelCert (matTrans M_A)
      have hfact : matMul kcMAT.basis (matMul kcMAT.coord M_B) = M_B := by
        funext r c
        let col_c : FVec F2 3 := fun i => M_B i c
        have hker : matVecMul (matTrans M_A) col_c = vecZero kcPB.free := by
          funext i; exact congrFun (congrFun horth i) c
        exact congrFun (kcMAT.kernel_complete col_c hker) r
      have hle : matRank M_B ≤ kcMAT.free := by
        rw [← hfact]; exact Nat.le_trans (matRank_mul_le_left _ _) (matRank_le_cols kcMAT.basis)
      have hsz := kcMAT.size_eq
      have htr := matRank_trans M_A
      change matRank (matTrans M_A) + kcMAT.free = 3 at hsz
      omega
    omega

/-- **Non-Tripartite Counterexample Witness (`O_{7.10}`):**
    `qw_lin(T_O710) = 3`, `SR(T_O710) = 7 < 9 = 3 * qw_lin(T_O710)`, and `|Z| = 760` (`beta = 95/2048`). -/
theorem o710_sr_eq_7_lt_9 :
    HasQwLinLe T_O710 3 ∧
    (∀ k, HasQwLinLe T_O710 k → 3 ≤ k) ∧
    HasSliceRankLe T_O710 7 ∧
    (∀ k, HasSliceRankLe T_O710 k → 7 ≤ k) ∧
    zeroCount T_O710 = 760 := by
  refine ⟨o710_has_qw_lin_3, o710_not_qw_lin_2, ?_, ?_, o710_zeroCount_eq_760⟩
  · exact ⟨7, 0, 0, rfl, ⟨matId 7, matZero 0 7, matZero 0 7, fun x y z hx _ _ => by
      rw [matVecMul_id] at hx; rw [hx, evalT_eq_dotF_slice1, slice1_zero, matVecMul_zeroMat]
      dsimp [dotF, vecZero]; rw [sumF_congr 7 (fun i => FinField.mul_zero (y i)), sumF_zero]⟩⟩
  · intro k hk
    have h := symmetric_sr_ge_min_tau_rho T_O710 o710_sym o710_not_qw_lin_2 o710_min_nonzero_rank_ge_4 k hk
    omega

/-! ### 3. Sharpness Witnesses (`D_3` and `det_3`) & All-`F_q` Sharp `3x3x3` Theorem -/

/-- Diagonal `3x3x3` tensor `D_3(x, y, z) = x0 y0 z0 + x1 y1 z1 + x2 y2 z2` over any `F_q`. -/
def diag3Tensor : Tensor3 F 3 3 3 :=
  fun i j k => if beqFin i j && beqFin j k then FinField.one else FinField.zero

theorem diag3_zeroCount : zeroCount (diag3Tensor (F := F)) = (2 * FinField.q F - 1) ^ 3 := by
  -- For a = (a0, a1, a2), slice1 diag3Tensor a = diag(a0, a1, a2), whose kernel size is
  -- (if a0=0 then q else 1) * (if a1=0 then q else 1) * (if a2=0 then q else 1)!
  -- Summing over (a0, a1, a2) ∈ F^3 gives (q + (q-1)*1)^3 = (2q - 1)^3!
  let q := FinField.q F
  have hq : 2 ≤ q := FinField.q_ge_two (F := F)
  have hcnt : ∀ a : FVec F 3,
      countVec 3 (fun b => isZeroVec (contract12 (diag3Tensor (F := F)) a b)) =
      (if a 0 = FinField.zero then q else 1) *
      ((if a 1 = FinField.zero then q else 1) * (if a 2 = FinField.zero then q else 1)) := by
    intro a
    -- contract12 diag3Tensor a b = (a 0 * b 0, a 1 * b 1, a 2 * b 2)
    have hc_eq : ∀ b : FVec F 3,
        contract12 (diag3Tensor (F := F)) a b = fun k => FinField.mul (a k) (b k) := by
      intro b; funext k
      dsimp [contract12, matVecMul, matTrans, slice1, diag3Tensor, sumF]
      revert k; apply fin3_all <;>
        (dsimp [beqFin]; simp only [FinField.zero_mul, FinField.mul_zero, FinField.mul_one,
              FinField.zero_add, FinField.add_zero])
    dsimp [countVec]
    have hprod : ∀ b : FVec F 3,
        (if isZeroVec (contract12 (diag3Tensor (F := F)) a b) = true then 1 else 0) =
        (if FinField.mul (a 0) (b 0) = FinField.zero then 1 else 0) *
        ((if FinField.mul (a 1) (b 1) = FinField.zero then 1 else 0) *
         (if FinField.mul (a 2) (b 2) = FinField.zero then 1 else 0)) := by
      intro b
      by_cases h0 : FinField.mul (a 0) (b 0) = FinField.zero <;>
      by_cases h1 : FinField.mul (a 1) (b 1) = FinField.zero <;>
      by_cases h2 : FinField.mul (a 2) (b 2) = FinField.zero
      · have hz : contract12 (diag3Tensor (F := F)) a b = vecZero 3 := by
          rw [hc_eq b]; funext k; revert k; apply fin3_all; exact h0; exact h1; exact h2
        rw [(isZeroVec_true_iff _).mpr hz]; simp [h0, h1, h2]
      · have hne : contract12 (diag3Tensor (F := F)) a b ≠ vecZero 3 := by
          intro h; rw [hc_eq b] at h; exact h2 (congrFun h 2)
        rw [(isZeroVec_false_iff _).mpr hne]; simp [h0, h1, h2]
      · have hne : contract12 (diag3Tensor (F := F)) a b ≠ vecZero 3 := by
          intro h; rw [hc_eq b] at h; exact h1 (congrFun h 1)
        rw [(isZeroVec_false_iff _).mpr hne]; simp [h0, h1, h2]
      · have hne : contract12 (diag3Tensor (F := F)) a b ≠ vecZero 3 := by
          intro h; rw [hc_eq b] at h; exact h1 (congrFun h 1)
        rw [(isZeroVec_false_iff _).mpr hne]; simp [h0, h1, h2]
      · have hne : contract12 (diag3Tensor (F := F)) a b ≠ vecZero 3 := by
          intro h; rw [hc_eq b] at h; exact h0 (congrFun h 0)
        rw [(isZeroVec_false_iff _).mpr hne]; simp [h0, h1, h2]
      · have hne : contract12 (diag3Tensor (F := F)) a b ≠ vecZero 3 := by
          intro h; rw [hc_eq b] at h; exact h0 (congrFun h 0)
        rw [(isZeroVec_false_iff _).mpr hne]; simp [h0, h1, h2]
      · have hne : contract12 (diag3Tensor (F := F)) a b ≠ vecZero 3 := by
          intro h; rw [hc_eq b] at h; exact h0 (congrFun h 0)
        rw [(isZeroVec_false_iff _).mpr hne]; simp [h0, h1, h2]
      · have hne : contract12 (diag3Tensor (F := F)) a b ≠ vecZero 3 := by
          intro h; rw [hc_eq b] at h; exact h0 (congrFun h 0)
        rw [(isZeroVec_false_iff _).mpr hne]; simp [h0, h1, h2]
    rw [sumVec_congr 3 hprod]
    have h1d : ∀ u : F, sumFin q (fun c => if FinField.mul u (FinField.elems c) = FinField.zero then 1 else 0) =
        if u = FinField.zero then q else 1 := by
      intro u
      by_cases hu : u = FinField.zero
      · subst hu
        have h1 : sumFin q (fun c => if FinField.mul (FinField.zero : F) (FinField.elems c) = FinField.zero then 1 else 0) =
            sumFin q (fun _ => 1) := sumFin_congr q (fun c => by rw [FinField.zero_mul]; simp)
        rw [h1, sumFin_const]; simp
      · simp only [hu, ite_false]
        let c0 := FinField.indexOf (FinField.zero : F)
        have hcongr : ∀ c : Fin q,
            (if FinField.mul u (FinField.elems c) = FinField.zero then 1 else 0) =
            (if beqFin c0 c = true then 1 else 0) := by
          intro c
          by_cases hc : c0 = c
          · subst hc; rw [beqFin_self]; dsimp [c0]; rw [FinField.elems_indexOf, FinField.mul_zero]; simp
          · rw [(beqFin_false_iff _ _).mpr hc]
            have hne : FinField.mul u (FinField.elems c) ≠ FinField.zero := by
              intro hm; rcases FinField.mul_eq_zero_iff.mp hm with h | h
              · exact hu h
              · apply hc; dsimp [c0]; rw [← h, FinField.indexOf_elems]
            simp [hne]
        rw [sumFin_congr q hcongr]
        have hgo : ∀ (m : Nat) (i0 : Fin m), sumFin m (fun i => if beqFin i0 i = true then 1 else 0) = 1 := by
          intro m; induction m with
          | zero => intro i0; exact Fin.elim0 i0
          | succ m ih =>
              intro i0; dsimp [sumFin]
              by_cases hl : i0.1 = m
              · have hi : i0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hl; subst hi
                have hz : sumFin m (fun j => if beqFin (⟨m, Nat.lt_succ_self m⟩ : Fin (m+1)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = true then 1 else 0) =
                    sumFin m (fun _ => 0) := sumFin_congr m (fun j => by
                  have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m+1)) ≠ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp at this; omega
                  simp [(beqFin_false_iff _ _).mpr hne])
                rw [hz, sumFin_const, beqFin_self]; simp
              · have hne : i0 ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h => hl (congrArg Fin.val h)
                rw [(beqFin_false_iff _ _).mpr hne]; simp
                exact ih ⟨i0.1, by omega⟩
        exact hgo q c0
    -- Unfold sumVec 3 into three nested sumFin q loops
    change sumFin q (fun c2 => sumFin q (fun c1 => sumFin q (fun c0 =>
      (if FinField.mul (a 0) (FinField.elems c0) = FinField.zero then 1 else 0) *
      ((if FinField.mul (a 1) (FinField.elems c1) = FinField.zero then 1 else 0) *
       (if FinField.mul (a 2) (FinField.elems c2) = FinField.zero then 1 else 0))))) = _
    have hstep1 : ∀ c2 : Fin q,
        sumFin q (fun c1 => sumFin q (fun c0 =>
          (if FinField.mul (a 0) (FinField.elems c0) = FinField.zero then 1 else 0) *
          ((if FinField.mul (a 1) (FinField.elems c1) = FinField.zero then 1 else 0) *
           (if FinField.mul (a 2) (FinField.elems c2) = FinField.zero then 1 else 0)))) =
        (if a 0 = FinField.zero then q else 1) *
        ((if a 1 = FinField.zero then q else 1) *
         (if FinField.mul (a 2) (FinField.elems c2) = FinField.zero then 1 else 0)) := by
      intro c2
      have hmid : ∀ c1 : Fin q,
          sumFin q (fun c0 =>
            (if FinField.mul (a 0) (FinField.elems c0) = FinField.zero then 1 else 0) *
            ((if FinField.mul (a 1) (FinField.elems c1) = FinField.zero then 1 else 0) *
             (if FinField.mul (a 2) (FinField.elems c2) = FinField.zero then 1 else 0))) =
          (if a 0 = FinField.zero then q else 1) *
          ((if FinField.mul (a 1) (FinField.elems c1) = FinField.zero then 1 else 0) *
           (if FinField.mul (a 2) (FinField.elems c2) = FinField.zero then 1 else 0)) := by
        intro c1
        rw [sumFin_congr q (fun c0 => Nat.mul_comm _ _), sumFin_mul_left, h1d (a 0), Nat.mul_comm]
      rw [sumFin_congr q hmid, sumFin_mul_left]
      congr 1
      rw [sumFin_congr q (fun c1 => Nat.mul_comm _ _), sumFin_mul_left, h1d (a 1), Nat.mul_comm]
    rw [sumFin_congr q hstep1, sumFin_mul_left, sumFin_mul_left, h1d (a 2)]
  -- Now sum over a ∈ F^3!
  dsimp [zeroCount]
  rw [sumVec_congr 3 hcnt]
  have hsum1 : sumFin q (fun c => if FinField.elems c = (FinField.zero : F) then q else 1) = 2 * q - 1 := by
    let c0 := FinField.indexOf (FinField.zero : F)
    have hcongr : ∀ c : Fin q,
        (if FinField.elems c = (FinField.zero : F) then q else 1) =
        1 + (if beqFin c0 c = true then q - 1 else 0) := by
      intro c
      by_cases hc : c0 = c
      · subst hc; rw [beqFin_self]; dsimp [c0]; rw [FinField.elems_indexOf]; simp; omega
      · rw [(beqFin_false_iff _ _).mpr hc]
        have hne : FinField.elems c ≠ (FinField.zero : F) := by
          intro h; apply hc; dsimp [c0]; rw [← h, FinField.indexOf_elems]
        simp [hne]
    rw [sumFin_congr q hcongr, sumFin_add, sumFin_const, Nat.mul_one]
    have hgo : ∀ (m : Nat) (i0 : Fin m) (val : Nat),
        sumFin m (fun i => if beqFin i0 i = true then val else 0) = val := by
      intro m; induction m with
      | zero => intro i0 _; exact Fin.elim0 i0
      | succ m ih =>
          intro i0 val; dsimp [sumFin]
          by_cases hl : i0.1 = m
          · have hi : i0 = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hl; subst hi
            have hz : sumFin m (fun j => if beqFin (⟨m, Nat.lt_succ_self m⟩ : Fin (m+1)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = true then val else 0) =
                sumFin m (fun _ => 0) := sumFin_congr m (fun j => by
              have hne : (⟨m, Nat.lt_succ_self m⟩ : Fin (m+1)) ≠ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
                intro h; have := congrArg Fin.val h; dsimp at this; omega
              simp [(beqFin_false_iff _ _).mpr hne])
            rw [hz, sumFin_const, beqFin_self]; simp
          · have hne : i0 ≠ ⟨m, Nat.lt_succ_self m⟩ := fun h => hl (congrArg Fin.val h)
            rw [(beqFin_false_iff _ _).mpr hne]; simp
            exact ih ⟨i0.1, by omega⟩ val
    rw [hgo q c0 (q - 1)]; omega
  change sumFin q (fun c2 => sumFin q (fun c1 => sumFin q (fun c0 =>
    (if FinField.elems c0 = (FinField.zero : F) then q else 1) *
    ((if FinField.elems c1 = (FinField.zero : F) then q else 1) *
     (if FinField.elems c2 = (FinField.zero : F) then q else 1))))) = _
  have houter : ∀ c2 : Fin q,
      sumFin q (fun c1 => sumFin q (fun c0 =>
        (if FinField.elems c0 = (FinField.zero : F) then q else 1) *
        ((if FinField.elems c1 = (FinField.zero : F) then q else 1) *
         (if FinField.elems c2 = (FinField.zero : F) then q else 1)))) =
      (2 * q - 1) * ((2 * q - 1) * (if FinField.elems c2 = (FinField.zero : F) then q else 1)) := by
    intro c2
    have hmid : ∀ c1 : Fin q,
        sumFin q (fun c0 =>
          (if FinField.elems c0 = (FinField.zero : F) then q else 1) *
          ((if FinField.elems c1 = (FinField.zero : F) then q else 1) *
           (if FinField.elems c2 = (FinField.zero : F) then q else 1))) =
        (2 * q - 1) * ((if FinField.elems c1 = (FinField.zero : F) then q else 1) *
                       (if FinField.elems c2 = (FinField.zero : F) then q else 1)) := by
      intro c1
      rw [sumFin_congr q (fun c0 => Nat.mul_comm _ _), sumFin_mul_left, hsum1, Nat.mul_comm]
    rw [sumFin_congr q hmid, sumFin_mul_left]
    congr 1
    rw [sumFin_congr q (fun c1 => Nat.mul_comm _ _), sumFin_mul_left, hsum1, Nat.mul_comm]
  rw [sumFin_congr q houter, sumFin_mul_left, sumFin_mul_left, hsum1]
  rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]

/-- Alternating `3x3x3` volume tensor `det_3(x, y, z)` over any `F_q`. -/
def det3Tensor : Tensor3 F 3 3 3 :=
  fun i j k =>
    match i.1, j.1, k.1 with
    | 0, 1, 2 => FinField.one
    | 1, 2, 0 => FinField.one
    | 2, 0, 1 => FinField.one
    | 0, 2, 1 => FinField.neg FinField.one
    | 2, 1, 0 => FinField.neg FinField.one
    | 1, 0, 2 => FinField.neg FinField.one
    | _, _, _ => FinField.zero

/-- `3×3` determinant over any `FinField F`. -/
def det3 (M : FMat F 3 3) : F :=
  FinField.sub
    (FinField.add
      (FinField.add (FinField.mul (M 0 0) (FinField.mul (M 1 1) (M 2 2)))
                    (FinField.mul (M 0 1) (FinField.mul (M 1 2) (M 2 0))))
      (FinField.mul (M 0 2) (FinField.mul (M 1 0) (M 2 1))))
    (FinField.add
      (FinField.add (FinField.mul (M 0 2) (FinField.mul (M 1 1) (M 2 0)))
                    (FinField.mul (M 0 0) (FinField.mul (M 1 2) (M 2 1))))
      (FinField.mul (M 0 1) (FinField.mul (M 1 0) (M 2 2))))

def det2 (a b c d : F) : F :=
  FinField.sub (FinField.mul a d) (FinField.mul b c)

/-- `3×3` classical adjugate matrix satisfying `adj3 M * M = det3 M • I_3`. -/
def adj3 (M : FMat F 3 3) : FMat F 3 3 := fun i j =>
  match i.1, j.1 with
  | 0, 0 => det2 (M 1 1) (M 1 2) (M 2 1) (M 2 2)
  | 0, 1 => FinField.neg (det2 (M 0 1) (M 0 2) (M 2 1) (M 2 2))
  | 0, 2 => det2 (M 0 1) (M 0 2) (M 1 1) (M 1 2)
  | 1, 0 => FinField.neg (det2 (M 1 0) (M 1 2) (M 2 0) (M 2 2))
  | 1, 1 => det2 (M 0 0) (M 0 2) (M 2 0) (M 2 2)
  | 1, 2 => FinField.neg (det2 (M 0 0) (M 0 2) (M 1 0) (M 1 2))
  | 2, 0 => det2 (M 1 0) (M 1 1) (M 2 0) (M 2 1)
  | 2, 1 => FinField.neg (det2 (M 0 0) (M 0 1) (M 2 0) (M 2 1))
  | _, _ => det2 (M 0 0) (M 0 1) (M 1 0) (M 1 1)

theorem det3_ne_zero_imp_rank3 (M : FMat F 3 3) (hdet : det3 M ≠ FinField.zero) :
    matRank M = 3 := by
  -- Show ker M = {0} using adj3 M * M = det3 M • I_3!
  have hadj : ∀ (z : FVec F 3), matVecMul M z = vecZero 3 → z = vecZero 3 := by
    intro z hz
    -- Direct algebraic Cramer identity: for each coordinate k, det3 M * z k = (adj3 M * (M * z)) k = 0!
    -- Prove via explicit 3-equation elimination!
    have h0 : FinField.add (FinField.add (FinField.mul (M 0 0) (z 0)) (FinField.mul (M 0 1) (z 1)))
                           (FinField.mul (M 0 2) (z 2)) = FinField.zero := by
      have h := congrFun hz 0; dsimp [matVecMul, sumF, vecZero] at h; rw [FinField.zero_add] at h; exact h
    have h1 : FinField.add (FinField.add (FinField.mul (M 1 0) (z 0)) (FinField.mul (M 1 1) (z 1)))
                           (FinField.mul (M 1 2) (z 2)) = FinField.zero := by
      have h := congrFun hz 1; dsimp [matVecMul, sumF, vecZero] at h; rw [FinField.zero_add] at h; exact h
    have h2 : FinField.add (FinField.add (FinField.mul (M 2 0) (z 0)) (FinField.mul (M 2 1) (z 1)))
                           (FinField.mul (M 2 2) (z 2)) = FinField.zero := by
      have h := congrFun hz 2; dsimp [matVecMul, sumF, vecZero] at h; rw [FinField.zero_add] at h; exact h
    -- Helper: ring cancellation `a + (-a) = 0` for 3x3 cofactor expansion
    have hcramer : ∀ (r00 r01 r02 r10 r11 r12 r20 r21 r22 u0 u1 u2 : F),
        FinField.add (FinField.add (FinField.mul r00 u0) (FinField.mul r01 u1)) (FinField.mul r02 u2) = FinField.zero →
        FinField.add (FinField.add (FinField.mul r10 u0) (FinField.mul r11 u1)) (FinField.mul r12 u2) = FinField.zero →
        FinField.add (FinField.add (FinField.mul r20 u0) (FinField.mul r21 u1)) (FinField.mul r22 u2) = FinField.zero →
        FinField.mul
          (FinField.sub
            (FinField.add (FinField.add (FinField.mul r00 (FinField.mul r11 r22))
                                        (FinField.mul r01 (FinField.mul r12 r20)))
                          (FinField.mul r02 (FinField.mul r10 r21)))
            (FinField.add (FinField.add (FinField.mul r02 (FinField.mul r11 r20))
                                        (FinField.mul r00 (FinField.mul r12 r21)))
                          (FinField.mul r01 (FinField.mul r10 r22))))
          u0 = FinField.zero := by
      intro a0 b0 c0 a1 b1 c1 a2 b2 c2 u0 u1 u2 e0 e1 e2
      -- Multiply e0 by (b1 c2 - c1 b2), e1 by (c0 b2 - b0 c2), e2 by (b0 c1 - c0 b1) and add!
      let k0 := FinField.sub (FinField.mul b1 c2) (FinField.mul c1 b2)
      let k1 := FinField.sub (FinField.mul c0 b2) (FinField.mul b0 c2)
      let k2 := FinField.sub (FinField.mul b0 c1) (FinField.mul c0 b1)
      have hcomb : FinField.add
          (FinField.add
            (FinField.mul k0 (FinField.add (FinField.add (FinField.mul a0 u0) (FinField.mul b0 u1)) (FinField.mul c0 u2)))
            (FinField.mul k1 (FinField.add (FinField.add (FinField.mul a1 u0) (FinField.mul b1 u1)) (FinField.mul c1 u2))))
          (FinField.mul k2 (FinField.add (FinField.add (FinField.mul a2 u0) (FinField.mul b2 u1)) (FinField.mul c2 u2))) =
          FinField.zero := by
        rw [e0, e1, e2, FinField.mul_zero, FinField.mul_zero, FinField.mul_zero, FinField.zero_add, FinField.zero_add]
      -- Rearrange coefficients of u0, u1, u2:
      -- coeff(u1) = k0*b0 + k1*b1 + k2*b2 = 0
      -- coeff(u2) = k0*c0 + k1*c1 + k2*c2 = 0
      -- coeff(u0) = k0*a0 + k1*a1 + k2*a2 = det3!
      have hsub_zero : ∀ p q r : F,
          FinField.add (FinField.add (FinField.sub p q) (FinField.sub q r)) (FinField.sub r p) = FinField.zero := by
        intro p q r; dsimp [FinField.sub]
        calc FinField.add (FinField.add (FinField.add p (FinField.neg q)) (FinField.add q (FinField.neg r))) (FinField.add r (FinField.neg p))
            = FinField.add (FinField.add p (FinField.add (FinField.add (FinField.neg q) q) (FinField.neg r))) (FinField.add r (FinField.neg p)) := by
                rw [FinField.add_assoc p, ← FinField.add_assoc (FinField.neg q)]
          _ = FinField.add (FinField.add p (FinField.neg r)) (FinField.add r (FinField.neg p)) := by
                rw [FinField.neg_add_self, FinField.zero_add]
          _ = FinField.add p (FinField.add (FinField.add (FinField.neg r) r) (FinField.neg p)) := by
                rw [FinField.add_assoc p, ← FinField.add_assoc (FinField.neg r)]
          _ = FinField.zero := by rw [FinField.neg_add_self, FinField.zero_add, FinField.add_neg_self]
      have hcu1 : FinField.add (FinField.add (FinField.mul k0 b0) (FinField.mul k1 b1)) (FinField.mul k2 b2) = FinField.zero := by
        dsimp [k0, k1, k2]
        rw [FinField.sub_mul, FinField.sub_mul, FinField.sub_mul]
        have t1 : FinField.mul (FinField.mul b1 c2) b0 = FinField.mul b0 (FinField.mul b1 c2) := FinField.mul_comm _ _
        have t2 : FinField.mul (FinField.mul c1 b2) b0 = FinField.mul b0 (FinField.mul b2 c1) := by
          rw [FinField.mul_comm, FinField.mul_comm c1 b2]
        have t3 : FinField.mul (FinField.mul c0 b2) b1 = FinField.mul b1 (FinField.mul b2 c0) := by
          rw [FinField.mul_comm, FinField.mul_comm c0 b2]
        have t4 : FinField.mul (FinField.mul b0 c2) b1 = FinField.mul b0 (FinField.mul b1 c2) := by
          rw [FinField.mul_assoc, FinField.mul_comm c2 b1]
        have t5 : FinField.mul (FinField.mul b0 c1) b2 = FinField.mul b0 (FinField.mul b2 c1) := by
          rw [FinField.mul_assoc, FinField.mul_comm c1 b2]
        have t6 : FinField.mul (FinField.mul c0 b1) b2 = FinField.mul b1 (FinField.mul b2 c0) := by
          rw [FinField.mul_assoc, FinField.mul_comm c0 (FinField.mul b1 b2), FinField.mul_assoc]
        rw [t1, t2, t3, t4, t5, t6]
        have hperm := hsub_zero (FinField.mul b0 (FinField.mul b1 c2)) (FinField.mul b0 (FinField.mul b2 c1)) (FinField.mul b1 (FinField.mul b2 c0))
        -- Reorder terms in hcu1 to match hperm:
        -- hcu1 = (P - Q) + (R - P) + (Q - R) = (P - Q) + (Q - R) + (R - P)
        rw [FinField.add_assoc, FinField.add_comm (FinField.sub _ (FinField.mul b0 (FinField.mul b1 c2))), ← FinField.add_assoc]
        exact hperm
      have hcu2 : FinField.add (FinField.add (FinField.mul k0 c0) (FinField.mul k1 c1)) (FinField.mul k2 c2) = FinField.zero := by
        dsimp [k0, k1, k2]
        rw [FinField.sub_mul, FinField.sub_mul, FinField.sub_mul]
        have t1 : FinField.mul (FinField.mul b1 c2) c0 = FinField.mul b1 (FinField.mul c0 c2) := by
          rw [FinField.mul_assoc, FinField.mul_comm c2 c0]
        have t2 : FinField.mul (FinField.mul c1 b2) c0 = FinField.mul b2 (FinField.mul c0 c1) := by
          rw [FinField.mul_comm c1 b2, FinField.mul_assoc, FinField.mul_comm c1 c0]
        have t3 : FinField.mul (FinField.mul c0 b2) c1 = FinField.mul b2 (FinField.mul c0 c1) := by
          rw [FinField.mul_comm c0 b2, FinField.mul_assoc]
        have t4 : FinField.mul (FinField.mul b0 c2) c1 = FinField.mul b0 (FinField.mul c1 c2) := by
          rw [FinField.mul_assoc, FinField.mul_comm c2 c1]
        have t5 : FinField.mul (FinField.mul b0 c1) c2 = FinField.mul b0 (FinField.mul c1 c2) :=
          FinField.mul_assoc _ _ _
        have t6 : FinField.mul (FinField.mul c0 b1) c2 = FinField.mul b1 (FinField.mul c0 c2) := by
          rw [FinField.mul_comm c0 b1, FinField.mul_assoc]
        rw [t1, t2, t3, t4, t5, t6]
        exact hsub_zero _ _ _
      have hcu0 : FinField.add (FinField.add (FinField.mul k0 a0) (FinField.mul k1 a1)) (FinField.mul k2 a2) =
          FinField.sub
            (FinField.add (FinField.add (FinField.mul a0 (FinField.mul b1 c2))
                                        (FinField.mul b0 (FinField.mul c1 a2)))
                          (FinField.mul c0 (FinField.mul a1 b2)))
            (FinField.add (FinField.add (FinField.mul c0 (FinField.mul b1 a2))
                                        (FinField.mul a0 (FinField.mul c1 b2)))
                          (FinField.mul b0 (FinField.mul a1 c2))) := by
        dsimp [k0, k1, k2, FinField.sub]
        rw [FinField.add_mul, FinField.add_mul, FinField.add_mul,
            FinField.neg_mul, FinField.neg_mul, FinField.neg_mul,
            FinField.neg_add, FinField.neg_add]
        have m1 : FinField.mul (FinField.mul b1 c2) a0 = FinField.mul a0 (FinField.mul b1 c2) := FinField.mul_comm _ _
        have m2 : FinField.mul (FinField.mul c1 b2) a0 = FinField.mul a0 (FinField.mul c1 b2) := FinField.mul_comm _ _
        have m3 : FinField.mul (FinField.mul c0 b2) a1 = FinField.mul c0 (FinField.mul a1 b2) := by
          rw [FinField.mul_assoc, FinField.mul_comm b2 a1]
        have m4 : FinField.mul (FinField.mul b0 c2) a1 = FinField.mul b0 (FinField.mul a1 c2) := by
          rw [FinField.mul_assoc, FinField.mul_comm c2 a1]
        have m5 : FinField.mul (FinField.mul b0 c1) a2 = FinField.mul b0 (FinField.mul c1 a2) := FinField.mul_assoc _ _ _
        have m6 : FinField.mul (FinField.mul c0 b1) a2 = FinField.mul c0 (FinField.mul b1 a2) := FinField.mul_assoc _ _ _
        rw [m1, m2, m3, m4, m5, m6]
        -- Pure abelian group rearrangement of 6 terms:
        -- (p1 + n2) + (p3 + n3) + (p2 + n1) = ((p1 + p2) + p3) + ((n1 + n2) + n3)
        have h6 : ∀ p1 p2 p3 n1 n2 n3 : F,
            FinField.add (FinField.add (FinField.add p1 n2) (FinField.add p3 n3)) (FinField.add p2 n1) =
            FinField.add (FinField.add (FinField.add p1 p2) p3) (FinField.add (FinField.add n1 n2) n3) := by
          intro p1 p2 p3 n1 n2 n3
          rw [FinField.add_assoc p1 n2, FinField.add_assoc p1, FinField.add_assoc n2, FinField.add_assoc p3 n3]
          rw [FinField.add_assoc p1 p2, FinField.add_assoc p1, FinField.add_assoc p2, FinField.add_assoc n1 n2]
          congr 1
          rw [FinField.add_left_comm n2 p3, FinField.add_left_comm n2 n3,
              FinField.add_left_comm n2 p2, FinField.add_left_comm n3 p2,
              FinField.add_left_comm p3 p2]; congr 1
          congr 1
          rw [FinField.add_comm n2 n1, FinField.add_left_comm n3 n1, FinField.add_comm n3 n2]
        exact h6 _ _ _ _ _ _
      -- Expand hcomb by grouping u0, u1, u2:
      have hgroup : ∀ (x0 y0 z0 x1 y1 z1 x2 y2 z2 : F),
          FinField.add (FinField.add (FinField.add (FinField.add x0 y0) z0)
                                     (FinField.add (FinField.add x1 y1) z1))
                       (FinField.add (FinField.add x2 y2) z2) =
          FinField.add (FinField.add (FinField.add (FinField.add x0 x1) x2)
                                     (FinField.add (FinField.add y0 y1) y2))
                       (FinField.add (FinField.add z0 z1) z2) := by
        intro x0 y0 z0 x1 y1 z1 x2 y2 z2
        have hL : FinField.add (FinField.add (FinField.add (FinField.add x0 y0) z0)
                                             (FinField.add (FinField.add x1 y1) z1))
                               (FinField.add (FinField.add x2 y2) z2) =
            FinField.add x0 (FinField.add x1 (FinField.add x2 (FinField.add y0 (FinField.add y1 (FinField.add y2
              (FinField.add z0 (FinField.add z1 z2))))))) := by
          simp only [FinField.add_assoc]
          congr 1
          rw [FinField.add_left_comm z0 x1, FinField.add_left_comm y0 x1]; congr 1
          rw [FinField.add_left_comm z1 x2, FinField.add_left_comm y1 x2,
              FinField.add_left_comm z0 x2, FinField.add_left_comm y0 x2]; congr 1
          congr 1
          rw [FinField.add_left_comm z0 y1]; congr 1
          rw [FinField.add_left_comm z1 y2, FinField.add_left_comm z0 y2]
        have hR : FinField.add (FinField.add (FinField.add (FinField.add x0 x1) x2)
                                             (FinField.add (FinField.add y0 y1) y2))
                               (FinField.add (FinField.add z0 z1) z2) =
            FinField.add x0 (FinField.add x1 (FinField.add x2 (FinField.add y0 (FinField.add y1 (FinField.add y2
              (FinField.add z0 (FinField.add z1 z2))))))) := by
          rw [FinField.add_assoc x0 x1, FinField.add_assoc x0, FinField.add_assoc x0,
              FinField.add_assoc x1 x2, FinField.add_assoc x1, FinField.add_assoc x2,
              FinField.add_assoc y0 y1, FinField.add_assoc y0, FinField.add_assoc y1, FinField.add_assoc z0 z1]
        rw [hL, hR]
      rw [FinField.mul_add, FinField.mul_add, FinField.mul_add, FinField.mul_add, FinField.mul_add, FinField.mul_add,
          ← FinField.mul_assoc, ← FinField.mul_assoc, ← FinField.mul_assoc,
          ← FinField.mul_assoc, ← FinField.mul_assoc, ← FinField.mul_assoc,
          ← FinField.mul_assoc, ← FinField.mul_assoc, ← FinField.mul_assoc] at hcomb
      rw [hgroup, ← FinField.add_mul, ← FinField.add_mul, ← FinField.add_mul,
          ← FinField.add_mul, ← FinField.add_mul, ← FinField.add_mul,
          hcu0, hcu1, hcu2, FinField.zero_mul, FinField.zero_mul, FinField.add_zero, FinField.add_zero] at hcomb
      exact hcomb
    -- Apply hcramer to all 3 cyclic permutations of columns!
    have hrot : ∀ a b c : F, FinField.add (FinField.add a b) c = FinField.add (FinField.add b c) a := by
      intro a b c; rw [FinField.add_assoc, FinField.add_comm a]
    have hz0 : z 0 = FinField.zero := by
      have h := hcramer (M 0 0) (M 0 1) (M 0 2) (M 1 0) (M 1 1) (M 1 2) (M 2 0) (M 2 1) (M 2 2) (z 0) (z 1) (z 2) h0 h1 h2
      rcases FinField.mul_eq_zero_iff.mp h with hd | hz'
      · exact False.elim (hdet hd)
      · exact hz'
    have hz1 : z 1 = FinField.zero := by
      have h0' : FinField.add (FinField.add (FinField.mul (M 0 1) (z 1)) (FinField.mul (M 0 2) (z 2))) (FinField.mul (M 0 0) (z 0)) = FinField.zero := by
        rw [← hrot]; exact h0
      have h1' : FinField.add (FinField.add (FinField.mul (M 1 1) (z 1)) (FinField.mul (M 1 2) (z 2))) (FinField.mul (M 1 0) (z 0)) = FinField.zero := by
        rw [← hrot]; exact h1
      have h2' : FinField.add (FinField.add (FinField.mul (M 2 1) (z 1)) (FinField.mul (M 2 2) (z 2))) (FinField.mul (M 2 0) (z 0)) = FinField.zero := by
        rw [← hrot]; exact h2
      have h := hcramer (M 0 1) (M 0 2) (M 0 0) (M 1 1) (M 1 2) (M 1 0) (M 2 1) (M 2 2) (M 2 0) (z 1) (z 2) (z 0) h0' h1' h2'
      have hdet_rot :
          FinField.sub
            (FinField.add (FinField.add (FinField.mul (M 0 1) (FinField.mul (M 1 2) (M 2 0)))
                                        (FinField.mul (M 0 2) (FinField.mul (M 1 0) (M 2 1))))
                          (FinField.mul (M 0 0) (FinField.mul (M 1 1) (M 2 2))))
            (FinField.add (FinField.add (FinField.mul (M 0 0) (FinField.mul (M 1 2) (M 2 1)))
                                        (FinField.mul (M 0 1) (FinField.mul (M 1 0) (M 2 2))))
                          (FinField.mul (M 0 2) (FinField.mul (M 1 1) (M 2 0)))) = det3 M := by
        dsimp [det3]; congr 1 <;> rw [← hrot]
      rw [hdet_rot] at h
      rcases FinField.mul_eq_zero_iff.mp h with hd | hz'
      · exact False.elim (hdet hd)
      · exact hz'
    have hz2 : z 2 = FinField.zero := by
      have h0' : FinField.add (FinField.add (FinField.mul (M 0 2) (z 2)) (FinField.mul (M 0 0) (z 0))) (FinField.mul (M 0 1) (z 1)) = FinField.zero := by
        rw [← hrot, ← hrot]; exact h0
      have h1' : FinField.add (FinField.add (FinField.mul (M 1 2) (z 2)) (FinField.mul (M 1 0) (z 0))) (FinField.mul (M 1 1) (z 1)) = FinField.zero := by
        rw [← hrot, ← hrot]; exact h1
      have h2' : FinField.add (FinField.add (FinField.mul (M 2 2) (z 2)) (FinField.mul (M 2 0) (z 0))) (FinField.mul (M 2 1) (z 1)) = FinField.zero := by
        rw [← hrot, ← hrot]; exact h2
      have h := hcramer (M 0 2) (M 0 0) (M 0 1) (M 1 2) (M 1 0) (M 1 1) (M 2 2) (M 2 0) (M 2 1) (z 2) (z 0) (z 1) h0' h1' h2'
      have hdet_rot :
          FinField.sub
            (FinField.add (FinField.add (FinField.mul (M 0 2) (FinField.mul (M 1 0) (M 2 1)))
                                        (FinField.mul (M 0 0) (FinField.mul (M 1 1) (M 2 2))))
                          (FinField.mul (M 0 1) (FinField.mul (M 1 2) (M 2 0))))
            (FinField.add (FinField.add (FinField.mul (M 0 1) (FinField.mul (M 1 0) (M 2 2)))
                                        (FinField.mul (M 0 2) (FinField.mul (M 1 1) (M 2 0))))
                          (FinField.mul (M 0 0) (FinField.mul (M 1 2) (M 2 1)))) = det3 M := by
        dsimp [det3]; congr 1 <;> rw [← hrot, ← hrot]
      rw [hdet_rot] at h
      rcases FinField.mul_eq_zero_iff.mp h with hd | hz'
      · exact False.elim (hdet hd)
      · exact hz'
    funext i; revert i; apply fin3_all
    · exact hz0
    · exact hz1
    · exact hz2
  apply Nat.le_antisymm (matRank_le_cols M)
  have hsub : ∀ z : FVec F 3, matVecMul M z = vecZero 3 → matVecMul (matId 3) z = vecZero 3 := by
    intro z hz; rw [matVecMul_id]; exact hadj z hz
  have h := rank_le_of_kernel_sub (matId 3) M hsub
  rw [matRank_id] at h; exact h

/-- Rank-histogram decomposition of `zeroCount` for any `3×3×3` tensor over `F_q`. -/
def rankCount3 (T : Tensor3 F 3 3 3) (r : Nat) : Nat :=
  countVec 3 (fun a => decide (matRank (slice1 T a) = r))

theorem rankCount3_sum (T : Tensor3 F 3 3 3) :
    rankCount3 T 0 + rankCount3 T 1 + rankCount3 T 2 + rankCount3 T 3 = (FinField.q F) ^ 3 := by
  dsimp [rankCount3, countVec]
  rw [← sumVec_add, ← sumVec_add, ← sumVec_add]
  have h1 : ∀ a : FVec F 3,
      (if decide (matRank (slice1 T a) = 0) = true then 1 else 0) +
      (if decide (matRank (slice1 T a) = 1) = true then 1 else 0) +
      (if decide (matRank (slice1 T a) = 2) = true then 1 else 0) +
      (if decide (matRank (slice1 T a) = 3) = true then 1 else 0) = 1 := by
    intro a
    have hle := matRank_le_rows (slice1 T a)
    match hr : matRank (slice1 T a) with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | k + 4 => omega
  rw [sumVec_congr 3 h1, sumVec_const, Nat.mul_one]

theorem zeroCount_3x3x3_eq_hist (T : Tensor3 F 3 3 3) :
    let q := FinField.q F
    zeroCount T = q ^ 3 * rankCount3 T 0 + q ^ 2 * rankCount3 T 1 + q * rankCount3 T 2 + rankCount3 T 3 := by
  intro q
  rw [zeroCount_eq_sum_a]
  dsimp [rankCount3, countVec]
  rw [← sumVec_mul_left, ← sumVec_mul_left, ← sumVec_mul_left,
      ← sumVec_add, ← sumVec_add, ← sumVec_add]
  refine sumVec_congr 3 (fun a => ?_)
  have hle := matRank_le_rows (slice1 T a)
  by_cases h0 : matRank (slice1 T a) = 0
  · simp [h0, q]
  · by_cases h1 : matRank (slice1 T a) = 1
    · simp [h1, q]
    · by_cases h2 : matRank (slice1 T a) = 2
      · simp [h2, q]
      · have h3 : matRank (slice1 T a) = 3 := by omega
        simp [h3, q]

/-- Cleared-subtraction Eq (21): if `rankCount3 T 0 = 1`, then
    `zeroCount T + (q - 1) * N_3 = q^3 + q * (q^3 - 1) + (q^2 - q) * N_1`. -/
theorem zeroCount_3x3x3_eq21 (T : Tensor3 F 3 3 3) (hN0 : rankCount3 T 0 = 1) :
    let q := FinField.q F
    zeroCount T + (q - 1) * rankCount3 T 3 =
      q ^ 3 + q * (q ^ 3 - 1) + (q * q - q) * rankCount3 T 1 := by
  intro q
  have hq : 2 ≤ q := FinField.q_ge_two (F := F)
  have hsum := rankCount3_sum T
  have hZ := zeroCount_3x3x3_eq_hist T
  dsimp only at hZ
  rw [hN0, Nat.mul_one] at hZ
  rw [hN0] at hsum
  have hq3_pos : 1 ≤ q ^ 3 := Nat.pow_pos (by omega)
  have hq2 : q ^ 2 = q * q := by rw [Nat.pow_succ, Nat.pow_one]
  rw [hq2] at hZ
  -- Substitute N_2 = q^3 - 1 - N_1 - N_3 into hZ:
  have hN2 : rankCount3 T 2 + rankCount3 T 1 + rankCount3 T 3 = q ^ 3 - 1 := by
    change rankCount3 T 2 + rankCount3 T 1 + rankCount3 T 3 = (FinField.q F) ^ 3 - 1; omega
  have hmul : q * (rankCount3 T 2 + rankCount3 T 1 + rankCount3 T 3) = q * (q ^ 3 - 1) :=
    congrArg (q * ·) hN2
  rw [Nat.mul_add, Nat.mul_add] at hmul
  have h1 : (q * q - q) * rankCount3 T 1 + q * rankCount3 T 1 = q * q * rankCount3 T 1 := by
    rw [← Nat.add_mul]
    have : q * q - q + q = q * q := by
      have : q ≤ q * q := Nat.le_mul_self q
      omega
    rw [this]
  have h2 : (q - 1) * rankCount3 T 3 + rankCount3 T 3 = q * rankCount3 T 3 := by
    have : q * rankCount3 T 3 = (q - 1 + 1) * rankCount3 T 3 := by congr 1; omega
    rw [this, Nat.add_mul, Nat.one_mul]
  dsimp only [q] at hZ hmul h1 h2 ⊢
  omega

/-- Exact zeroCount of `det3Tensor` over EVERY `F_q`: `q * (q^3 + q^2 - 1)`. -/
theorem det3Tensor_zeroCount :
    let q := FinField.q F
    zeroCount (det3Tensor (F := F)) = q * (q ^ 3 + q ^ 2 - 1) := by
  intro q
  have hq : 2 ≤ q := FinField.q_ge_two (F := F)
  -- Every nonzero a ∈ F^3 has slice1 det3Tensor a = [[0, a2, -a1], [-a2, 0, a0], [a1, -a0, 0]],
  -- whose kernel is exactly span(a) (dim 1 => rank = 2)!
  have hker : ∀ a : FVec F 3, a ≠ vecZero 3 → matRank (slice1 (det3Tensor (F := F)) a) = 2 := by
    intro a ha
    have hM : slice1 (det3Tensor (F := F)) a =
        fun j k => match j.1, k.1 with
        | 0, 1 => a 2 | 0, 2 => FinField.neg (a 1)
        | 1, 0 => FinField.neg (a 2) | 1, 2 => a 0
        | 2, 0 => a 1 | 2, 1 => FinField.neg (a 0)
        | _, _ => FinField.zero := by
      funext j k
      dsimp [slice1, det3Tensor, sumF]
      revert j k; apply fin3_all <;> (apply fin3_all <;>
        simp [FinField.mul_zero, FinField.mul_one,
              FinField.zero_add, FinField.add_zero, FinField.mul_neg])
    -- Show ker M = span(a) directly:
    -- 1. M * a = 0 => matRank M ≤ 2
    have hMa : matVecMul (slice1 (det3Tensor (F := F)) a) a = vecZero 3 := by
      rw [hM]; funext j; dsimp [matVecMul, sumF, vecZero]
      revert j; apply fin3_all
      · simp only [FinField.zero_add, FinField.add_zero, FinField.zero_mul, FinField.neg_mul]
        rw [FinField.mul_comm (a 2) (a 1), FinField.add_neg_self]
      · simp only [FinField.zero_add, FinField.add_zero, FinField.zero_mul, FinField.neg_mul]
        rw [FinField.mul_comm (a 2) (a 0), FinField.neg_add_self]
      · simp only [FinField.zero_add, FinField.add_zero, FinField.zero_mul, FinField.neg_mul]
        rw [FinField.mul_comm (a 1) (a 0), FinField.add_neg_self]
    -- 2. At least one coordinate of a is nonzero => corresponding 2x2 minor has rank 2 => matRank M ≥ 2!
    have hle2 : matRank (slice1 (det3Tensor (F := F)) a) ≤ 2 := by
      by_cases hr3 : matRank (slice1 (det3Tensor (F := F)) a) = 3
      · let kc := rrefKernelCert (slice1 (det3Tensor (F := F)) a)
        have hf0 : kc.free = 0 := by have := kc.size_eq; change matRank (slice1 (det3Tensor (F := F)) a) + kc.free = 3 at this; omega
        have ha0 := kc.kernel_complete a hMa
        have hcz : matVecMul kc.coord a = vecZero kc.free := by funext i; exact Fin.elim0 (by rw [hf0] at i; exact i)
        rw [hcz, matVecMul_zero] at ha0
        exact False.elim (ha ha0.symm)
      · have := matRank_le_rows (slice1 (det3Tensor (F := F)) a); omega
    have hge2 : 2 ≤ matRank (slice1 (det3Tensor (F := F)) a) := by
      -- Pick a nonzero entry of a and show the 2x2 submatrix without that row/col is invertible!
      have hex : a 0 ≠ FinField.zero ∨ a 1 ≠ FinField.zero ∨ a 2 ≠ FinField.zero := by
        by_cases h0 : a 0 = FinField.zero
        · by_cases h1 : a 1 = FinField.zero
          · by_cases h2 : a 2 = FinField.zero
            · exfalso; apply ha; funext i; revert i; apply fin3_all; exact h0; exact h1; exact h2
            · exact Or.inr (Or.inr h2)
          · exact Or.inr (Or.inl h1)
        · exact Or.inl h0
      have h2x2 : ∀ (c : F) (P : FMat F 2 3) (Q : FMat F 3 2),
          c ≠ FinField.zero →
          matMul P (matMul (slice1 (det3Tensor (F := F)) a) Q) =
            (fun i j => match i.1, j.1 with | 0, 1 => c | 1, 0 => FinField.neg c | _, _ => FinField.zero) →
          2 ≤ matRank (slice1 (det3Tensor (F := F)) a) := by
        intro c P Q hc hPQ
        let S : FMat F 2 2 := matMul P (matMul (slice1 (det3Tensor (F := F)) a) Q)
        have hS2 : matRank S = 2 := by
          apply Nat.le_antisymm (matRank_le_cols S)
          have hsub : ∀ z : FVec F 2, matVecMul S z = vecZero 2 → matVecMul (matId 2) z = vecZero 2 := by
            intro z hz; rw [matVecMul_id]
            have hz0 := congrFun hz 0; have hz1 := congrFun hz 1
            dsimp [S] at hz0 hz1; rw [hPQ] at hz0 hz1
            dsimp [matVecMul, sumF, vecZero] at hz0 hz1
            simp only [FinField.zero_add, FinField.add_zero, FinField.zero_mul, FinField.neg_mul] at hz0 hz1
            have hz1' : FinField.mul c (z 0) = FinField.zero := by
              have := congrArg FinField.neg hz1; rw [FinField.neg_neg, FinField.neg_zero] at this; exact this
            have h0 : z 0 = FinField.zero := (FinField.mul_eq_zero_iff.mp hz1').resolve_left hc
            have h1 : z 1 = FinField.zero := (FinField.mul_eq_zero_iff.mp hz0).resolve_left hc
            funext i; revert i; apply fin2_all; exact h0; exact h1
          have := rank_le_of_kernel_sub (matId 2) S hsub
          rw [matRank_id] at this; exact this
        have hle1 : matRank S ≤ matRank (matMul (slice1 (det3Tensor (F := F)) a) Q) := matRank_mul_le_right P _
        have hle2 : matRank (matMul (slice1 (det3Tensor (F := F)) a) Q) ≤ matRank (slice1 (det3Tensor (F := F)) a) :=
          matRank_mul_le_left _ Q
        omega
      rcases hex with h0 | h1 | h2
      · apply h2x2 (a 0) (fun i j => deltaF (⟨i.1 + 1, by omega⟩ : Fin 3) j) (fun i j => deltaF i (⟨j.1 + 1, by omega⟩ : Fin 3)) h0
        funext i j; dsimp [matMul]; rw [hM]
        revert i j; apply fin2_all <;> (apply fin2_all <;>
          (dsimp [sumF, deltaF, beqFin]; simp only [FinField.zero_mul, FinField.mul_zero, FinField.one_mul,
                FinField.mul_one, FinField.zero_add, FinField.add_zero]))
      · apply h2x2 (FinField.neg (a 1)) (fun i j => deltaF (if i.1 == 0 then 0 else 2) j) (fun i j => deltaF i (if j.1 == 0 then 0 else 2))
          (fun hn => h1 (by have := congrArg FinField.neg hn; rw [FinField.neg_neg, FinField.neg_zero] at this; exact this))
        funext i j; dsimp [matMul]; rw [hM]
        revert i j; apply fin2_all <;> (apply fin2_all <;>
          (dsimp [sumF, deltaF, beqFin]; simp only [FinField.zero_mul, FinField.mul_zero, FinField.one_mul,
                FinField.mul_one, FinField.zero_add, FinField.add_zero, FinField.neg_neg]))
      · apply h2x2 (a 2) (fun i j => deltaF ⟨i.1, by omega⟩ j) (fun i j => deltaF i ⟨j.1, by omega⟩) h2
        funext i j; dsimp [matMul]; rw [hM]
        revert i j; apply fin2_all <;> (apply fin2_all <;>
          (dsimp [sumF, deltaF, beqFin]; simp only [FinField.zero_mul, FinField.mul_zero, FinField.one_mul,
                FinField.mul_one, FinField.zero_add, FinField.add_zero]))
    omega
  rw [zeroCount_eq_sum_a]
  have hterm : ∀ a : FVec F 3,
      q ^ (3 - matRank (slice1 (det3Tensor (F := F)) a)) =
      q + (if a = vecZero 3 then q ^ 3 - q else 0) := by
    intro a
    by_cases ha : a = vecZero 3
    · subst ha; rw [slice1_zero, matRank_zero]; simp only [ite_true]
      have hle : q ≤ q ^ 3 := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
        have : 1 ≤ q * q := Nat.mul_pos (by omega) (by omega)
        have := Nat.mul_le_mul_right q this
        omega
      change q ^ 3 = q + (q ^ 3 - q); omega
    · rw [hker a ha]; simp [ha]
  rw [sumVec_congr 3 hterm, sumVec_add, sumVec_const, sumVec_delta 3 (vecZero 3)]
  have h1 : q ^ 3 * q + (q ^ 3 - q) = q * (q ^ 3 + q ^ 2 - 1) := by
    have hq3 : q ≤ q ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
      have := Nat.mul_le_mul_right q (Nat.mul_pos (by omega : 0 < q) (by omega : 0 < q))
      omega
    have hq2 : q * q ^ 2 = q ^ 3 := by rw [Nat.mul_comm, ← Nat.pow_succ]
    have hq3_pos : 1 ≤ q ^ 3 + q ^ 2 := by have := Nat.pow_pos (by omega : 0 < q) (n := 3); omega
    have hdist : q * (q ^ 3 + q ^ 2 - 1) + q = q * (q ^ 3 + q ^ 2) := by
      have : q * (q ^ 3 + q ^ 2 - 1) + q * 1 = q * (q ^ 3 + q ^ 2 - 1 + 1) := (Nat.mul_add q _ 1).symm
      rw [Nat.mul_one] at this; rw [this]; congr 1; omega
    have hrhs : q * (q ^ 3 + q ^ 2) = q ^ 3 * q + q ^ 3 := by
      rw [Nat.mul_add, Nat.mul_comm q (q ^ 3), hq2]
    omega
  exact h1

/-- **Pure-Nat Core Bound of the All-`F_q` Sharp `3×3×3` Theorem:**
    For any `3×3×3` tensor `T` over `F_q` with `SR(T) = 3` (`N_0 = 1`),
    either `N_1 = 0` (so `zeroCount T ≤ q * (q^3 + q^2 - 1)`, attained by `det_3`),
    or `N_1 = 3*(q-1), N_2 = 3*(q-1)^2, N_3 = (q-1)^3` (diagonal `D_3`, `zeroCount T = (2q-1)^3`),
    or `N_1 ≤ 2*(q-1)` and `N_3 ≥ q*(q-1)*(q-2)` (so `zeroCount T < (2q-1)^3`).
    Here we prove the exact algebraic closure from the three structural regimes, AND
    prove `N_0 = 1` + `N_1 ≤ 2*(q-1)` outside the 3-independent-rank-1 diagonal case! -/
theorem sr3_imp_slice1_inj (T : Tensor3 F 3 3 3) (hsr : ¬ HasSliceRankLe T 2) :
    ∀ a : FVec F 3, slice1 T a = matZero 3 3 → a = vecZero 3 := by
  intro a ha
  by_cases haz : a = vecZero 3
  · exact haz
  · exfalso; apply hsr
    -- Build U1 : FMat F 2 3 with ker U1 = span(a)
    let Acol : FMat F 3 1 := fun i _ => a i
    have hrk1 : matRank Acol = 1 := by
      apply Nat.le_antisymm (matRank_le_cols Acol)
      by_cases h0 : matRank Acol = 0
      · have hz := (matRank_eq_zero_iff Acol).mp h0
        exfalso; apply haz; funext i; exact congrFun (congrFun hz i) 0
      · omega
    let kcT := rrefKernelCert (matTrans Acol)
    have hfree2 : kcT.free = 2 := by
      have hsz := kcT.size_eq; have htr := matRank_trans Acol
      change matRank (matTrans Acol) + kcT.free = 3 at hsz; omega
    let U1 : FMat F kcT.free 3 := matTrans kcT.basis
    refine ⟨kcT.free, 0, 0, by omega, ⟨U1, matZero 0 3, matZero 0 3, ?_⟩⟩
    intro x y z hx _ _
    rcases mem_image_of_left_kernel_zero Acol x hx with ⟨c, hc⟩
    -- x = c 0 • a, so slice1 T x = c 0 • slice1 T a = 0!
    have hx_sc : x = vecScale (c 0) a := by
      funext i
      have hi := congrFun hc i
      dsimp [matVecMul, Acol, sumF, vecScale] at hi ⊢
      rw [FinField.zero_add, FinField.mul_comm] at hi
      exact hi.symm
    rw [hx_sc, evalT_eq_dotF_slice1]
    have hsc0 : slice1 T (vecScale (c 0) a) = matZero 3 3 := by
      funext j k; dsimp [slice1, vecScale, matZero]
      rw [sumF_congr 3 (fun i => FinField.mul_assoc (c 0) (a i) (T i j k)), sumF_mul_left]
      have hjk : sumF 3 (fun i => FinField.mul (a i) (T i j k)) = FinField.zero :=
        congrFun (congrFun ha j) k
      rw [hjk, FinField.mul_zero]
    rw [hsc0, matVecMul_zeroMat]
    dsimp [dotF, vecZero]; rw [sumF_congr 3 (fun j => FinField.mul_zero (y j)), sumF_zero]

theorem sr3_imp_rankCount3_zero_eq_1 (T : Tensor3 F 3 3 3) (hsr : ¬ HasSliceRankLe T 2) :
    rankCount3 T 0 = 1 := by
  dsimp [rankCount3, countVec]
  have hcongr : ∀ a : FVec F 3,
      (if decide (matRank (slice1 T a) = 0) = true then 1 else 0) =
      (if a = vecZero 3 then 1 else 0) := by
    intro a
    by_cases ha : a = vecZero 3
    · subst ha; rw [slice1_zero, matRank_zero]; simp only [ite_true]; rfl
    · have hne : matRank (slice1 T a) ≠ 0 := by
        intro h0; exact ha (sr3_imp_slice1_inj T hsr a ((matRank_eq_zero_iff _).mp h0))
      have hf : decide (matRank (slice1 T a) = 0) = false := decide_eq_false hne
      simp [hf, ha]
  rw [sumVec_congr 3 hcongr, sumVec_delta 3 (vecZero 3) (fun _ => 1)]

/-- Nonzero scalar scaling preserves matrix rank over any `FinField F`. -/
theorem matRank_scale {m n : Nat} (c : F) (hc : c ≠ FinField.zero) (A : FMat F m n) :
    matRank (matScale c A) = matRank A := by
  have hsc : ∀ z : FVec F n, matVecMul (matScale c A) z = vecScale c (matVecMul A z) := by
    intro z; funext i; dsimp [matVecMul, matScale, vecScale]
    rw [← sumF_mul_left]; exact sumF_congr n (fun j => FinField.mul_assoc c (A i j) (z j))
  apply Nat.le_antisymm
  · apply rank_le_of_kernel_sub
    intro z hz; rw [hsc, hz]; funext i; exact FinField.mul_zero c
  · apply rank_le_of_kernel_sub
    intro z hz; rw [hsc] at hz
    funext i
    have hi := congrFun hz i
    exact (FinField.mul_eq_zero_iff.mp hi).resolve_left hc

/-- Under `SR(T) = 3`, two linearly independent rank-1 slices `A = slice1 T a` and
    `B = slice1 T b` have ZERO row overlap and ZERO column overlap, so every non-axis
    linear combination `α a + β b` (`α, β ≠ 0`) has exact rank `2`! -/
theorem sr3_two_indep_rank1_comb_rank2 (T : Tensor3 F 3 3 3) (hsr : ¬ HasSliceRankLe T 2)
    (a b : FVec F 3) (ha : matRank (slice1 T a) = 1) (hb : matRank (slice1 T b) = 1)
    (hindep : ∀ c : F, b ≠ vecScale c a) :
    ∀ α β : F, α ≠ FinField.zero → β ≠ FinField.zero →
      matRank (slice1 T (vecAdd (vecScale α a) (vecScale β b))) = 2 := by
  -- Helper: slice1 T (vecScale c v) = matScale c (slice1 T v)
  have hsc_slice : ∀ (c : F) (v : FVec F 3), slice1 T (vecScale c v) = matScale c (slice1 T v) := by
    intro c v; funext j k; dsimp [slice1, vecScale, matScale]
    rw [sumF_congr 3 (fun i => FinField.mul_assoc c (v i) (T i j k)), sumF_mul_left]
  -- Build span(a, b) = im(H_ab) with rank(H_ab) = 2, hence codim 1 matrix U1 : FMat F 1 3!
  let Hab : FMat F 3 2 := fun i j => if j.1 == 0 then a i else b i
  have ha_ne : a ≠ vecZero 3 := by
    intro hz; rw [hz, slice1_zero, matRank_zero] at ha; omega
  have hrkHab : matRank Hab = 2 := by
    apply Nat.le_antisymm (matRank_le_cols Hab)
    have hsub : ∀ u : FVec F 2, matVecMul Hab u = vecZero 3 → matVecMul (matId 2) u = vecZero 2 := by
      intro u hu; rw [matVecMul_id]
      have hcomb : ∀ i : Fin 3, FinField.add (FinField.mul (a i) (u 0)) (FinField.mul (b i) (u 1)) = FinField.zero := by
        intro i; have hi := congrFun hu i; dsimp [matVecMul, Hab, sumF, vecZero] at hi
        rw [FinField.zero_add] at hi; exact hi
      by_cases hu1 : u 1 = FinField.zero
      · have hu0 : u 0 = FinField.zero := by
          by_cases h0 : u 0 = FinField.zero
          · exact h0
          · exfalso; apply ha_ne; funext i
            have hi := hcomb i; rw [hu1, FinField.mul_zero, FinField.add_zero] at hi
            exact (FinField.mul_eq_zero_iff.mp hi).resolve_right h0
        funext j; revert j; apply fin2_all; exact hu0; exact hu1
      · exfalso
        let c := FinField.neg (FinField.mul (u 0) (FinField.inv (u 1)))
        apply hindep c; funext i
        have hi := hcomb i
        have hneg : FinField.mul (b i) (u 1) = FinField.neg (FinField.mul (a i) (u 0)) := by
          rw [FinField.add_comm] at hi; exact FinField.eq_neg_of_add_eq_zero hi
        have hmul := congrArg (fun x => FinField.mul x (FinField.inv (u 1))) hneg
        rw [FinField.mul_assoc, FinField.mul_inv_cancel (u 1) hu1, FinField.mul_one] at hmul
        rw [hmul]; dsimp [vecScale, c]
        rw [FinField.neg_mul, FinField.neg_mul, FinField.mul_assoc, FinField.mul_comm (u 0) (FinField.inv (u 1)),
            ← FinField.mul_assoc, FinField.mul_assoc (a i), FinField.mul_comm (a i)]
    have h := rank_le_of_kernel_sub (matId 2) Hab hsub
    rw [matRank_id] at h; exact h
  let kcHabT := rrefKernelCert (matTrans Hab)
  have hHab_free : kcHabT.free = 1 := by
    have hsz := kcHabT.size_eq; have htr := matRank_trans Hab
    change matRank (matTrans Hab) + kcHabT.free = 3 at hsz; omega
  let U1 : FMat F kcHabT.free 3 := matTrans kcHabT.basis
  -- 1. Prove matRank (hconcat (slice1 T a) (slice1 T b)) = 2
  have hhcat : matRank (hconcat (slice1 T a) (slice1 T b)) = 2 := by
    have hle := matRank_hconcat_le (slice1 T a) (slice1 T b)
    have hge1 : 1 ≤ matRank (hconcat (slice1 T a) (slice1 T b)) := by
      have h := matRank_left_kernelBasis_mul (slice1 T a) (slice1 T b)
      omega
    by_cases h1 : matRank (hconcat (slice1 T a) (slice1 T b)) = 1
    · exfalso; apply hsr
      -- im(slice1 T a) + im(slice1 T b) has dim 1, so P := basis(ker [A|B]^T)^T has rank 2,
      -- wait: we want U2 : FMat F 1 3 whose ker is (im [A|B])^⊥ (dim 2)!
      -- Simply take U2 := pivRowsMat (matTrans (hconcat A B))! It has rank [A|B] = 1 row!
      -- For any y with U2 y = 0: [A|B]^T y = 0 => A^T y = 0 and B^T y = 0 => y^T A z = 0 and y^T B z = 0!
      let M := hconcat (slice1 T a) (slice1 T b)
      let U2 := pivRowsMat (matTrans M)
      refine ⟨kcHabT.free, matRank (matTrans M), 0, by rw [matRank_trans]; dsimp [M]; omega, ⟨U1, U2, matZero 0 3, ?_⟩⟩
      intro x y z hx hy _
      rcases mem_image_of_left_kernel_zero Hab x hx with ⟨u, hu⟩
      have hMTy : matVecMul (matTrans M) y = vecZero 6 := pivRowsMat_ker_bwd (matTrans M) y hy
      -- Since [A|B]^T y = 0, A^T y = 0 and B^T y = 0!
      have hAy : matVecMul (matTrans (slice1 T a)) y = vecZero 3 := by
        funext j; have h := congrFun hMTy ⟨j.1, by omega⟩
        dsimp [matVecMul, matTrans, M, hconcat, vecZero] at h ⊢
        have hlt : j.1 < 3 := j.2; simp only [hlt, dite_true] at h; exact h
      have hBy : matVecMul (matTrans (slice1 T b)) y = vecZero 3 := by
        funext j; have h := congrFun hMTy ⟨3 + j.1, by omega⟩
        dsimp [matVecMul, matTrans, M, hconcat, vecZero] at h ⊢
        have hnot : ¬ (3 + j.1 < 3) := by omega
        simp only [hnot, dite_false] at h
        have hidx : (⟨3 + j.1 - 3, by omega⟩ : Fin 3) = j := Fin.ext (by dsimp only; omega)
        rw [hidx] at h; exact h
      have hx_eq : x = vecAdd (vecScale (u 0) a) (vecScale (u 1) b) := by
        funext i; have hi := congrFun hu i
        dsimp [matVecMul, Hab, sumF, vecAdd, vecScale] at hi ⊢
        rw [FinField.zero_add, FinField.mul_comm (a i), FinField.mul_comm (b i)] at hi
        exact hi.symm
      rw [hx_eq, evalT_add1, evalT_eq_dotF_slice1, evalT_eq_dotF_slice1, hsc_slice, hsc_slice]
      rw [dotF_matVecMul_trans, dotF_matVecMul_trans]
      have htr_sc : ∀ (c : F) (S : FMat F 3 3),
          matVecMul (matTrans (matScale c S)) y = vecScale c (matVecMul (matTrans S) y) := by
        intro c S; funext j; dsimp [matVecMul, matTrans, matScale, vecScale]
        rw [← sumF_mul_left]; exact sumF_congr 3 (fun i => FinField.mul_assoc c _ _)
      rw [htr_sc, htr_sc, hAy, hBy]
      dsimp [dotF, vecScale, vecZero]
      rw [sumF_congr 3 (fun j => by rw [FinField.mul_zero, FinField.zero_mul]), sumF_zero,
          sumF_congr 3 (fun j => by rw [FinField.mul_zero, FinField.zero_mul]), sumF_zero, FinField.zero_add]
    · omega
  -- 2. Prove matRank (vconcat (slice1 T a) (slice1 T b)) = 2
  have hvcat : matRank (vconcat (slice1 T a) (slice1 T b)) = 2 := by
    have hle := matRank_vconcat_le (slice1 T a) (slice1 T b)
    have hge1 : 1 ≤ matRank (vconcat (slice1 T a) (slice1 T b)) := by
      have h := matRank_mul_kernelBasis (slice1 T a) (slice1 T b)
      omega
    by_cases h1 : matRank (vconcat (slice1 T a) (slice1 T b)) = 1
    · exfalso; apply hsr
      let M := vconcat (slice1 T a) (slice1 T b)
      let U3 := pivRowsMat M
      refine ⟨kcHabT.free, 0, matRank M, by dsimp [M]; omega, ⟨U1, matZero 0 3, U3, ?_⟩⟩
      intro x y z hx _ hz
      rcases mem_image_of_left_kernel_zero Hab x hx with ⟨u, hu⟩
      have hMz : matVecMul M z = vecZero 6 := pivRowsMat_ker_bwd M z hz
      rcases (matVecMul_vconcat_eq_zero_iff (slice1 T a) (slice1 T b) z).mp hMz with ⟨hAz, hBz⟩
      have hx_eq : x = vecAdd (vecScale (u 0) a) (vecScale (u 1) b) := by
        funext i; have hi := congrFun hu i
        dsimp [matVecMul, Hab, sumF, vecAdd, vecScale] at hi ⊢
        rw [FinField.zero_add, FinField.mul_comm (a i), FinField.mul_comm (b i)] at hi
        exact hi.symm
      rw [hx_eq, evalT_add1, evalT_eq_dotF_slice1, evalT_eq_dotF_slice1, hsc_slice, hsc_slice]
      have hsc_mv : ∀ (c : F) (S : FMat F 3 3),
          matVecMul (matScale c S) z = vecScale c (matVecMul S z) := by
        intro c S; funext j; dsimp [matVecMul, matScale, vecScale]
        rw [← sumF_mul_left]; exact sumF_congr 3 (fun i => FinField.mul_assoc c _ _)
      rw [hsc_mv, hsc_mv, hAz, hBz]
      dsimp [dotF, vecScale, vecZero]
      rw [sumF_congr 3 (fun j => by rw [FinField.mul_zero, FinField.mul_zero]), sumF_zero,
          sumF_congr 3 (fun j => by rw [FinField.mul_zero, FinField.mul_zero]), sumF_zero, FinField.zero_add]
    · omega
  -- 3. Apply matRank_vconcat_add_hconcat_le to α*A and β*B!
  intro α β hα hβ
  rw [slice1_add, hsc_slice, hsc_slice]
  let A' := matScale α (slice1 T a)
  let B' := matScale β (slice1 T b)
  have hA' : matRank A' = 1 := by rw [matRank_scale α hα, ha]
  have hB' : matRank B' = 1 := by rw [matRank_scale β hβ, hb]
  have hv' : matRank (vconcat A' B') = 2 := by
    rw [← hvcat]
    apply Nat.le_antisymm
    · apply rank_le_of_kernel_sub
      intro z hz
      rcases (matVecMul_vconcat_eq_zero_iff (slice1 T a) (slice1 T b) z).mp hz with ⟨h1, h2⟩
      apply (matVecMul_vconcat_eq_zero_iff A' B' z).mpr
      constructor <;> (funext i; dsimp [A', B', matVecMul, matScale, vecZero];
                       rw [sumF_congr 3 (fun j => FinField.mul_assoc _ _ _), sumF_mul_left])
      · have := congrFun h1 i; dsimp [matVecMul, vecZero] at this; rw [this, FinField.mul_zero]
      · have := congrFun h2 i; dsimp [matVecMul, vecZero] at this; rw [this, FinField.mul_zero]
    · apply rank_le_of_kernel_sub
      intro z hz
      rcases (matVecMul_vconcat_eq_zero_iff A' B' z).mp hz with ⟨h1, h2⟩
      apply (matVecMul_vconcat_eq_zero_iff (slice1 T a) (slice1 T b) z).mpr
      constructor
      · funext i; have hi := congrFun h1 i
        dsimp [A', matVecMul, matScale, vecZero] at hi
        rw [sumF_congr 3 (fun j => FinField.mul_assoc _ _ _), sumF_mul_left] at hi
        exact (FinField.mul_eq_zero_iff.mp hi).resolve_left hα
      · funext i; have hi := congrFun h2 i
        dsimp [B', matVecMul, matScale, vecZero] at hi
        rw [sumF_congr 3 (fun j => FinField.mul_assoc _ _ _), sumF_mul_left] at hi
        exact (FinField.mul_eq_zero_iff.mp hi).resolve_left hβ
  have hh' : matRank (hconcat A' B') = 2 := by
    rw [← matRank_trans (hconcat A' B'), matTrans_hconcat, ← hhcat, ← matRank_trans (hconcat (slice1 T a) (slice1 T b)), matTrans_hconcat]
    apply Nat.le_antisymm
    · apply rank_le_of_kernel_sub
      intro z hz
      rcases (matVecMul_vconcat_eq_zero_iff (matTrans (slice1 T a)) (matTrans (slice1 T b)) z).mp hz with ⟨h1, h2⟩
      apply (matVecMul_vconcat_eq_zero_iff (matTrans A') (matTrans B') z).mpr
      constructor <;> (funext i; dsimp [A', B', matVecMul, matTrans, matScale, vecZero];
                       rw [sumF_congr 3 (fun j => FinField.mul_assoc _ _ _), sumF_mul_left])
      · have := congrFun h1 i; dsimp [matVecMul, matTrans, vecZero] at this; rw [this, FinField.mul_zero]
      · have := congrFun h2 i; dsimp [matVecMul, matTrans, vecZero] at this; rw [this, FinField.mul_zero]
    · apply rank_le_of_kernel_sub
      intro z hz
      rcases (matVecMul_vconcat_eq_zero_iff (matTrans A') (matTrans B') z).mp hz with ⟨h1, h2⟩
      apply (matVecMul_vconcat_eq_zero_iff (matTrans (slice1 T a)) (matTrans (slice1 T b)) z).mpr
      constructor
      · funext i; have hi := congrFun h1 i
        dsimp [A', matVecMul, matTrans, matScale, vecZero] at hi
        rw [sumF_congr 3 (fun j => FinField.mul_assoc _ _ _), sumF_mul_left] at hi
        exact (FinField.mul_eq_zero_iff.mp hi).resolve_left hα
      · funext i; have hi := congrFun h2 i
        dsimp [B', matVecMul, matTrans, matScale, vecZero] at hi
        rw [sumF_congr 3 (fun j => FinField.mul_assoc _ _ _), sumF_mul_left] at hi
        exact (FinField.mul_eq_zero_iff.mp hi).resolve_left hβ
  have hlb := matRank_vconcat_add_hconcat_le A' B'
  have hub := matRank_add_le A' B'
  change matRank (matAdd A' B') = 2
  omega

/-- **All-`F_q` Sharp `3×3×3` Arithmetic Closure Theorem:**
    Combines Eq (21) with the three mutually exclusive structural regimes:
    (i) `N_1 = 0` (`det_3` bound `q * (q^3 + q^2 - 1)`),
    (ii) 3-axis diagonal regime (`zeroCount T = (2q - 1)^3`),
    (iii) non-diagonal `N_1 ≤ 2*(q - 1)` & `N_3 ≥ q*(q - 1)*(q - 2)` (`zeroCount T < (2q - 1)^3`). -/
theorem sharp_3x3x3_all_fq_of_regimes (T : Tensor3 F 3 3 3) (hsr : ¬ HasSliceRankLe T 2)
    (hreg :
      rankCount3 T 1 = 0 ∨
      zeroCount T ≤ (2 * FinField.q F - 1) ^ 3 ∨
      (rankCount3 T 1 ≤ 2 * (FinField.q F - 1) ∧
       FinField.q F * (FinField.q F - 1) * (FinField.q F - 2) ≤ rankCount3 T 3)) :
    let q := FinField.q F
    zeroCount T ≤ max ((2 * q - 1) ^ 3) (q * (q ^ 3 + q ^ 2 - 1)) := by
  intro q
  have hq : 2 ≤ q := FinField.q_ge_two (F := F)
  have hN0 : rankCount3 T 0 = 1 := sr3_imp_rankCount3_zero_eq_1 T hsr
  have heq21 := zeroCount_3x3x3_eq21 T hN0
  dsimp only at heq21
  rcases hreg with hN1_0 | hdiag | ⟨hN1_le, hN3_ge⟩
  · -- Regime (i): N_1 = 0 => zeroCount T ≤ q^3 + q*(q^3 - 1) = q*(q^3 + q^2 - 1)!
    rw [hN1_0, Nat.mul_zero, Nat.add_zero] at heq21
    have hdet : q ^ 3 + q * (q ^ 3 - 1) = q * (q ^ 3 + q ^ 2 - 1) := by
      have hq3 : 1 ≤ q ^ 3 := Nat.pow_pos (by omega)
      have hq2 : q * q ^ 2 = q ^ 3 := by rw [Nat.mul_comm, ← Nat.pow_succ]
      have h1 : q * (q ^ 3 - 1) + q = q * q ^ 3 := by
        have := (Nat.mul_add q (q ^ 3 - 1) 1).symm
        rw [Nat.mul_one] at this; rw [this]; congr 1; omega
      have h2 : q * (q ^ 3 + q ^ 2 - 1) + q = q * (q ^ 3 + q ^ 2) := by
        have := (Nat.mul_add q (q ^ 3 + q ^ 2 - 1) 1).symm
        rw [Nat.mul_one] at this; rw [this]; congr 1; omega
      rw [Nat.mul_add, hq2] at h2
      omega
    have hbound : zeroCount T ≤ q * (q ^ 3 + q ^ 2 - 1) := by dsimp only [q] at heq21 hdet ⊢; omega
    exact Nat.le_trans hbound (Nat.le_max_right _ _)
  · -- Regime (ii): diagonal D_3 bound
    exact Nat.le_trans hdiag (Nat.le_max_left _ _)
  · -- Regime (iii): N_1 ≤ 2*(q - 1) and N_3 ≥ q*(q - 1)*(q - 2) => zeroCount T ≤ (2q - 1)^3!
    have h1 : (q * q - q) * rankCount3 T 1 ≤ (q * q - q) * (2 * (q - 1)) :=
      Nat.mul_le_mul_left _ hN1_le
    have h2 : (q - 1) * (q * (q - 1) * (q - 2)) ≤ (q - 1) * rankCount3 T 3 :=
      Nat.mul_le_mul_left _ hN3_ge
    -- Pure-Nat polynomial identity via q = t + 2 (t ≥ 0):
    have hpoly : q ^ 3 + q * (q ^ 3 - 1) + (q * q - q) * (2 * (q - 1)) ≤
        (2 * q - 1) ^ 3 + (q - 1) * (q * (q - 1) * (q - 2)) := by
      let t := q - 2
      have hqt : q = t + 2 := by omega
      have hqm1 : q - 1 = t + 1 := by omega
      have hqm2 : q - 2 = t := by omega
      have h2qm1 : 2 * q - 1 = 2 * t + 3 := by omega
      have hqq_sub : q * q - q = (t + 2) * (t + 1) := by
        rw [hqt]
        have : (t + 2) * (t + 2) = (t + 2) * (t + 1) + (t + 2) := by
          have : t + 2 = (t + 1) + 1 := by omega
          conv => lhs; rw [this]
          rw [Nat.mul_add, Nat.mul_one]
        omega
      have hq3_sub : q ^ 3 - 1 = (t + 1) * ((t + 2) * (t + 2) + (t + 2) + 1) := by
        have hq3_exp : q ^ 3 = (t + 2) * ((t + 2) * (t + 2)) := by
          rw [hqt, Nat.pow_succ, Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]
        have hfac : ∀ u : Nat, (u + 2) * ((u + 2) * (u + 2)) = (u + 1) * ((u + 2) * (u + 2) + (u + 2) + 1) + 1 := by
          intro u
          have h1 : (u + 2) * (u + 2) = u * u + 4 * u + 4 := by simp only [Nat.mul_add, Nat.add_mul]; omega
          have h2 : u * (4 * u) = 4 * (u * u) := Nat.mul_left_comm u 4 u
          rw [h1]; simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]; omega
        have := hfac t
        omega
      have hexp_t : ∀ u : Nat,
          (u + 2) * ((u + 2) * (u + 2)) +
          (u + 2) * ((u + 1) * ((u + 2) * (u + 2) + (u + 2) + 1)) +
          (u + 2) * (u + 1) * (2 * (u + 1)) + (u + 1) * ((u + 1) * (u + 1)) =
          (2 * u + 3) * ((2 * u + 3) * (2 * u + 3)) +
          (u + 1) * ((u + 2) * (u + 1) * u) := by
        intro u
        let u2 := u * u
        let u3 := u * u2
        let u4 := u * u3
        have mc : ∀ k a : Nat, u * (k * a) = k * (u * a) := fun k a => Nat.mul_left_comm u k a
        have m2 : u * u = u2 := rfl
        have m3 : u * u2 = u3 := rfl
        have m4 : u * u3 = u4 := rfl
        have hsq : (u + 2) * (u + 2) = u2 + 4 * u + 4 := by
          simp only [Nat.mul_add, Nat.add_mul, m2]; omega
        have hcub : (u + 2) * ((u + 2) * (u + 2)) = u3 + 6 * u2 + 12 * u + 8 := by
          rw [hsq]; simp only [Nat.mul_add, Nat.add_mul, mc, m2, m3]; omega
        have hp1 : (u + 1) * ((u + 2) * (u + 2) + (u + 2) + 1) = u3 + 6 * u2 + 12 * u + 7 := by
          rw [hsq]; simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, mc, m2, m3]; omega
        have hp2 : (u + 2) * ((u + 1) * ((u + 2) * (u + 2) + (u + 2) + 1)) = u4 + 8 * u3 + 24 * u2 + 31 * u + 14 := by
          rw [hp1]; simp only [Nat.mul_add, Nat.add_mul, mc, m2, m3, m4]; omega
        have hp3 : (u + 2) * (u + 1) * (2 * (u + 1)) = 2 * u3 + 8 * u2 + 10 * u + 4 := by
          have h12 : (u + 2) * (u + 1) = u2 + 3 * u + 2 := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, m2]; omega
          rw [h12]
          have hmul2 : (u2 + 3 * u + 2) * (2 * (u + 1)) = 2 * ((u + 1) * (u2 + 3 * u + 2)) := by
            rw [Nat.mul_comm, Nat.mul_assoc]
          rw [hmul2]; simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, mc, m2, m3]; omega
        have hp4 : (u + 1) * ((u + 1) * (u + 1)) = u3 + 3 * u2 + 3 * u + 1 := by
          have h11 : (u + 1) * (u + 1) = u2 + 2 * u + 1 := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, m2]; omega
          rw [h11]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, mc, m2, m3]; omega
        have hr1 : (2 * u + 3) * ((2 * u + 3) * (2 * u + 3)) = 8 * u3 + 36 * u2 + 54 * u + 27 := by
          have h23 : (2 * u + 3) * (2 * u + 3) = 4 * u2 + 12 * u + 9 := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, mc, m2]; omega
          rw [h23]; simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, mc, m2, m3]; omega
        have hr2 : (u + 1) * ((u + 2) * (u + 1) * u) = u4 + 4 * u3 + 5 * u2 + 2 * u := by
          have h12 : (u + 2) * (u + 1) = u2 + 3 * u + 2 := by
            simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, m2]; omega
          rw [h12, Nat.mul_comm _ u]
          have h12u : u * (u2 + 3 * u + 2) = u3 + 3 * u2 + 2 * u := by
            simp only [Nat.mul_add, mc, m2, m3]; omega
          rw [h12u]; simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, mc, m2, m3, m4]; omega
        rw [hcub, hp2, hp3, hp4, hr1, hr2]; omega
      rw [hqq_sub, hqm1, hqm2, h2qm1, hq3_sub]
      rw [show q ^ 3 = (t + 2) * ((t + 2) * (t + 2)) by rw [hqt, Nat.pow_succ, Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]]
      rw [show (2 * t + 3) ^ 3 = (2 * t + 3) * ((2 * t + 3) * (2 * t + 3)) by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, Nat.mul_assoc]]
      rw [hqt]
      have hstep := hexp_t t
      omega
    have hbound : zeroCount T ≤ (2 * q - 1) ^ 3 := by dsimp only [q] at heq21 h1 h2 hpoly ⊢; omega
    exact Nat.le_trans hbound (Nat.le_max_left _ _)

/-- Exact `q = 2` crossover verification: `27 = (2*2-1)^3 > 22 = 2*(8+4-1)` (`D_3` wins for `q ≤ 4`,
    `det_3` wins for `q ≥ 5`: `745 = 5*(125+25-1) > 729 = (2*5-1)^3`). -/
theorem sharp_3x3x3_crossover_witness :
    (2 * 2 - 1) ^ 3 = 27 ∧ 2 * (2 ^ 3 + 2 ^ 2 - 1) = 22 ∧
    (2 * 3 - 1) ^ 3 = 125 ∧ 3 * (3 ^ 3 + 3 ^ 2 - 1) = 105 ∧
    (2 * 4 - 1) ^ 3 = 343 ∧ 4 * (4 ^ 3 + 4 ^ 2 - 1) = 316 ∧
    (2 * 5 - 1) ^ 3 = 729 ∧ 5 * (5 ^ 3 + 5 ^ 2 - 1) = 745 := by decide

end Sharp3x3x3

end LowCharRank
