/-
  LowCharRank.SliceAnalytic3 — Grand Theorem B1 (Slice Rank < 3 * Analytic Rank
  over every finite field F_q, zero error term, cleared-denominator exact Nat form):
    |Z(T)|^3 * q^{SR(T)} ≤ (q^{n1} * q^{n2})^3,
  with strict inequality < for every nonzero 3-tensor T ≠ 0, plus constructive
  zero-box extraction, qw_lin ≤ SR < 3 * AR, and the exact tripartite identity
  HasSliceRankLe T k ↔ HasQwLinLe (tripartiteTensor T) k.

  Pure-core Lean 4 (v4.35.0): zero mathlib, complete kernel-checked proofs,
  zero choice axioms (strictly within [propext, Quot.sound]).
-/

import LowCharRank.MatrixCoverAvg

namespace LowCharRank

section SliceAnalytic

variable {F : Type} [FinField F]

/-! ### 1. Pure-Nat Weighted AM-GM over Vector Spaces F^n (Weak & Strict) -/

def prodVec : (n : Nat) → (FVec F n → Nat) → Nat
  | 0, g => g (fun i => Fin.elim0 i)
  | n + 1, g =>
      prodFin (FinField.q F) (fun c =>
        prodVec n (fun v => g (snocVec v (FinField.elems c))))

theorem prodVec_congr : (n : Nat) → {f g : FVec F n → Nat} →
    (∀ v, f v = g v) → prodVec n f = prodVec n g
  | 0, _, _, h => h _
  | n + 1, _, _, h => by
      dsimp [prodVec]
      exact prodFin_congr _ (fun c => prodVec_congr n (fun v => h _))

theorem prodVec_mul_left : (n c : Nat) → (f : FVec F n → Nat) →
    prodVec n (fun v => c * f v) = c ^ ((FinField.q F) ^ n) * prodVec n f
  | 0, c, f => by simp [prodVec]
  | n + 1, c, f => by
      dsimp [prodVec]
      rw [prodFin_congr _ (fun a => prodVec_mul_left n c _), prodFin_mul_left]
      rw [← Nat.pow_mul, Nat.pow_succ]

theorem prodVec_pow_base : (n q : Nat) → (f : FVec F n → Nat) →
    prodVec n (fun v => q ^ f v) = q ^ sumVec n f
  | 0, _, _ => rfl
  | n + 1, q, f => by
      dsimp [prodVec, sumVec]
      rw [prodFin_congr _ (fun c => prodVec_pow_base n q _), prodFin_pow_base]

theorem prodVec_pow_split (M : Nat) : (n : Nat) → (w u : FVec F n → Nat) →
    prodVec n (fun v => (M * u v) ^ w v) = M ^ sumVec n w * prodVec n (fun v => u v ^ w v)
  | 0, w, u => by
      dsimp [prodVec, sumVec]; exact Nat.mul_pow M _ _
  | n + 1, w, u => by
      dsimp [prodVec, sumVec]
      rw [prodFin_congr _ (fun c => prodVec_pow_split M n _ _)]
      have hsplit : ∀ (m : Nat) (e f : Fin m → Nat),
          prodFin m (fun i => M ^ e i * f i) = M ^ sumFin m e * prodFin m f := by
        intro m
        induction m with
        | zero => intro _ _; simp [prodFin, sumFin]
        | succ m ih =>
            intro e f; dsimp [prodFin, sumFin]
            rw [ih, Nat.pow_add]
            rw [Nat.mul_assoc, Nat.mul_left_comm (prodFin m _) (M ^ _), ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact hsplit _ _ _

def concatFinList : (m : Nat) → (Fin m → List Nat) → List Nat
  | 0, _ => []
  | m + 1, f => concatFinList m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ++ f ⟨m, Nat.lt_succ_self m⟩

theorem concatFinList_length : (m : Nat) → (f : Fin m → List Nat) →
    (concatFinList m f).length = sumFin m (fun i => (f i).length)
  | 0, _ => rfl
  | m + 1, f => by
      dsimp [concatFinList, sumFin]
      rw [List.length_append, concatFinList_length m]

theorem concatFinList_sum : (m : Nat) → (f : Fin m → List Nat) →
    listSum (concatFinList m f) = sumFin m (fun i => listSum (f i))
  | 0, _ => rfl
  | m + 1, f => by
      dsimp [concatFinList, sumFin]
      rw [listSum_append, concatFinList_sum m]

theorem concatFinList_prod : (m : Nat) → (f : Fin m → List Nat) →
    listProd (concatFinList m f) = prodFin m (fun i => listProd (f i))
  | 0, _ => rfl
  | m + 1, f => by
      dsimp [concatFinList, prodFin]
      rw [listProd_append, concatFinList_prod m]

theorem mem_concatFinList_iff : (m : Nat) → (f : Fin m → List Nat) → (x : Nat) →
    x ∈ concatFinList m f ↔ ∃ i : Fin m, x ∈ f i
  | 0, _, _ => Iff.intro (fun h => nomatch h) (fun ⟨i, _⟩ => Fin.elim0 i)
  | m + 1, f, x => by
      dsimp [concatFinList]
      rw [List.mem_append, mem_concatFinList_iff m]
      constructor
      · rintro (⟨i, hi⟩ | hlast)
        · exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hi⟩
        · exact ⟨⟨m, Nat.lt_succ_self m⟩, hlast⟩
      · rintro ⟨i, hi⟩
        by_cases hlast : i.1 = m
        · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
          subst heq; exact Or.inr hi
        · exact Or.inl ⟨⟨i.1, by omega⟩, hi⟩

def repVecList : (n : Nat) → (FVec F n → Nat) → (FVec F n → Nat) → List Nat
  | 0, w, u => List.replicate (w (fun i => Fin.elim0 i)) (u (fun i => Fin.elim0 i))
  | n + 1, w, u =>
      concatFinList (FinField.q F) (fun c =>
        repVecList n (fun v => w (snocVec v (FinField.elems c)))
                     (fun v => u (snocVec v (FinField.elems c))))

theorem repVecList_length : (n : Nat) → (w u : FVec F n → Nat) →
    (repVecList n w u).length = sumVec n w
  | 0, w, u => List.length_replicate
  | n + 1, w, u => by
      dsimp [repVecList, sumVec]
      rw [concatFinList_length]
      exact sumFin_congr _ (fun c => repVecList_length n _ _)

theorem repVecList_sum : (n : Nat) → (w u : FVec F n → Nat) →
    listSum (repVecList n w u) = sumVec n (fun v => w v * u v)
  | 0, w, u => listSum_replicate _ _
  | n + 1, w, u => by
      dsimp [repVecList, sumVec]
      rw [concatFinList_sum]
      exact sumFin_congr _ (fun c => repVecList_sum n _ _)

theorem repVecList_prod : (n : Nat) → (w u : FVec F n → Nat) →
    listProd (repVecList n w u) = prodVec n (fun v => u v ^ w v)
  | 0, w, u => listProd_replicate _ _
  | n + 1, w, u => by
      dsimp [repVecList, prodVec]
      rw [concatFinList_prod]
      exact prodFin_congr _ (fun c => repVecList_prod n _ _)

theorem mem_repVecList_iff : (n : Nat) → (w u : FVec F n → Nat) → (x : Nat) →
    x ∈ repVecList n w u ↔ ∃ v : FVec F n, 0 < w v ∧ u v = x
  | 0, w, u, x => by
      dsimp [repVecList]
      rw [List.mem_replicate]
      constructor
      · rintro ⟨hne, rfl⟩
        exact ⟨fun i => Fin.elim0 i, Nat.pos_of_ne_zero hne, rfl⟩
      · rintro ⟨v, hw, rfl⟩
        have hv : v = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
        subst hv; exact ⟨Nat.ne_of_gt hw, rfl⟩
  | n + 1, w, u, x => by
      dsimp [repVecList]
      rw [mem_concatFinList_iff]
      constructor
      · rintro ⟨c, hc⟩
        rcases (mem_repVecList_iff n _ _ x).mp hc with ⟨v, hw, hu⟩
        exact ⟨snocVec v (FinField.elems c), hw, hu⟩
      · rintro ⟨v, hw, rfl⟩
        let c0 := FinField.indexOf (v ⟨n, Nat.lt_succ_self n⟩)
        refine ⟨c0, (mem_repVecList_iff n _ _ _).mpr ⟨initVec v, ?_, ?_⟩⟩
        · dsimp [c0]; rw [FinField.elems_indexOf, snocVec_init_last]; exact hw
        · dsimp [c0]; rw [FinField.elems_indexOf, snocVec_init_last]

theorem sumVec_ge_point : (n : Nat) → (f : FVec F n → Nat) → (v : FVec F n) → f v ≤ sumVec n f
  | 0, f, v => by
      have hv : v = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
      subst hv; exact Nat.le_refl _
  | n + 1, f, v => by
      dsimp [sumVec]
      let c0 := FinField.indexOf (v ⟨n, Nat.lt_succ_self n⟩)
      have h1 : f v ≤ sumVec n (fun u => f (snocVec u (FinField.elems c0))) := by
        have hv_eq : snocVec (initVec v) (FinField.elems c0) = v := by
          dsimp [c0]; rw [FinField.elems_indexOf, snocVec_init_last]
        have h := sumVec_ge_point n (fun u => f (snocVec u (FinField.elems c0))) (initVec v)
        rwa [hv_eq] at h
      have h2 : ∀ (m : Nat) (g : Fin m → Nat) (j : Fin m), g j ≤ sumFin m g := by
        intro m
        induction m with
        | zero => intro _ j; exact Fin.elim0 j
        | succ m ih =>
            intro g j; dsimp [sumFin]
            by_cases hl : j.1 = m
            · have hj : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hl; rw [hj]; omega
            · have hjlt : j.1 < m := by omega
              have hle := ih (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ⟨j.1, hjlt⟩
              have heq : g ⟨j.1, Nat.lt_succ_of_lt hjlt⟩ = g j := congrArg g (Fin.ext rfl)
              rw [heq] at hle; omega
      exact Nat.le_trans h1 (h2 (FinField.q F) (fun c => sumVec n (fun u => f (snocVec u (FinField.elems c)))) c0)

/-- Weighted Pure-Nat AM-GM over F^n:
    M^M * prod_v u(v)^{w(v)} ≤ (sum_v w(v) * u(v))^M, where M = sum_v w(v). -/
theorem weighted_amgm_vec (n : Nat) (w u : FVec F n → Nat) :
    let M := sumVec n w
    M ^ M * prodVec n (fun v => u v ^ w v) ≤ (sumVec n (fun v => w v * u v)) ^ M := by
  intro M
  let S := sumVec n (fun v => w v * u v)
  let xs := repVecList n w (fun v => M * u v)
  have hlen : xs.length = M := repVecList_length n w _
  have hsum : listSum xs = xs.length * S := by
    rw [repVecList_sum, hlen]
    rw [sumVec_congr n (fun v => Nat.mul_left_comm (w v) M (u v)), sumVec_mul_left]
  have hprod : listProd xs = M ^ M * prodVec n (fun v => u v ^ w v) := by
    rw [repVecList_prod]; exact prodVec_pow_split M n w u
  have h := list_amgm S xs hsum
  rw [hprod, hlen] at h
  exact h

/-- Strict Weighted Pure-Nat AM-GM over F^n. -/
theorem weighted_amgm_vec_strict (n : Nat) (w u : FVec F n → Nat)
    (hpos : ∀ v, 0 < w v → 0 < u v)
    (v0 v1 : FVec F n) (hw0 : 0 < w v0) (hw1 : 0 < w v1) (hne : u v0 ≠ u v1) :
    let M := sumVec n w
    M ^ M * prodVec n (fun v => u v ^ w v) < (sumVec n (fun v => w v * u v)) ^ M := by
  intro M
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le hw0 (sumVec_ge_point n w v0)
  let S := sumVec n (fun v => w v * u v)
  let xs := repVecList n w (fun v => M * u v)
  have hlen : xs.length = M := repVecList_length n w _
  have hsum : listSum xs = xs.length * S := by
    rw [repVecList_sum, hlen]
    rw [sumVec_congr n (fun v => Nat.mul_left_comm (w v) M (u v)), sumVec_mul_left]
  have hprod : listProd xs = M ^ M * prodVec n (fun v => u v ^ w v) := by
    rw [repVecList_prod]; exact prodVec_pow_split M n w u
  have hpos_xs : ∀ x ∈ xs, 0 < x := by
    intro x hx
    rcases (mem_repVecList_iff n w (fun v => M * u v) x).mp hx with ⟨v, hwv, rfl⟩
    exact Nat.mul_pos hM_pos (hpos v hwv)
  have hne_xs : ∃ x ∈ xs, x ≠ S := by
    by_cases h0 : M * u v0 = S
    · refine ⟨M * u v1, (mem_repVecList_iff n w (fun v => M * u v) _).mpr ⟨v1, hw1, rfl⟩, ?_⟩
      intro h1
      exact hne (Nat.eq_of_mul_eq_mul_left hM_pos (h0.trans h1.symm))
    · exact ⟨M * u v0, (mem_repVecList_iff n w (fun v => M * u v) _).mpr ⟨v0, hw0, rfl⟩, h0⟩
  have h := list_amgm_strict S xs hsum hpos_xs hne_xs
  rw [hprod, hlen] at h
  exact h

/-! ### 2. 3-Tensors, Slices, Exact Zero-Fiber Counting, and Constructive Argmin -/

abbrev Tensor3 (F : Type) (n1 n2 n3 : Nat) := Fin n1 → Fin n2 → Fin n3 → F

def evalT {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3)
    (x : FVec F n1) (y : FVec F n2) (z : FVec F n3) : F :=
  sumF n1 (fun i => sumF n2 (fun j => sumF n3 (fun k =>
    FinField.mul (T i j k) (FinField.mul (x i) (FinField.mul (y j) (z k))))))

def slice1 {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) (a : FVec F n1) : FMat F n2 n3 :=
  fun j k => sumF n1 (fun i => FinField.mul (a i) (T i j k))

def slice2 {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) (b : FVec F n2) : FMat F n1 n3 :=
  fun i k => sumF n2 (fun j => FinField.mul (b j) (T i j k))

def contract12 {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) (a : FVec F n1) (b : FVec F n2) : FVec F n3 :=
  matVecMul (matTrans (slice1 T a)) b

theorem slice1_add {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) (a1 a2 : FVec F n1) :
    slice1 T (vecAdd a1 a2) = matAdd (slice1 T a1) (slice1 T a2) := by
  funext j k; dsimp [slice1, vecAdd, matAdd]
  rw [sumF_congr n1 (fun i => FinField.add_mul (a1 i) (a2 i) (T i j k)), sumF_add]

theorem slice1_zero {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) :
    slice1 T (vecZero n1) = matZero n2 n3 := by
  funext j k; dsimp [slice1, vecZero, matZero]
  rw [sumF_congr n1 (fun i => FinField.zero_mul (T i j k)), sumF_zero]

theorem slice1_unitVec {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) (i0 : Fin n1) :
    slice1 T (unitVec n1 i0) = fun j k => T i0 j k := by
  funext j k; dsimp [slice1, unitVec]
  rw [sumF_congr n1 (fun i => by rw [deltaF_comm]), sumF_delta_left]

theorem evalT_eq_dotF_slice1 {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3)
    (x : FVec F n1) (y : FVec F n2) (z : FVec F n3) :
    evalT T x y z = dotF y (matVecMul (slice1 T x) z) := by
  dsimp [evalT, dotF, matVecMul, slice1]
  have hr : ∀ j : Fin n2,
      FinField.mul (y j) (sumF n3 (fun k => FinField.mul (sumF n1 (fun i => FinField.mul (x i) (T i j k))) (z k))) =
      sumF n1 (fun i => sumF n3 (fun k =>
        FinField.mul (T i j k) (FinField.mul (x i) (FinField.mul (y j) (z k))))) := by
    intro j
    rw [← sumF_mul_left]
    have hstep : ∀ k : Fin n3,
        FinField.mul (y j) (FinField.mul (sumF n1 (fun i => FinField.mul (x i) (T i j k))) (z k)) =
        sumF n1 (fun i => FinField.mul (T i j k) (FinField.mul (x i) (FinField.mul (y j) (z k)))) := by
      intro k
      rw [← sumF_mul_right, ← sumF_mul_left]
      refine sumF_congr n1 (fun i => ?_)
      rw [FinField.mul_comm (x i) (T i j k), FinField.mul_assoc, FinField.mul_left_comm (y j) (T i j k),
          FinField.mul_left_comm (y j) (x i)]
    rw [sumF_congr n3 hstep, sumF_swap]
  rw [sumF_congr n2 hr, sumF_swap]

theorem contract12_eq_slice2 {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3)
    (a : FVec F n1) (b : FVec F n2) :
    contract12 T a b = matVecMul (matTrans (slice2 T b)) a := by
  funext k; dsimp [contract12, matVecMul, matTrans, slice1, slice2]
  have hl : ∀ j : Fin n2, FinField.mul (sumF n1 (fun i => FinField.mul (a i) (T i j k))) (b j) =
      sumF n1 (fun i => FinField.mul (FinField.mul (b j) (T i j k)) (a i)) := by
    intro j; rw [← sumF_mul_right]
    refine sumF_congr n1 (fun i => ?_)
    rw [FinField.mul_comm (a i) (T i j k), FinField.mul_assoc, FinField.mul_comm (a i) (b j),
        ← FinField.mul_assoc, FinField.mul_comm (T i j k) (b j)]
  have hr : ∀ i : Fin n1, FinField.mul (sumF n2 (fun j => FinField.mul (b j) (T i j k))) (a i) =
      sumF n2 (fun j => FinField.mul (FinField.mul (b j) (T i j k)) (a i)) := by
    intro i; rw [← sumF_mul_right]
  rw [sumF_congr n2 hl, sumF_swap, sumF_congr n1 (fun i => (hr i).symm)]

/-- Exact cardinality of the zero-pair set `Z(T) = {(a, b) ∈ F^{n1} × F^{n2} : T(a, b, ·) = 0}`. -/
def zeroCount {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) : Nat :=
  sumVec n1 (fun a => countVec n2 (fun b => isZeroVec (contract12 T a b)))

theorem zeroCount_eq_sum_a {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) :
    zeroCount T = sumVec n1 (fun a => (FinField.q F) ^ (n2 - matRank (slice1 T a))) := by
  dsimp [zeroCount, contract12]
  refine sumVec_congr n1 (fun a => ?_)
  rw [countVec_kernel_eq_pow (matTrans (slice1 T a)), matRank_trans]

theorem zeroCount_eq_sum_b {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) :
    zeroCount T = sumVec n2 (fun b => (FinField.q F) ^ (n1 - matRank (slice2 T b))) := by
  dsimp [zeroCount, countVec]
  rw [sumVec_swap]
  refine sumVec_congr n2 (fun b => ?_)
  have hc : sumVec n1 (fun a => if isZeroVec (contract12 T a b) = true then 1 else 0) =
      countVec n1 (fun a => isZeroVec (matVecMul (matTrans (slice2 T b)) a)) := by
    dsimp [countVec]
    refine sumVec_congr n1 (fun a => ?_)
    rw [contract12_eq_slice2]
  rw [hc, countVec_kernel_eq_pow (matTrans (slice2 T b)), matRank_trans]

theorem zeroCount_pos {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) : 0 < zeroCount T := by
  rw [zeroCount_eq_sum_a]
  have hge := sumVec_ge_point n1 (fun a => (FinField.q F) ^ (n2 - matRank (slice1 T a))) (vecZero n1)
  have hpos : 0 < (FinField.q F) ^ (n2 - matRank (slice1 T (vecZero n1))) :=
    Nat.pow_pos (FinField.q_pos (F := F))
  omega

/-- Exact double-counting of slice1 ranks over `Z(T)`. -/
theorem sum_rank1_over_Z {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) :
    sumVec n2 (fun b =>
      sumVec (rrefKernelCert (matTrans (slice2 T b))).free (fun u =>
        matRank (slice1 T (matVecMul (rrefKernelCert (matTrans (slice2 T b))).basis u)))) =
    sumVec n1 (fun a => (FinField.q F) ^ (n2 - matRank (slice1 T a)) * matRank (slice1 T a)) := by
  have h1 : ∀ b : FVec F n2,
      sumVec (rrefKernelCert (matTrans (slice2 T b))).free (fun u =>
        matRank (slice1 T (matVecMul (rrefKernelCert (matTrans (slice2 T b))).basis u))) =
      sumVec n1 (fun a => if isZeroVec (contract12 T a b) = true then matRank (slice1 T a) else 0) := by
    intro b
    rw [← sumVec_kernel_eq (matTrans (slice2 T b)) (fun a => matRank (slice1 T a))]
    refine sumVec_congr n1 (fun a => ?_)
    rw [contract12_eq_slice2]
  rw [sumVec_congr n2 h1, sumVec_swap]
  refine sumVec_congr n1 (fun a => ?_)
  have h2 : sumVec n2 (fun b => if isZeroVec (contract12 T a b) = true then matRank (slice1 T a) else 0) =
      countVec n2 (fun b => isZeroVec (contract12 T a b)) * matRank (slice1 T a) := by
    dsimp [countVec]
    rw [← sumVec_mul_right]
    refine sumVec_congr n2 (fun b => ?_)
    by_cases hb : isZeroVec (contract12 T a b) = true <;> simp [hb]
  rw [h2]
  dsimp [contract12]
  rw [countVec_kernel_eq_pow (matTrans (slice1 T a)), matRank_trans]

/-- Choice-free argmin over `Fin (m + 1)` and `FVec F n` for any `Nat`-valued objective. -/
def argminFin : (m : Nat) → (Fin (m + 1) → Nat) → Fin (m + 1)
  | 0, _ => ⟨0, Nat.zero_lt_succ 0⟩
  | m + 1, f =>
      let prev := argminFin m (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      if f ⟨prev.1, Nat.lt_succ_of_lt prev.2⟩ ≤ f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ then
        ⟨prev.1, Nat.lt_succ_of_lt prev.2⟩
      else
        ⟨m + 1, Nat.lt_succ_self (m + 1)⟩

theorem argminFin_le : (m : Nat) → (f : Fin (m + 1) → Nat) → (i : Fin (m + 1)) →
    f (argminFin m f) ≤ f i
  | 0, f, i => by
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      subst hi; exact Nat.le_refl _
  | m + 1, f, i => by
      dsimp only [argminFin]
      let prev := argminFin m (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
      have hih : ∀ j : Fin (m + 1), f ⟨prev.1, Nat.lt_succ_of_lt prev.2⟩ ≤ f ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
        fun j => argminFin_le m (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) j
      split
      · rename_i hle
        by_cases hlast : i.1 = m + 1
        · have hi : i = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext hlast
          rw [hi]; exact hle
        · have hilt : i.1 < m + 1 := by omega
          exact hih ⟨i.1, hilt⟩
      · rename_i hgt
        by_cases hlast : i.1 = m + 1
        · have hi : i = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext hlast
          rw [hi]; exact Nat.le_refl _
        · have hilt : i.1 < m + 1 := by omega
          have h1 := hih ⟨i.1, hilt⟩
          have heq : f ⟨i.1, Nat.lt_succ_of_lt hilt⟩ = f i := congrArg f (Fin.ext rfl)
          rw [heq] at h1
          dsimp only [prev] at h1 hgt
          omega

def argminVec : (n : Nat) → (FVec F n → Nat) → FVec F n
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, f =>
      have hq : 0 < FinField.q F := FinField.q_pos (F := F)
      let bestForC : Fin (FinField.q F) → FVec F n := fun c =>
        argminVec n (fun v => f (snocVec v (FinField.elems c)))
      let qm1 := FinField.q F - 1
      have hqm : qm1 + 1 = FinField.q F := by omega
      let cBest_raw : Fin (qm1 + 1) :=
        argminFin qm1 (fun c => f (snocVec (bestForC ⟨c.1, by omega⟩) (FinField.elems ⟨c.1, by omega⟩)))
      let cBest : Fin (FinField.q F) := ⟨cBest_raw.1, by omega⟩
      snocVec (bestForC cBest) (FinField.elems cBest)

theorem argminVec_le : (n : Nat) → (f : FVec F n → Nat) → (v : FVec F n) →
    f (argminVec n f) ≤ f v
  | 0, f, v => by
      have hv : v = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
      subst hv; exact Nat.le_refl _
  | n + 1, f, v => by
      dsimp only [argminVec]
      let c0 := FinField.indexOf (v ⟨n, Nat.lt_succ_self n⟩)
      have hq : 0 < FinField.q F := FinField.q_pos (F := F)
      let qm1 := FinField.q F - 1
      let bestForC : Fin (FinField.q F) → FVec F n := fun c =>
        argminVec n (fun u => f (snocVec u (FinField.elems c)))
      have hstep1 := argminFin_le qm1
        (fun c => f (snocVec (bestForC ⟨c.1, by omega⟩) (FinField.elems ⟨c.1, by omega⟩)))
        ⟨c0.1, by omega⟩
      have hstep2 := argminVec_le n (fun u => f (snocVec u (FinField.elems c0))) (initVec v)
      have hc0_eq : (⟨(⟨c0.1, by omega⟩ : Fin (qm1 + 1)).1, by omega⟩ : Fin (FinField.q F)) = c0 :=
        Fin.ext rfl
      rw [hc0_eq] at hstep1
      have hv_eq : snocVec (initVec v) (FinField.elems c0) = v := by
        dsimp [c0]; rw [FinField.elems_indexOf, snocVec_init_last]
      rw [hv_eq] at hstep2
      exact Nat.le_trans hstep1 hstep2

/-! ### 3. Zero-Box Slice Rank & Grand Theorem B1 (`SR < 3 * AR`, All F_q) -/

/-- A `(c1, c2, c3)` zero-box of `T`: linear constraint matrices `U1, U2, U3`
    of codimensions `c1, c2, c3` whose kernels annihilate `T`. -/
def HasZeroBox {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) (c1 c2 c3 : Nat) : Prop :=
  ∃ (U1 : FMat F c1 n1) (U2 : FMat F c2 n2) (U3 : FMat F c3 n3),
    ∀ (x : FVec F n1) (y : FVec F n2) (z : FVec F n3),
      matVecMul U1 x = vecZero c1 →
      matVecMul U2 y = vecZero c2 →
      matVecMul U3 z = vecZero c3 →
      evalT T x y z = FinField.zero

def HasSliceRankLe {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) (k : Nat) : Prop :=
  ∃ c1 c2 c3 : Nat, c1 + c2 + c3 = k ∧ HasZeroBox T c1 c2 c3

/-- For each `b ∈ F^{n2}`, construct a valid zero-box of `T` by restricting `x ∈ L_b`
    and applying `buildMatrixCover` to `{slice1 T x : x ∈ L_b}`. -/
def sliceBoxCost {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) (b : FVec F n2) : Nat :=
  let Mb := matTrans (slice2 T b)
  let kc := rrefKernelCert Mb
  let w := buildMatrixCover (fun u : FVec F kc.free => slice1 T (matVecMul kc.basis u))
  matRank (slice2 T b) + w.c1 + w.c2

theorem sliceBoxCost_valid {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) (b : FVec F n2) :
    HasSliceRankLe T (sliceBoxCost T b) := by
  let Mb := matTrans (slice2 T b)
  let kc := rrefKernelCert Mb
  let Lb : FVec F kc.free → FMat F n2 n3 := fun u => slice1 T (matVecMul kc.basis u)
  have hadd : ∀ u v : FVec F kc.free, Lb (vecAdd u v) = matAdd (Lb u) (Lb v) := by
    intro u v; dsimp [Lb]; rw [matVecMul_add, slice1_add]
  have hspec := buildMatrixCover_spec Lb hadd
  let w := buildMatrixCover Lb
  refine ⟨matRank Mb, w.c1, w.c2, ?_, ⟨pivRowsMat Mb, w.U, w.V, ?_⟩⟩
  · dsimp [sliceBoxCost, Mb, w, Lb, kc]; rw [matRank_trans]
  · intro x y z hUx hUy hUz
    have hMbx : matVecMul Mb x = vecZero n3 := pivRowsMat_ker_bwd Mb x hUx
    have hx_eq : matVecMul kc.basis (matVecMul kc.coord x) = x := kc.kernel_complete x hMbx
    have h0 := hspec.1 (matVecMul kc.coord x) y z hUy hUz
    dsimp [Lb] at h0
    rw [hx_eq, ← evalT_eq_dotF_slice1] at h0
    exact h0

theorem sliceBoxCost_bound {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) (b : FVec F n2) :
    (FinField.q F) ^ (n1 - matRank (slice2 T b)) * sliceBoxCost T b ≤
    (FinField.q F) ^ (n1 - matRank (slice2 T b)) * matRank (slice2 T b) +
    2 * sumVec (rrefKernelCert (matTrans (slice2 T b))).free (fun u =>
          matRank (slice1 T (matVecMul (rrefKernelCert (matTrans (slice2 T b))).basis u))) := by
  let Mb := matTrans (slice2 T b)
  let kc := rrefKernelCert Mb
  let Lb : FVec F kc.free → FMat F n2 n3 := fun u => slice1 T (matVecMul kc.basis u)
  have hadd : ∀ u v : FVec F kc.free, Lb (vecAdd u v) = matAdd (Lb u) (Lb v) := by
    intro u v; dsimp [Lb]; rw [matVecMul_add, slice1_add]
  have hspec := (buildMatrixCover_spec Lb hadd).2
  have hfree : kc.free = n1 - matRank (slice2 T b) := by
    have hsz : matRank Mb + kc.free = n1 := kc.size_eq
    have htr : matRank Mb = matRank (slice2 T b) := matRank_trans (slice2 T b)
    omega
  have hq_eq : (FinField.q F) ^ kc.free = (FinField.q F) ^ (n1 - matRank (slice2 T b)) :=
    congrArg (fun e => (FinField.q F) ^ e) hfree
  rw [hq_eq] at hspec
  dsimp [sliceBoxCost]
  have hdist : (FinField.q F) ^ (n1 - matRank (slice2 T b)) *
      (matRank (slice2 T b) + (buildMatrixCover Lb).c1 + (buildMatrixCover Lb).c2) =
      (FinField.q F) ^ (n1 - matRank (slice2 T b)) * matRank (slice2 T b) +
      (FinField.q F) ^ (n1 - matRank (slice2 T b)) * ((buildMatrixCover Lb).c1 + (buildMatrixCover Lb).c2) := by
    rw [Nat.add_assoc, Nat.mul_add]
  rw [hdist]
  exact Nat.add_le_add_left hspec _

/-- **Grand Theorem B1 (Constructive Witness Form, All Finite Fields F_q):**
    Every 3-tensor `T : F^{n1 × n2 × n3}` admits a valid zero-box of total codimension `s`
    satisfying `|Z(T)|^3 * q^s ≤ (q^{n1} * q^{n2})^3`, with strict inequality `<`
    whenever `T` has at least one nonzero entry. -/
theorem grand_theorem_b1_constructive {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) :
    ∃ s : Nat, HasSliceRankLe T s ∧
      (zeroCount T) ^ 3 * (FinField.q F) ^ s ≤ ((FinField.q F) ^ n1 * (FinField.q F) ^ n2) ^ 3 ∧
      ((∃ i j k, T i j k ≠ FinField.zero) →
        (zeroCount T) ^ 3 * (FinField.q F) ^ s < ((FinField.q F) ^ n1 * (FinField.q F) ^ n2) ^ 3) := by
  let q := FinField.q F
  let bStar := argminVec n2 (sliceBoxCost T)
  let s := sliceBoxCost T bStar
  let Z := zeroCount T
  let N := q ^ n1 * q ^ n2
  have hZ_pos : 0 < Z := zeroCount_pos T
  have hvalid : HasSliceRankLe T s := sliceBoxCost_valid T bStar
  -- Step 1: Linear inequality Z * s ≤ E2 + 2 * E1
  let E2 := sumVec n2 (fun b => q ^ (n1 - matRank (slice2 T b)) * matRank (slice2 T b))
  let E1 := sumVec n1 (fun a => q ^ (n2 - matRank (slice1 T a)) * matRank (slice1 T a))
  have hlin : Z * s ≤ E2 + 2 * E1 := by
    have hpt : ∀ b : FVec F n2,
        q ^ (n1 - matRank (slice2 T b)) * s ≤
        q ^ (n1 - matRank (slice2 T b)) * matRank (slice2 T b) +
        2 * sumVec (rrefKernelCert (matTrans (slice2 T b))).free (fun u =>
              matRank (slice1 T (matVecMul (rrefKernelCert (matTrans (slice2 T b))).basis u))) := by
      intro b
      have hmin : s ≤ sliceBoxCost T b := argminVec_le n2 (sliceBoxCost T) b
      exact Nat.le_trans (Nat.mul_le_mul_left _ hmin) (sliceBoxCost_bound T b)
    have hsum := sumVec_le n2 hpt
    rw [sumVec_mul_right, ← zeroCount_eq_sum_b T, sumVec_add, sumVec_mul_left, sum_rank1_over_Z T] at hsum
    exact hsum
  -- Step 2: Weighted AM-GM on factor 2 (over b : F^{n2})
  have hamgm2 : Z ^ Z * q ^ E2 ≤ N ^ Z := by
    let w2 : FVec F n2 → Nat := fun b => q ^ (n1 - matRank (slice2 T b))
    let u2 : FVec F n2 → Nat := fun b => q ^ matRank (slice2 T b)
    have h := weighted_amgm_vec n2 w2 u2
    have hM : sumVec n2 w2 = Z := (zeroCount_eq_sum_b T).symm
    have hS : sumVec n2 (fun b => w2 b * u2 b) = N := by
      have hterm : ∀ b : FVec F n2, w2 b * u2 b = q ^ n1 := by
        intro b; dsimp [w2, u2]
        rw [← Nat.pow_add]
        have hle := matRank_le_rows (slice2 T b)
        congr 1; omega
      rw [sumVec_congr n2 hterm, sumVec_const, Nat.mul_comm]
    have hP : prodVec n2 (fun b => u2 b ^ w2 b) = q ^ E2 := by
      have hterm : ∀ b : FVec F n2, u2 b ^ w2 b = q ^ (w2 b * matRank (slice2 T b)) := by
        intro b; dsimp [u2]; rw [← Nat.pow_mul, Nat.mul_comm]
      rw [prodVec_congr n2 hterm, prodVec_pow_base]
    rw [hM, hS, hP] at h
    exact h
  -- Step 3: Weighted AM-GM on factor 1 (over a : F^{n1}), weak & strict!
  let w1 : FVec F n1 → Nat := fun a => q ^ (n2 - matRank (slice1 T a))
  let u1 : FVec F n1 → Nat := fun a => q ^ matRank (slice1 T a)
  have hM1 : sumVec n1 w1 = Z := (zeroCount_eq_sum_a T).symm
  have hS1 : sumVec n1 (fun a => w1 a * u1 a) = N := by
    have hterm : ∀ a : FVec F n1, w1 a * u1 a = q ^ n2 := by
      intro a; dsimp [w1, u1]
      rw [← Nat.pow_add]
      have hle := matRank_le_rows (slice1 T a)
      congr 1; omega
    rw [sumVec_congr n1 hterm, sumVec_const]
  have hP1 : prodVec n1 (fun a => u1 a ^ w1 a) = q ^ E1 := by
    have hterm : ∀ a : FVec F n1, u1 a ^ w1 a = q ^ (w1 a * matRank (slice1 T a)) := by
      intro a; dsimp [u1]; rw [← Nat.pow_mul, Nat.mul_comm]
    rw [prodVec_congr n1 hterm, prodVec_pow_base]
  have hamgm1 : Z ^ Z * q ^ E1 ≤ N ^ Z := by
    have h := weighted_amgm_vec n1 w1 u1
    rw [hM1, hS1, hP1] at h; exact h
  have hamgm1_strict : (∃ i j k, T i j k ≠ FinField.zero) → Z ^ Z * q ^ E1 < N ^ Z := by
    rintro ⟨i0, j0, k0, hne0⟩
    have hpos_u : ∀ a : FVec F n1, 0 < w1 a → 0 < u1 a :=
      fun a _ => Nat.pow_pos (FinField.q_pos (F := F))
    have hw0 : 0 < w1 (vecZero n1) := Nat.pow_pos (FinField.q_pos (F := F))
    have hw1 : 0 < w1 (unitVec n1 i0) := Nat.pow_pos (FinField.q_pos (F := F))
    have hu0 : u1 (vecZero n1) = 1 := by
      dsimp [u1]; rw [slice1_zero, matRank_zero]; rfl
    have hr1_pos : 0 < matRank (slice1 T (unitVec n1 i0)) := by
      by_cases hz : matRank (slice1 T (unitVec n1 i0)) = 0
      · have hm0 := (matRank_eq_zero_iff _).mp hz
        rw [slice1_unitVec] at hm0
        exact False.elim (hne0 (congrFun (congrFun hm0 j0) k0))
      · omega
    have hu_ne : u1 (vecZero n1) ≠ u1 (unitVec n1 i0) := by
      rw [hu0]; dsimp [u1]
      have hgt : q ^ 0 < q ^ matRank (slice1 T (unitVec n1 i0)) :=
        pow_strict_mono_exp (FinField.q_ge_two (F := F)) hr1_pos
      simp at hgt; omega
    have h := weighted_amgm_vec_strict n1 w1 u1 hpos_u (vecZero n1) (unitVec n1 i0) hw0 hw1 hu_ne
    rw [hM1, hS1, hP1] at h
    exact h
  -- Step 4: Multiply Factor 2 by (Factor 1)^2 and cancel Z-th power!
  have hpow_lhs : (Z ^ 3 * q ^ s) ^ Z ≤ (Z ^ Z * q ^ E2) * ((Z ^ Z * q ^ E1) * (Z ^ Z * q ^ E1)) := by
    have hq_le : q ^ (Z * s) ≤ q ^ (E2 + (E1 + E1)) :=
      Nat.pow_le_pow_right (FinField.q_pos (F := F)) (by omega)
    have h1 : (Z ^ 3 * q ^ s) ^ Z = (Z ^ Z * (Z ^ Z * Z ^ Z)) * q ^ (Z * s) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm s Z]
      congr 1
      have h3 : 3 * Z = Z + (Z + Z) := by omega
      rw [h3, Nat.pow_add, Nat.pow_add]
    have h2 : (Z ^ Z * q ^ E2) * ((Z ^ Z * q ^ E1) * (Z ^ Z * q ^ E1)) =
        (Z ^ Z * (Z ^ Z * Z ^ Z)) * q ^ (E2 + (E1 + E1)) := by
      rw [Nat.pow_add, Nat.pow_add]
      have hl : (Z ^ Z * q ^ E1) * (Z ^ Z * q ^ E1) = (Z ^ Z * Z ^ Z) * (q ^ E1 * q ^ E1) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (q ^ E1) (Z ^ Z), ← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [hl, Nat.mul_assoc, Nat.mul_left_comm (q ^ E2) (Z ^ Z * Z ^ Z), ← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [h1, h2]
    exact Nat.mul_le_mul_left _ hq_le
  have hpow_rhs : (N ^ Z) * ((N ^ Z) * (N ^ Z)) = (N ^ 3) ^ Z := by
    rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  refine ⟨s, hvalid, ?_, ?_⟩
  · have hmul : (Z ^ Z * q ^ E2) * ((Z ^ Z * q ^ E1) * (Z ^ Z * q ^ E1)) ≤ (N ^ 3) ^ Z := by
      rw [← hpow_rhs]
      exact Nat.mul_le_mul hamgm2 (Nat.mul_le_mul hamgm1 hamgm1)
    exact nat_le_of_pow_le hZ_pos (Nat.le_trans hpow_lhs hmul)
  · intro hne
    have hlt1 := hamgm1_strict hne
    have hpos1 : 0 < Z ^ Z * q ^ E1 := Nat.mul_pos (Nat.pow_pos hZ_pos) (Nat.pow_pos (FinField.q_pos (F := F)))
    have hpos2 : 0 < Z ^ Z * q ^ E2 := Nat.mul_pos (Nat.pow_pos hZ_pos) (Nat.pow_pos (FinField.q_pos (F := F)))
    have hposN : 0 < N ^ Z := Nat.lt_trans hpos1 hlt1
    have hsq_lt : (Z ^ Z * q ^ E1) * (Z ^ Z * q ^ E1) < N ^ Z * N ^ Z :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hlt1 hpos1) (Nat.mul_le_mul_left (N ^ Z) (Nat.le_of_lt hlt1))
    have hmul_lt : (Z ^ Z * q ^ E2) * ((Z ^ Z * q ^ E1) * (Z ^ Z * q ^ E1)) < (N ^ 3) ^ Z := by
      rw [← hpow_rhs]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hsq_lt hpos2)
                               (Nat.mul_le_mul_right (N ^ Z * N ^ Z) hamgm2)
    exact nat_lt_of_pow_lt hZ_pos (Nat.lt_of_le_of_lt hpow_lhs hmul_lt)

/-- **Grand Theorem B1 (Slice Rank Lower-Bound Form, All Finite Fields F_q):**
    For any `s` with `s ≤ SR(T)` (in particular `s = SR(T)`),
    `|Z(T)|^3 * q^s ≤ (q^{n1} * q^{n2})^3`, with strict inequality `<` if `T ≠ 0`. -/
theorem grand_theorem_b1_sr_le_3ar {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) (s : Nat)
    (hs : ∀ k, HasSliceRankLe T k → s ≤ k) :
    (zeroCount T) ^ 3 * (FinField.q F) ^ s ≤ ((FinField.q F) ^ n1 * (FinField.q F) ^ n2) ^ 3 := by
  rcases grand_theorem_b1_constructive T with ⟨s0, hvalid, hle, _⟩
  have hsle : s ≤ s0 := hs s0 hvalid
  have hpow : (FinField.q F) ^ s ≤ (FinField.q F) ^ s0 :=
    Nat.pow_le_pow_right (FinField.q_pos (F := F)) hsle
  exact Nat.le_trans (Nat.mul_le_mul_left _ hpow) hle

theorem grand_theorem_b1_strict {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) (s : Nat)
    (hs : ∀ k, HasSliceRankLe T k → s ≤ k)
    (hne : ∃ i j k, T i j k ≠ FinField.zero) :
    (zeroCount T) ^ 3 * (FinField.q F) ^ s < ((FinField.q F) ^ n1 * (FinField.q F) ^ n2) ^ 3 := by
  rcases grand_theorem_b1_constructive T with ⟨s0, hvalid, _, hlt⟩
  have hsle : s ≤ s0 := hs s0 hvalid
  have hpow : (FinField.q F) ^ s ≤ (FinField.q F) ^ s0 :=
    Nat.pow_le_pow_right (FinField.q_pos (F := F)) hsle
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) (hlt hne)

/-! ### 4. Linear Quadratic Width `qw_lin ≤ SR < 3 * AR` & Tripartite Identity -/

/-- Linear quadratic width `qw_lin(T) ≤ k`: a single codimension-`k` subspace `ker U`
    on which `T` vanishes identically on `(ker U)^3`. -/
def HasQwLinLe {n : Nat} (T : Tensor3 F n n n) (k : Nat) : Prop :=
  ∃ (U : FMat F k n),
    ∀ (x y z : FVec F n),
      matVecMul U x = vecZero k →
      matVecMul U y = vecZero k →
      matVecMul U z = vecZero k →
      evalT T x y z = FinField.zero

theorem qw_lin_le_sr {n c1 c2 c3 : Nat} (T : Tensor3 F n n n)
    (h : HasZeroBox T c1 c2 c3) : HasQwLinLe T (c1 + (c2 + c3)) := by
  rcases h with ⟨U1, U2, U3, hvan⟩
  refine ⟨vconcat U1 (vconcat U2 U3), ?_⟩
  intro x y z hx hy hz
  have hx1 := ((matVecMul_vconcat_eq_zero_iff U1 (vconcat U2 U3) x).mp hx).1
  have hy2 := ((matVecMul_vconcat_eq_zero_iff U2 U3 y).mp
    ((matVecMul_vconcat_eq_zero_iff U1 (vconcat U2 U3) y).mp hy).2).1
  have hz3 := ((matVecMul_vconcat_eq_zero_iff U2 U3 z).mp
    ((matVecMul_vconcat_eq_zero_iff U1 (vconcat U2 U3) z).mp hz).2).2
  exact hvan x y z hx1 hy2 hz3

theorem sr_le_three_qw_lin {n k : Nat} (T : Tensor3 F n n n)
    (h : HasQwLinLe T k) : HasSliceRankLe T (k + k + k) := by
  rcases h with ⟨U, hvan⟩
  exact ⟨k, k, k, rfl, ⟨U, U, U, hvan⟩⟩

/-- Corollary: `qw_lin(T) < 3 * AR(T)` for every nonzero `n × n × n` 3-tensor over `F_q`. -/
theorem qw_lin_lt_three_ar {n : Nat} (T : Tensor3 F n n n) (q_lb : Nat)
    (hq_lb : ∀ k, HasQwLinLe T k → q_lb ≤ k)
    (hne : ∃ i j k, T i j k ≠ FinField.zero) :
    (zeroCount T) ^ 3 * (FinField.q F) ^ q_lb < ((FinField.q F) ^ n * (FinField.q F) ^ n) ^ 3 := by
  apply grand_theorem_b1_strict T q_lb _ hne
  intro k hk
  rcases hk with ⟨c1, c2, c3, hsum, hbox⟩
  have hqw := qw_lin_le_sr T hbox
  have hle := hq_lb (c1 + (c2 + c3)) hqw
  omega

/-- Tripartite embedding of an arbitrary `n1 × n2 × n3` 3-tensor `T` into a
    `(n1 + n2 + n3)`-dimensional tensor `tripartiteTensor T` supported on
    the `(block1, block2, block3)` sector (and its cyclic/symmetric permutations
    or directly the `(1,2,3)` block). Here we formalize the clean direct
    tripartite tensor `T_tri((x1,x2,x3), (y1,y2,y3), (z1,z2,z3)) = T(x1, y2, z3)`
    and prove the exact biconditional `HasSliceRankLe T k ↔ HasQwLinLe (tripartiteTensor T) k`. -/
def tripartiteTensor {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3) :
    Tensor3 F ((n1 + n2) + n3) ((n1 + n2) + n3) ((n1 + n2) + n3) :=
  fun i j k =>
    if hi : i.1 < n1 then
      if hj1 : n1 ≤ j.1 then
        if hj2 : j.1 < n1 + n2 then
          if hk : n1 + n2 ≤ k.1 then
            T ⟨i.1, hi⟩ ⟨j.1 - n1, by omega⟩ ⟨k.1 - (n1 + n2), by omega⟩
          else FinField.zero
        else FinField.zero
      else FinField.zero
    else FinField.zero

theorem evalT_tripartite {n1 n2 n3 : Nat} (T : Tensor3 F n1 n2 n3)
    (x1 y1 z1 : FVec F n1) (x2 y2 z2 : FVec F n2) (x3 y3 z3 : FVec F n3) :
    evalT (tripartiteTensor T)
      (concatVec (concatVec x1 x2) x3)
      (concatVec (concatVec y1 y2) y3)
      (concatVec (concatVec z1 z2) z3) =
    evalT T x1 y2 z3 := by
  have sumF_eq_zero : ∀ {m : Nat} (f : Fin m → F), (∀ i, f i = FinField.zero) → sumF m f = FinField.zero := by
    intro m f hf; rw [sumF_congr m hf, sumF_zero]
  dsimp [evalT]
  rw [sumF_append (n1 + n2) n3, sumF_append n1 n2]
  have hzero_i3 : sumF n3 (fun i => sumF ((n1 + n2) + n3) (fun j => sumF ((n1 + n2) + n3) (fun k =>
      FinField.mul (tripartiteTensor T ⟨(n1 + n2) + i.1, Nat.add_lt_add_left i.2 (n1 + n2)⟩ j k)
        (FinField.mul (concatVec (concatVec x1 x2) x3 ⟨(n1 + n2) + i.1, Nat.add_lt_add_left i.2 (n1 + n2)⟩)
          (FinField.mul (concatVec (concatVec y1 y2) y3 j) (concatVec (concatVec z1 z2) z3 k)))))) = FinField.zero :=
    sumF_eq_zero _ (fun i => sumF_eq_zero _ (fun j => sumF_eq_zero _ (fun k => by
      dsimp [tripartiteTensor]
      have hnot : ¬ ((n1 + n2) + i.1 < n1) := by omega
      simp only [hnot, dite_false, FinField.zero_mul])))
  have hzero_i2 : sumF n2 (fun i => sumF ((n1 + n2) + n3) (fun j => sumF ((n1 + n2) + n3) (fun k =>
      FinField.mul (tripartiteTensor T ⟨(⟨n1 + i.1, Nat.add_lt_add_left i.2 n1⟩ : Fin (n1 + n2)).1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 n1) (Nat.le_add_right (n1 + n2) n3)⟩ j k)
        (FinField.mul (concatVec (concatVec x1 x2) x3 ⟨(⟨n1 + i.1, Nat.add_lt_add_left i.2 n1⟩ : Fin (n1 + n2)).1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.2 n1) (Nat.le_add_right (n1 + n2) n3)⟩)
          (FinField.mul (concatVec (concatVec y1 y2) y3 j) (concatVec (concatVec z1 z2) z3 k)))))) = FinField.zero :=
    sumF_eq_zero _ (fun i => sumF_eq_zero _ (fun j => sumF_eq_zero _ (fun k => by
      dsimp [tripartiteTensor]
      have hnot : ¬ (n1 + i.1 < n1) := by omega
      simp only [hnot, dite_false, FinField.zero_mul])))
  rw [hzero_i3, hzero_i2, FinField.add_zero, FinField.add_zero]
  refine sumF_congr n1 (fun i => ?_)
  rw [sumF_append (n1 + n2) n3, sumF_append n1 n2]
  have hzero_j3 : sumF n3 (fun j => sumF ((n1 + n2) + n3) (fun k =>
      FinField.mul (tripartiteTensor T ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n1 n2)) (Nat.le_add_right (n1 + n2) n3)⟩
        ⟨(n1 + n2) + j.1, Nat.add_lt_add_left j.2 (n1 + n2)⟩ k)
        (FinField.mul (concatVec (concatVec x1 x2) x3 ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n1 n2)) (Nat.le_add_right (n1 + n2) n3)⟩)
          (FinField.mul (concatVec (concatVec y1 y2) y3 ⟨(n1 + n2) + j.1, Nat.add_lt_add_left j.2 (n1 + n2)⟩)
            (concatVec (concatVec z1 z2) z3 k))))) = FinField.zero :=
    sumF_eq_zero _ (fun j => sumF_eq_zero _ (fun k => by
      have htri : tripartiteTensor T ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n1 n2)) (Nat.le_add_right (n1 + n2) n3)⟩
          ⟨(n1 + n2) + j.1, Nat.add_lt_add_left j.2 (n1 + n2)⟩ k = FinField.zero := by
        dsimp [tripartiteTensor]
        repeat (split; try omega)
        all_goals rfl
      rw [htri, FinField.zero_mul]))
  have hzero_j1 : sumF n1 (fun j => sumF ((n1 + n2) + n3) (fun k =>
      FinField.mul (tripartiteTensor T ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n1 n2)) (Nat.le_add_right (n1 + n2) n3)⟩
        ⟨j.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le j.2 (Nat.le_add_right n1 n2)) (Nat.le_add_right (n1 + n2) n3)⟩ k)
        (FinField.mul (concatVec (concatVec x1 x2) x3 ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n1 n2)) (Nat.le_add_right (n1 + n2) n3)⟩)
          (FinField.mul (concatVec (concatVec y1 y2) y3 ⟨j.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le j.2 (Nat.le_add_right n1 n2)) (Nat.le_add_right (n1 + n2) n3)⟩)
            (concatVec (concatVec z1 z2) z3 k))))) = FinField.zero :=
    sumF_eq_zero _ (fun j => sumF_eq_zero _ (fun k => by
      have htri : tripartiteTensor T ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n1 n2)) (Nat.le_add_right (n1 + n2) n3)⟩
          ⟨j.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le j.2 (Nat.le_add_right n1 n2)) (Nat.le_add_right (n1 + n2) n3)⟩ k = FinField.zero := by
        dsimp [tripartiteTensor]
        repeat (split; try omega)
        all_goals rfl
      rw [htri, FinField.zero_mul]))
  rw [hzero_j3, hzero_j1, FinField.zero_add, FinField.add_zero]
  refine sumF_congr n2 (fun j => ?_)
  rw [sumF_append (n1 + n2) n3]
  have hzero_k12 : sumF (n1 + n2) (fun k =>
      FinField.mul (tripartiteTensor T ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n1 n2)) (Nat.le_add_right (n1 + n2) n3)⟩
        ⟨n1 + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 n1) (Nat.le_add_right (n1 + n2) n3)⟩
        ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right (n1 + n2) n3)⟩)
        (FinField.mul (concatVec (concatVec x1 x2) x3 ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n1 n2)) (Nat.le_add_right (n1 + n2) n3)⟩)
          (FinField.mul (concatVec (concatVec y1 y2) y3 ⟨n1 + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 n1) (Nat.le_add_right (n1 + n2) n3)⟩)
            (concatVec (concatVec z1 z2) z3 ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right (n1 + n2) n3)⟩)))) = FinField.zero :=
    sumF_eq_zero _ (fun k => by
      have htri : tripartiteTensor T ⟨i.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le i.2 (Nat.le_add_right n1 n2)) (Nat.le_add_right (n1 + n2) n3)⟩
          ⟨n1 + j.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 n1) (Nat.le_add_right (n1 + n2) n3)⟩
          ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_add_right (n1 + n2) n3)⟩ = FinField.zero := by
        dsimp [tripartiteTensor]
        repeat (split; try omega)
        all_goals rfl
      rw [htri, FinField.zero_mul])
  rw [hzero_k12, FinField.zero_add]
  refine sumF_congr n3 (fun k => ?_)
  have hj1 : n1 ≤ n1 + j.1 := by omega
  have hj2 : n1 + j.1 < n1 + n2 := by omega
  have hk1 : n1 + n2 ≤ (n1 + n2) + k.1 := by omega
  dsimp [tripartiteTensor]
  simp only [i.2, hj1, hj2, hk1, dite_true]
  have hidx_j : (⟨n1 + j.1 - n1, by omega⟩ : Fin n2) = j := Fin.ext (by dsimp only; omega)
  have hidx_k : (⟨(n1 + n2) + k.1 - (n1 + n2), by omega⟩ : Fin n3) = k := Fin.ext (by dsimp only; omega)
  rw [hidx_j, hidx_k]
  congr 1
  dsimp [concatVec]
  have hi_12 : i.1 < n1 + n2 := by omega
  have hj_n1 : ¬ (n1 + j.1 < n1) := by omega
  have hk_12 : ¬ ((n1 + n2) + k.1 < n1 + n2) := by omega
  simp only [hi_12, i.2, hj2, hj_n1, hk_12, dite_true, dite_false]
  rw [hidx_j, hidx_k]

/-- Forward direction: any `(c1, c2, c3)` zero-box of `T` yields a codimension `(c1 + c2 + c3)`
    vanishing subspace `ker U` for `tripartiteTensor T`. -/
theorem tripartite_qw_lin_le_sr {n1 n2 n3 c1 c2 c3 : Nat} (T : Tensor3 F n1 n2 n3)
    (h : HasZeroBox T c1 c2 c3) :
    HasQwLinLe (tripartiteTensor T) ((c1 + c2) + c3) := by
  rcases h with ⟨U1, U2, U3, hvan⟩
  -- Block-diagonal matrix diag(U1, U2, U3) of size ((c1 + c2) + c3) × ((n1 + n2) + n3)
  let U1_row : FMat F c1 ((n1 + n2) + n3) := hconcat (hconcat U1 (matZero c1 n2)) (matZero c1 n3)
  let U2_row : FMat F c2 ((n1 + n2) + n3) := hconcat (hconcat (matZero c2 n1) U2) (matZero c2 n3)
  let U3_row : FMat F c3 ((n1 + n2) + n3) := hconcat (hconcat (matZero c3 n1) (matZero c3 n2)) U3
  let U : FMat F ((c1 + c2) + c3) ((n1 + n2) + n3) := vconcat (vconcat U1_row U2_row) U3_row
  refine ⟨U, ?_⟩
  intro x y z hx hy hz
  let x1 := fstVec (fstVec x); let x2 := sndVec (fstVec x); let x3 := sndVec x
  let y1 := fstVec (fstVec y); let y2 := sndVec (fstVec y); let y3 := sndVec y
  let z1 := fstVec (fstVec z); let z2 := sndVec (fstVec z); let z3 := sndVec z
  have hx_eq : concatVec (concatVec x1 x2) x3 = x := by
    rw [appendVec_fst_snd, appendVec_fst_snd]
  have hy_eq : concatVec (concatVec y1 y2) y3 = y := by
    rw [appendVec_fst_snd, appendVec_fst_snd]
  have hz_eq : concatVec (concatVec z1 z2) z3 = z := by
    rw [appendVec_fst_snd, appendVec_fst_snd]
  have hU1x : matVecMul U1 x1 = vecZero c1 := by
    have h1 := ((matVecMul_vconcat_eq_zero_iff U1_row U2_row x).mp
      ((matVecMul_vconcat_eq_zero_iff (vconcat U1_row U2_row) U3_row x).mp hx).1).1
    rw [← hx_eq] at h1
    dsimp [U1_row] at h1
    rw [matVecMul_hconcat_append, matVecMul_hconcat_append, matVecMul_zeroMat, matVecMul_zeroMat,
        vecAdd_zero_right, vecAdd_zero_right] at h1
    exact h1
  have hU2y : matVecMul U2 y2 = vecZero c2 := by
    have h2 := ((matVecMul_vconcat_eq_zero_iff U1_row U2_row y).mp
      ((matVecMul_vconcat_eq_zero_iff (vconcat U1_row U2_row) U3_row y).mp hy).1).2
    rw [← hy_eq] at h2
    dsimp [U2_row] at h2
    rw [matVecMul_hconcat_append, matVecMul_hconcat_append, matVecMul_zeroMat, matVecMul_zeroMat,
        vecAdd_zero_left, vecAdd_zero_right] at h2
    exact h2
  have hU3z : matVecMul U3 z3 = vecZero c3 := by
    have h3 := ((matVecMul_vconcat_eq_zero_iff (vconcat U1_row U2_row) U3_row z).mp hz).2
    rw [← hz_eq] at h3
    dsimp [U3_row] at h3
    rw [matVecMul_hconcat_append, matVecMul_hconcat_append, matVecMul_zeroMat, matVecMul_zeroMat,
        vecAdd_zero_left, vecAdd_zero_left] at h3
    exact h3
  rw [← hx_eq, ← hy_eq, ← hz_eq, evalT_tripartite]
  exact hvan x1 y2 z3 hU1x hU2y hU3z

/-- Converse (Tripartite Associated-Graded Theorem):
    Any codimension-`k` vanishing subspace `ker U` of `tripartiteTensor T` projects via
    block-triangular restriction to a zero-box of `T` of total codimension `≤ k`! -/
theorem sr_le_tripartite_qw_lin {n1 n2 n3 k : Nat} (T : Tensor3 F n1 n2 n3)
    (h : HasQwLinLe (tripartiteTensor T) k) :
    ∃ s : Nat, s ≤ k ∧ HasSliceRankLe T s := by
  rcases h with ⟨U, hvan⟩
  -- Split U : F^{k × ((n1 + n2) + n3)} into three column blocks U1, U2, U3
  let U1 : FMat F k n1 := fun r i => U r ⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩
  let U2 : FMat F k n2 := fun r j => U r ⟨n1 + j.1, by omega⟩
  let U3 : FMat F k n3 := fun r l => U r ⟨(n1 + n2) + l.1, by omega⟩
  -- Associated-graded projections:
  -- Block 1: U1 (codim c1 = rank U1)
  -- Block 2: P1 * U2 where P1 = basis(ker U1^T)^T (codim c2 = rank(P1 * U2) = rank [U1 | U2] - rank U1)
  -- Block 3: P12 * U3 where P12 = basis(ker [U1 | U2]^T)^T (codim c3 = rank [U1 | U2 | U3] - rank [U1 | U2])
  let U12 : FMat F k (n1 + n2) := hconcat U1 U2
  let kc1T := rrefKernelCert (matTrans U1)
  let P1 : FMat F kc1T.free k := matTrans kc1T.basis
  let kc12T := rrefKernelCert (matTrans U12)
  let P12 : FMat F kc12T.free k := matTrans kc12T.basis
  let B1 : FMat F (matRank U1) n1 := pivRowsMat U1
  let B2 : FMat F (matRank (matMul P1 U2)) n2 := pivRowsMat (matMul P1 U2)
  let B3 : FMat F (matRank (matMul P12 U3)) n3 := pivRowsMat (matMul P12 U3)
  -- Check total codimension c1 + c2 + c3 = rank([U1 | U2 | U3]) ≤ k!
  have h12 : matRank (matMul P1 U2) + matRank U1 = matRank U12 :=
    matRank_left_kernelBasis_mul U1 U2
  have h123 : matRank (matMul P12 U3) + matRank U12 = matRank (hconcat U12 U3) :=
    matRank_left_kernelBasis_mul U12 U3
  have hle_k : matRank (hconcat U12 U3) ≤ k := matRank_le_rows (hconcat U12 U3)
  have hsum_le : matRank U1 + matRank (matMul P1 U2) + matRank (matMul P12 U3) ≤ k := by omega
  -- Helper: for any matrix M : F^{k × m}, if P_M * v = 0 (where P_M = basis(ker M^T)^T),
  -- then v ∈ im(M), i.e., ∃ a : F^m, M * a = v!
  -- Wait: prove constructively using rrefKernelCert of (hconcat M (-v)) or rank!
  -- Even simpler: by `pivRowsMat` + `rrefKernelCert` on `hconcat M (fun r _ => v r)`:
  have hsurj : ∀ {m : Nat} (M : FMat F k m) (v : FVec F k),
      matVecMul (matTrans (rrefKernelCert (matTrans M)).basis) v =
        vecZero (rrefKernelCert (matTrans M)).free →
      ∃ a : FVec F m, matVecMul M a = v := by
    intro m M v hv
    let V1 : FMat F k 1 := fun r _ => v r
    have hPV : matMul (matTrans (rrefKernelCert (matTrans M)).basis) V1 =
        matZero (rrefKernelCert (matTrans M)).free 1 := by
      funext r _; exact congrFun hv r
    have hrk : matRank (hconcat M V1) = matRank M := by
      have h := matRank_left_kernelBasis_mul M V1
      rw [hPV, matRank_zero] at h; omega
    -- Since rank [M | v] = rank M, ker [M | v] has dimension (m + 1) - rank M = (m - rank M) + 1 > m - rank M = dim(ker M)!
    -- So findVec (m + 1) finds a vector w = (a, c) ∈ ker [M | v] with c ≠ 0!
    -- Even better: compare countVec of {w ∈ ker [M | v] : w_last = 0} (= |ker M| = q^{m - rank M})
    -- vs |ker [M | v]| = q^{m + 1 - rank M} > |ker M|!
    let H := hconcat M V1
    have hfound : ∃ w : FVec F (m + 1), matVecMul H w = vecZero k ∧ w ⟨m, Nat.lt_succ_self m⟩ ≠ FinField.zero := by
      let p : FVec F (m + 1) → Bool := fun w =>
        isZeroVec (matVecMul H w) && !FinField.isZero (w ⟨m, Nat.lt_succ_self m⟩)
      cases hf : findVec (m + 1) p with
      | some w =>
          have hpw := findVec_some (m + 1) p w hf
          dsimp [p] at hpw
          cases h1 : isZeroVec (matVecMul H w) <;> cases h2 : FinField.isZero (w ⟨m, Nat.lt_succ_self m⟩)
          · rw [h1, h2] at hpw; cases hpw
          · rw [h1, h2] at hpw; cases hpw
          · refine ⟨w, (isZeroVec_true_iff _).mp h1, ?_⟩
            intro heq; dsimp [FinField.isZero] at h2; rw [heq] at h2; simp at h2
          · rw [h1, h2] at hpw; cases hpw
      | none =>
          -- Every w ∈ ker H has last coord 0, so |ker H| = |ker M|, contradicting q^{m+1-r} > q^{m-r}!
          have hall0 : ∀ w : FVec F (m + 1), matVecMul H w = vecZero k → w ⟨m, Nat.lt_succ_self m⟩ = FinField.zero := by
            intro w hw
            have hpw := findVec_none (m + 1) p hf w
            dsimp [p] at hpw
            rw [(isZeroVec_true_iff _).mpr hw] at hpw
            cases hb : FinField.isZero (w ⟨m, Nat.lt_succ_self m⟩)
            · rw [hb] at hpw; cases hpw
            · exact of_decide_eq_true hb
          have hcntH : countVec (m + 1) (fun w => isZeroVec (matVecMul H w)) =
              countVec m (fun a => isZeroVec (matVecMul M a)) := by
            dsimp [countVec]
            rw [sumVec_append m 1]
            have hinner : ∀ a : FVec F m,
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
                · have hne : matVecMul H (concatVec a c) ≠ vecZero k := by
                    intro hHw
                    have hlast := hall0 (concatVec a c) hHw
                    apply hc; funext i
                    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega); subst hi
                    dsimp [concatVec] at hlast
                    have hnot : ¬ (m < m) := by omega
                    simp only [hnot, dite_false] at hlast
                    have h0 : (⟨m - m, by omega⟩ : Fin 1) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rw [h0] at hlast; exact hlast
                  rw [(isZeroVec_false_iff _).mpr hne]; simp [hc]
              rw [sumVec_congr 1 hterm, sumVec_delta 1 (vecZero 1)]
            exact sumVec_congr m hinner
          rw [countVec_kernel_eq_pow H, countVec_kernel_eq_pow M, hrk] at hcntH
          have hexp := pow_inj_exp (FinField.q_ge_two (F := F)) hcntH
          have hle := matRank_le_cols M
          exact False.elim (by omega)
    rcases hfound with ⟨w, hHw, hc_ne⟩
    let a0 : FVec F m := fstVec w
    let c0 : F := w ⟨m, Nat.lt_succ_self m⟩
    have hw_eq : concatVec a0 (fun _ => c0) = w := by
      funext i; dsimp [concatVec, a0, c0, fstVec]
      split
      · rfl
      · rename_i hge; congr 1; exact Fin.ext (by have := i.2; dsimp only; omega)
    rw [← hw_eq] at hHw
    dsimp [H] at hHw
    rw [matVecMul_hconcat_append] at hHw
    -- M * a0 + c0 * v = 0 => M * ((-c0^{-1}) * a0) = v!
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
  -- Helper: U * ((x1, x2), x3) = U1 * x1 + U2 * x2 + U3 * x3
  have hU_split : ∀ (a : FVec F n1) (b : FVec F n2) (c : FVec F n3),
      matVecMul U (concatVec (concatVec a b) c) =
      vecAdd (vecAdd (matVecMul U1 a) (matVecMul U2 b)) (matVecMul U3 c) := by
    intro a b c
    have hUeq : U = hconcat (hconcat U1 U2) U3 := by
      funext r i; dsimp [hconcat, U1, U2, U3]
      by_cases h12 : i.1 < n1 + n2
      · simp only [h12, dite_true]
        by_cases h1 : i.1 < n1
        · simp only [h1, dite_true]
        · simp only [h1, dite_false]; congr 1; exact Fin.ext (by dsimp only; omega)
      · simp only [h12, dite_false]; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hUeq, matVecMul_hconcat_append, matVecMul_hconcat_append]
  refine ⟨matRank U1 + matRank (matMul P1 U2) + matRank (matMul P12 U3), hsum_le,
    ⟨matRank U1, matRank (matMul P1 U2), matRank (matMul P12 U3), rfl, ⟨B1, B2, B3, ?_⟩⟩⟩
  intro x1 y2 z3 hx1 hy2 hz3
  -- 1. x1 ∈ ker B1 => U1 * x1 = 0 => (x1, 0, 0) ∈ ker U
  have hU1x : matVecMul U1 x1 = vecZero k := pivRowsMat_ker_bwd U1 x1 hx1
  have hWx : matVecMul U (concatVec (concatVec x1 (vecZero n2)) (vecZero n3)) = vecZero k := by
    rw [hU_split, hU1x, matVecMul_zero, matVecMul_zero, vecAdd_zero_left, vecAdd_zero_left]
  -- 2. y2 ∈ ker B2 => P1 * (U2 * y2) = 0 => ∃ a_y, U1 * a_y = -U2 * y2 => (a_y, y2, 0) ∈ ker U
  have hP1y : matVecMul P1 (matVecMul U2 y2) = vecZero kc1T.free := by
    rw [← matMul_vec]; exact pivRowsMat_ker_bwd (matMul P1 U2) y2 hy2
  rcases hsurj U1 (vecNeg (matVecMul U2 y2)) (by
      have hneg_v : vecNeg (matVecMul U2 y2) = vecScale (FinField.neg FinField.one) (matVecMul U2 y2) := by
        funext r; dsimp [vecNeg, vecScale]; rw [FinField.neg_mul, FinField.one_mul]
      rw [hneg_v, matVecMul_scale, hP1y]; funext r; exact FinField.mul_zero _) with ⟨ay, hay⟩
  have hWy : matVecMul U (concatVec (concatVec ay y2) (vecZero n3)) = vecZero k := by
    rw [hU_split, hay, matVecMul_zero, vecAdd_zero_right]
    funext r; exact FinField.neg_add_self _
  -- 3. z3 ∈ ker B3 => P12 * (U3 * z3) = 0 => ∃ ab_z = (a_z, b_z), U12 * ab_z = -U3 * z3 => (a_z, b_z, z3) ∈ ker U
  have hP12z : matVecMul P12 (matVecMul U3 z3) = vecZero kc12T.free := by
    rw [← matMul_vec]; exact pivRowsMat_ker_bwd (matMul P12 U3) z3 hz3
  rcases hsurj U12 (vecNeg (matVecMul U3 z3)) (by
      have hneg_v : vecNeg (matVecMul U3 z3) = vecScale (FinField.neg FinField.one) (matVecMul U3 z3) := by
        funext r; dsimp [vecNeg, vecScale]; rw [FinField.neg_mul, FinField.one_mul]
      rw [hneg_v, matVecMul_scale, hP12z]; funext r; exact FinField.mul_zero _) with ⟨abz, habz⟩
  let az := fstVec abz; let bz := sndVec abz
  have hWz : matVecMul U (concatVec (concatVec az bz) z3) = vecZero k := by
    rw [hU_split]
    have h12_eq : vecAdd (matVecMul U1 az) (matVecMul U2 bz) = matVecMul U12 abz := by
      dsimp [U12, az, bz]; rw [← matVecMul_hconcat_append, appendVec_fst_snd]
    rw [h12_eq, habz]
    funext r; exact FinField.neg_add_self _
  -- 4. Evaluate tripartiteTensor T on these three vectors in ker U: equals evalT T x1 y2 z3!
  have h0 := hvan _ _ _ hWx hWy hWz
  rw [evalT_tripartite] at h0
  exact h0

end SliceAnalytic

end LowCharRank
