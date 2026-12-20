/-
  LowCharRank.FinFieldCore — Choice-free finite field abstraction (F_2, F_3, F_4, F_16),
  constructive rectangular Gaussian elimination (KernelCert, matRank, matNullity,
  rank-nullity, transpose rank, kernel counting q^(n - rank)), and pure-Nat
  constructive swap AM-GM (weak and strict).

  Pure-core Lean 4 (v4.35.0): zero mathlib, complete kernel-checked proofs,
  zero choice axioms (strictly within [propext, Quot.sound]).
-/

namespace LowCharRank

/-! ### 1. Basic Fin utilities -/

def beqFin {n : Nat} (i j : Fin n) : Bool := i.1 == j.1

theorem beqFin_self {n : Nat} (i : Fin n) : beqFin i i = true := by
  dsimp [beqFin]; exact Nat.beq_refl i.1

theorem beqFin_comm {n : Nat} (i j : Fin n) : beqFin i j = beqFin j i := by
  dsimp [beqFin]
  by_cases h : i.1 = j.1
  · rw [h]
  · have h1 : (i.1 == j.1) = false := beq_eq_false_iff_ne.mpr h
    have h2 : (j.1 == i.1) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
    rw [h1, h2]

theorem beqFin_true_iff {n : Nat} (i j : Fin n) : beqFin i j = true ↔ i = j := by
  constructor
  · intro h; exact Fin.ext (Nat.eq_of_beq_eq_true h)
  · intro h; subst h; exact beqFin_self i

theorem beqFin_false_iff {n : Nat} (i j : Fin n) : beqFin i j = false ↔ i ≠ j := by
  constructor
  · intro h heq; subst heq; rw [beqFin_self] at h; cases h
  · intro h
    cases hb : beqFin i j
    · rfl
    · exact False.elim (h ((beqFin_true_iff i j).mp hb))

def findFin : (n : Nat) → (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, f =>
      match findFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) with
      | some i => some ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      | none => if f ⟨n, Nat.lt_succ_self n⟩ then some ⟨n, Nat.lt_succ_self n⟩ else none

theorem findFin_some : (n : Nat) → (f : Fin n → Bool) → (i : Fin n) →
    findFin n f = some i → f i = true
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, f, i, h => by
      dsimp [findFin] at h
      cases hprev : findFin n (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) with
      | some j =>
          rw [hprev] at h
          cases h
          exact findFin_some n (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) j hprev
      | none =>
          rw [hprev] at h
          cases hlast : f ⟨n, Nat.lt_succ_self n⟩
          · rw [hlast] at h; cases h
          · rw [hlast] at h; cases h; exact hlast

theorem findFin_none : (n : Nat) → (f : Fin n → Bool) →
    findFin n f = none → ∀ i : Fin n, f i = false
  | 0, _, _, i => Fin.elim0 i
  | n + 1, f, h, i => by
      dsimp [findFin] at h
      cases hprev : findFin n (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) with
      | some j => rw [hprev] at h; cases h
      | none =>
          rw [hprev] at h
          cases hlast : f ⟨n, Nat.lt_succ_self n⟩
          · by_cases hilt : i.1 < n
            · exact findFin_none n (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) hprev ⟨i.1, hilt⟩
            · have hin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := i.2; dsimp only; omega)
              rw [hin]; exact hlast
          · rw [hlast] at h; cases h

def countFin : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f =>
      countFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
      cond (f ⟨n, Nat.lt_succ_self n⟩) 1 0

theorem countFin_congr : (n : Nat) → {f g : Fin n → Bool} →
    (∀ i, f i = g i) → countFin n f = countFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      dsimp [countFin]
      rw [countFin_congr n (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem countFin_false : (n : Nat) → countFin n (fun _ => false) = 0
  | 0 => rfl
  | n + 1 => by dsimp [countFin, cond]; rw [countFin_false n]

theorem countFin_true : (n : Nat) → countFin n (fun _ => true) = n
  | 0 => rfl
  | n + 1 => by dsimp [countFin, cond]; rw [countFin_true n]

theorem countFin_le_n : (n : Nat) → (f : Fin n → Bool) → countFin n f ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, f => by
      dsimp [countFin]
      have ih := countFin_le_n n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      cases f ⟨n, Nat.lt_succ_self n⟩ <;> dsimp [cond] <;> omega

theorem countFin_clear_true : (n : Nat) → (a : Fin n) → (v : Fin n → Bool) → v a = true →
    countFin n v = countFin n (fun i => cond (beqFin i a) false (v i)) + 1
  | 0, a, _, _ => Fin.elim0 a
  | n + 1, a, v, hva => by
      dsimp [countFin]
      by_cases halast : a.1 = n
      · have ha : a = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext halast
        subst ha
        have hinit : ∀ i : Fin n,
            cond (beqFin (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ⟨n, Nat.lt_succ_self n⟩)
                 false (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = v ⟨i.1, Nat.lt_succ_of_lt i.2⟩ := by
          intro i
          have hne : (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
            intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
          rw [(beqFin_false_iff _ _).mpr hne]; rfl
        rw [countFin_congr n hinit, hva, beqFin_self]; rfl
      · have halt : a.1 < n := by omega
        have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ a := by
          intro heq; exact halast (congrArg Fin.val heq).symm
        rw [(beqFin_false_iff _ _).mpr hne]
        have ih := countFin_clear_true n ⟨a.1, halt⟩
          (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) hva
        have hsub : countFin n (fun i : Fin n =>
            cond (beqFin (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) a) false
                 (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) =
            countFin n (fun i : Fin n =>
              cond (beqFin i ⟨a.1, halt⟩) false (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) := rfl
        change countFin n (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + cond (v ⟨n, Nat.lt_succ_self n⟩) 1 0 =
               (countFin n (fun i => cond (beqFin (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) a) false
                 (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) + cond (v ⟨n, Nat.lt_succ_self n⟩) 1 0) + 1
        rw [hsub, ih]; omega

theorem countFin_set_true : (n : Nat) → (a : Fin n) → (v : Fin n → Bool) → v a = false →
    countFin n (fun i => cond (beqFin i a) true (v i)) = countFin n v + 1 := by
  intro n a v hfa
  let w : Fin n → Bool := fun i => cond (beqFin i a) true (v i)
  have hwa : w a = true := by dsimp [w]; rw [beqFin_self]; rfl
  have hclear := countFin_clear_true n a w hwa
  have heq : (fun i => cond (beqFin i a) false (w i)) = v := by
    funext i; dsimp [w]
    cases hb : beqFin i a
    · rfl
    · have hia := (beqFin_true_iff i a).mp hb; subst hia; exact hfa.symm
  rw [heq] at hclear
  exact hclear

theorem countFin_ge_of_inj : (k n : Nat) → (g : Fin k → Fin n) →
    (∀ j1 j2, g j1 = g j2 → j1 = j2) →
    (v : Fin n → Bool) → (∀ j, v (g j) = true) → k ≤ countFin n v
  | 0, _, _, _, _, _ => Nat.zero_le _
  | k + 1, n, g, hinj, v, hv => by
      let a := g ⟨k, Nat.lt_succ_self k⟩
      let v' : Fin n → Bool := fun i => cond (beqFin i a) false (v i)
      have hclear := countFin_clear_true n a v (hv ⟨k, Nat.lt_succ_self k⟩)
      have hv' : ∀ j : Fin k, v' (g ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = true := by
        intro j; dsimp [v']
        have hne : g ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ≠ a := by
          intro heq
          have hj := hinj ⟨j.1, Nat.lt_succ_of_lt j.2⟩ ⟨k, Nat.lt_succ_self k⟩ heq
          have hval := congrArg Fin.val hj; dsimp only at hval; omega
        rw [(beqFin_false_iff _ _).mpr hne]
        exact hv ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      have hinj' : ∀ j1 j2 : Fin k,
          g ⟨j1.1, Nat.lt_succ_of_lt j1.2⟩ = g ⟨j2.1, Nat.lt_succ_of_lt j2.2⟩ → j1 = j2 := by
        intro j1 j2 heq
        have h := hinj ⟨j1.1, Nat.lt_succ_of_lt j1.2⟩ ⟨j2.1, Nat.lt_succ_of_lt j2.2⟩ heq
        exact Fin.ext (by have hv := congrArg Fin.val h; exact hv)
      have ih := countFin_ge_of_inj k n (fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩) hinj' v' hv'
      dsimp only [v'] at ih
      rw [hclear]; omega

theorem countFin_disjoint_add : (n : Nat) → (f g : Fin n → Bool) →
    (∀ i, f i = true → g i = false) →
    countFin n (fun i => f i || g i) = countFin n f + countFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, hdisj => by
      dsimp [countFin]
      have ih := countFin_disjoint_add n
        (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i hi => hdisj ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hi)
      rw [ih]
      cases hf : f ⟨n, Nat.lt_succ_self n⟩
      · cases hg : g ⟨n, Nat.lt_succ_self n⟩ <;> simp [cond] <;> omega
      · have hg := hdisj ⟨n, Nat.lt_succ_self n⟩ hf
        rw [hg]; simp [cond]; omega

def skipFin {k : Nat} (j0 : Fin (k + 1)) (j : Fin k) : Fin (k + 1) :=
  if j.1 < j0.1 then ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  else ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩

theorem skipFin_ne {k : Nat} (j0 : Fin (k + 1)) (j : Fin k) : skipFin j0 j ≠ j0 := by
  dsimp [skipFin]
  by_cases h : j.1 < j0.1
  · simp only [h, ite_true]; intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega
  · simp only [h, ite_false]; intro heq; have hv := congrArg Fin.val heq; dsimp only at hv; omega

theorem skipFin_inj {k : Nat} (j0 : Fin (k + 1)) {j1 j2 : Fin k}
    (h : skipFin j0 j1 = skipFin j0 j2) : j1 = j2 := by
  dsimp [skipFin] at h
  by_cases h1 : j1.1 < j0.1 <;> by_cases h2 : j2.1 < j0.1
  · simp only [h1, h2, ite_true] at h; have hv := congrArg Fin.val h; exact Fin.ext hv
  · simp only [h1, h2, ite_true, ite_false] at h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  · simp only [h1, h2, ite_true, ite_false] at h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  · simp only [h1, h2, ite_false] at h; have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)

/-! ### 2. Pure-Nat Finite Sums, Products, and Constructive Swap AM-GM -/

def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n, Nat.lt_succ_self n⟩

def prodFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) * f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_congr : (n : Nat) → {f g : Fin n → Nat} →
    (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      dsimp [sumFin]
      rw [sumFin_congr n (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumFin_const : (n c : Nat) → sumFin n (fun _ => c) = n * c
  | 0, _ => by simp [sumFin]
  | n + 1, c => by
      dsimp [sumFin]; rw [sumFin_const n c, Nat.succ_mul]

theorem sumFin_add : (n : Nat) → (f g : Fin n → Nat) →
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      dsimp [sumFin]
      rw [sumFin_add n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                       (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
      omega

theorem sumFin_mul_left : (n c : Nat) → (f : Fin n → Nat) →
    sumFin n (fun i => c * f i) = c * sumFin n f
  | 0, _, _ => by simp [sumFin]
  | n + 1, c, f => by
      dsimp [sumFin]
      rw [sumFin_mul_left n c (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), Nat.mul_add]

theorem sumFin_le : (n : Nat) → {f g : Fin n → Nat} →
    (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, _, _, h =>
      Nat.add_le_add (sumFin_le n (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem prodFin_congr : (n : Nat) → {f g : Fin n → Nat} →
    (∀ i, f i = g i) → prodFin n f = prodFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      dsimp [prodFin]
      rw [prodFin_congr n (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem prodFin_mul_left : (n c : Nat) → (f : Fin n → Nat) →
    prodFin n (fun i => c * f i) = c ^ n * prodFin n f
  | 0, _, _ => by simp [prodFin]
  | n + 1, c, f => by
      dsimp [prodFin]
      rw [prodFin_mul_left n c (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), Nat.pow_succ]
      rw [Nat.mul_assoc, Nat.mul_left_comm (prodFin n _) c, ← Nat.mul_assoc]

theorem prodFin_pow_base : (n q : Nat) → (f : Fin n → Nat) →
    prodFin n (fun i => q ^ f i) = q ^ sumFin n f
  | 0, _, _ => by simp [prodFin, sumFin]
  | n + 1, q, f => by
      dsimp [prodFin, sumFin]
      rw [prodFin_pow_base n q (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), ← Nat.pow_add]

theorem prodFin_le : (n : Nat) → {f g : Fin n → Nat} →
    (∀ i, f i ≤ g i) → prodFin n f ≤ prodFin n g
  | 0, _, _, _ => Nat.le_refl 1
  | n + 1, _, _, h =>
      Nat.mul_le_mul (prodFin_le n (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (h ⟨n, Nat.lt_succ_self n⟩)

/-! #### Constructive pure-Nat AM-GM (weak and strict) via mean-pushing swaps -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

def countNe (S : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x = S then 0 else 1) + countNe S xs

theorem listSum_append (xs ys : List Nat) : listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem listProd_append (xs ys : List Nat) : listProd (xs ++ ys) = listProd xs * listProd ys := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd, ih, Nat.mul_assoc]

theorem countNe_append (S : Nat) (xs ys : List Nat) :
    countNe S (xs ++ ys) = countNe S xs + countNe S ys := by
  induction xs with
  | nil => simp [countNe]
  | cons x xs ih => simp [countNe, ih, Nat.add_assoc]

theorem listProd_eq_pow_of_countNe_zero (S : Nat) : (xs : List Nat) →
    countNe S xs = 0 → listProd xs = S ^ xs.length
  | [], _ => rfl
  | x :: xs, h => by
      dsimp [countNe] at h
      have hx : x = S := by
        by_cases hxs : x = S
        · exact hxs
        · simp [hxs] at h
      have hrest : countNe S xs = 0 := by simp [hx] at h; exact h
      dsimp [listProd, List.length]
      rw [hx, listProd_eq_pow_of_countNe_zero S xs hrest, Nat.pow_succ, Nat.mul_comm]

theorem listSum_eq_mul_of_all_le (S : Nat) : (xs : List Nat) →
    (∀ x ∈ xs, x ≤ S) → listSum xs ≤ xs.length * S
  | [], _ => by simp [listSum]
  | x :: xs, h => by
      dsimp [listSum, List.length]
      have hx : x ≤ S := h x (List.Mem.head _)
      have hrest := listSum_eq_mul_of_all_le S xs (fun y hy => h y (List.Mem.tail _ hy))
      rw [Nat.succ_mul]; omega

theorem listSum_lt_mul_of_all_le_exists_lt (S : Nat) : (xs : List Nat) →
    (∀ x ∈ xs, x ≤ S) → (∃ x ∈ xs, x < S) → listSum xs < xs.length * S
  | [], _, ⟨_, h, _⟩ => nomatch h
  | x :: xs, hle, ⟨y, hy, hylt⟩ => by
      dsimp [listSum, List.length]
      rw [Nat.succ_mul]
      cases hy with
      | head =>
          have hrest := listSum_eq_mul_of_all_le S xs (fun z hz => hle z (List.Mem.tail _ hz))
          omega
      | tail _ hmem =>
          have hx : x ≤ S := hle x (List.Mem.head _)
          have hrest := listSum_lt_mul_of_all_le_exists_lt S xs
            (fun z hz => hle z (List.Mem.tail _ hz)) ⟨y, hmem, hylt⟩
          omega

theorem listSum_ge_mul_of_all_ge (S : Nat) : (xs : List Nat) →
    (∀ x ∈ xs, S ≤ x) → xs.length * S ≤ listSum xs
  | [], _ => by simp [listSum]
  | x :: xs, h => by
      dsimp [listSum, List.length]
      have hx : S ≤ x := h x (List.Mem.head _)
      have hrest := listSum_ge_mul_of_all_ge S xs (fun y hy => h y (List.Mem.tail _ hy))
      rw [Nat.succ_mul]; omega

theorem listSum_gt_mul_of_all_ge_exists_gt (S : Nat) : (xs : List Nat) →
    (∀ x ∈ xs, S ≤ x) → (∃ x ∈ xs, S < x) → xs.length * S < listSum xs
  | [], _, ⟨_, h, _⟩ => nomatch h
  | x :: xs, hge, ⟨y, hy, hygt⟩ => by
      dsimp [listSum, List.length]
      rw [Nat.succ_mul]
      cases hy with
      | head =>
          have hrest := listSum_ge_mul_of_all_ge S xs (fun z hz => hge z (List.Mem.tail _ hz))
          omega
      | tail _ hmem =>
          have hx : S ≤ x := hge x (List.Mem.head _)
          have hrest := listSum_gt_mul_of_all_ge_exists_gt S xs
            (fun z hz => hge z (List.Mem.tail _ hz)) ⟨y, hmem, hygt⟩
          omega

private theorem split_mem {α : Type} {x : α} : (xs : List α) → x ∈ xs →
    ∃ l r : List α, xs = l ++ x :: r
  | [], h => nomatch h
  | y :: ys, h => by
      cases h with
      | head => exact ⟨[], ys, rfl⟩
      | tail _ hm =>
          rcases split_mem ys hm with ⟨l, r, rfl⟩
          exact ⟨y :: l, r, rfl⟩

private theorem find_lt_of_not_all_ge (S : Nat) : (xs : List Nat) →
    (¬ ∀ x ∈ xs, S ≤ x) → ∃ x ∈ xs, x < S
  | [], h => False.elim (h (fun _ hm => nomatch hm))
  | x :: xs, h => by
      by_cases hx : x < S
      · exact ⟨x, List.Mem.head _, hx⟩
      · have hrest : ¬ ∀ y ∈ xs, S ≤ y := by
          intro hall
          apply h
          intro z hz
          cases hz with
          | head => omega
          | tail _ hm => exact hall z hm
        rcases find_lt_of_not_all_ge S xs hrest with ⟨y, hy, hylt⟩
        exact ⟨y, List.Mem.tail _ hy, hylt⟩

private theorem find_gt_of_not_all_le (S : Nat) : (xs : List Nat) →
    (¬ ∀ x ∈ xs, x ≤ S) → ∃ x ∈ xs, S < x
  | [], h => False.elim (h (fun _ hm => nomatch hm))
  | x :: xs, h => by
      by_cases hx : S < x
      · exact ⟨x, List.Mem.head _, hx⟩
      · have hrest : ¬ ∀ y ∈ xs, y ≤ S := by
          intro hall
          apply h
          intro z hz
          cases hz with
          | head => omega
          | tail _ hm => exact hall z hm
        rcases find_gt_of_not_all_le S xs hrest with ⟨y, hy, hygt⟩
        exact ⟨y, List.Mem.tail _ hy, hygt⟩

private theorem find_ne_of_countNe_pos (S : Nat) : (xs : List Nat) →
    0 < countNe S xs → ∃ x ∈ xs, x ≠ S
  | [], h => by dsimp [countNe] at h; omega
  | x :: xs, h => by
      by_cases hx : x = S
      · dsimp [countNe] at h; simp [hx] at h
        rcases find_ne_of_countNe_pos S xs h with ⟨y, hy, hne⟩
        exact ⟨y, List.Mem.tail _ hy, hne⟩
      · exact ⟨x, List.Mem.head _, hx⟩

private theorem swap_amgm_step (S a b : Nat) (ha : a < S) (hb : S < b) :
    a * b < S * (a + b - S) := by
  have h1 : 1 ≤ S - a := by omega
  have h2 : 1 ≤ b - S := by omega
  have hpos : 0 < (S - a) * (b - S) := Nat.mul_pos h1 h2
  -- Write b = S + d (d = b - S) and S = a + c (c = S - a):
  -- S * (a + b - S) = (a + c) * (a + d) = a * (a + c + d) + c * d = a * b + c * d!
  let c := S - a
  let d := b - S
  have hS : S = a + c := by omega
  have hb_eq : b = a + c + d := by omega
  have hab : a + b - S = a + d := by omega
  rw [hab, hS, hb_eq]
  have hid : (a + c) * (a + d) = a * (a + c + d) + c * d := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm c a]
    omega
  have hcd : 0 < c * d := hpos
  rw [hid]
  omega

/-- Constructive pure-Nat swap AM-GM on lists:
    if listSum xs = xs.length * S, then listProd xs ≤ S ^ xs.length;
    and if moreover 0 < countNe S xs and all elements are > 0, then listProd xs < S ^ xs.length! -/
theorem list_amgm_aux (S : Nat) : (k : Nat) → (xs : List Nat) →
    countNe S xs ≤ k → listSum xs = xs.length * S →
    listProd xs ≤ S ^ xs.length ∧
    (0 < countNe S xs → (∀ x ∈ xs, 0 < x) → listProd xs < S ^ xs.length)
  | 0, xs, hle, _ => by
      have hz : countNe S xs = 0 := by omega
      have heq := listProd_eq_pow_of_countNe_zero S xs hz
      exact ⟨Nat.le_of_eq heq, fun hpos _ => by omega⟩
  | k + 1, xs, hle, hsum => by
      by_cases h0 : countNe S xs = 0
      · have heq := listProd_eq_pow_of_countNe_zero S xs h0
        exact ⟨Nat.le_of_eq heq, fun hpos _ => by omega⟩
      · have hpos_ne : 0 < countNe S xs := by omega
        rcases find_ne_of_countNe_pos S xs hpos_ne with ⟨z, hz_mem, hz_ne⟩
        -- Both an element < S and an element > S exist!
        have hex_lt : ∃ a ∈ xs, a < S := by
          by_cases hlt : z < S
          · exact ⟨z, hz_mem, hlt⟩
          · have hgt : S < z := by omega
            apply find_lt_of_not_all_ge S xs
            intro hall
            have hbig := listSum_gt_mul_of_all_ge_exists_gt S xs hall ⟨z, hz_mem, hgt⟩
            omega
        have hex_gt : ∃ b ∈ xs, S < b := by
          rcases hex_lt with ⟨a, ha_mem, ha_lt⟩
          apply find_gt_of_not_all_le S xs
          intro hall
          have hsmall := listSum_lt_mul_of_all_le_exists_lt S xs hall ⟨a, ha_mem, ha_lt⟩
          omega
        rcases hex_lt with ⟨a, ha_mem, ha_lt⟩
        rcases split_mem xs ha_mem with ⟨l1, r1, rfl⟩
        -- Locate b > S in l1 ++ r1
        rcases hex_gt with ⟨b, hb_mem, hb_gt⟩
        have hb_other : b ∈ l1 ++ r1 := by
          rcases List.mem_append.mp hb_mem with hl | hr
          · exact List.mem_append.mpr (Or.inl hl)
          · cases hr with
            | head => omega
            | tail _ hrm => exact List.mem_append.mpr (Or.inr hrm)
        rcases split_mem (l1 ++ r1) hb_other with ⟨l2, r2, hsplit⟩
        -- Build ys = S :: (a + b - S) :: (l2 ++ r2), which has same length, same sum,
        -- strictly smaller countNe, and strictly larger product (if all > 0)!
        let rest := l2 ++ r2
        let ys := S :: (a + b - S) :: rest
        have hlen_lr : (l1 ++ r1).length = rest.length + 1 := by
          rw [hsplit]; simp [rest]; omega
        have hlen_eq : ys.length = (l1 ++ a :: r1).length := by
          simp only [ys, List.length_cons, List.length_append] at *
          omega
        have hsum_lr : listSum (l1 ++ r1) = b + listSum rest := by
          rw [hsplit]; simp [listSum, listSum_append, rest]; omega
        have hsum_xs : listSum (l1 ++ a :: r1) = a + b + listSum rest := by
          have h1 : listSum (l1 ++ a :: r1) = a + listSum (l1 ++ r1) := by
            simp [listSum, listSum_append]; omega
          rw [h1, hsum_lr]; omega
        have hsum_ys : listSum ys = ys.length * S := by
          rw [hlen_eq, ← hsum, hsum_xs]
          dsimp [ys, listSum]; omega
        have hprod_lr : listProd (l1 ++ r1) = b * listProd rest := by
          rw [hsplit]; simp [listProd, listProd_append, rest]
          rw [Nat.mul_left_comm]
        have hprod_xs : listProd (l1 ++ a :: r1) = (a * b) * listProd rest := by
          have h1 : listProd (l1 ++ a :: r1) = a * listProd (l1 ++ r1) := by
            simp [listProd, listProd_append]; rw [Nat.mul_left_comm]
          rw [h1, hprod_lr, Nat.mul_assoc]
        have hprod_ys : listProd ys = (S * (a + b - S)) * listProd rest := by
          dsimp [ys, listProd]; rw [Nat.mul_assoc]
        have hcne_lr : countNe S (l1 ++ r1) = (if b = S then 0 else 1) + countNe S rest := by
          rw [hsplit]; simp [countNe, countNe_append, rest]; omega
        have hcne_xs : countNe S (l1 ++ a :: r1) = 2 + countNe S rest := by
          have ha_ne : a ≠ S := by omega
          have hb_ne : b ≠ S := by omega
          have h1 : countNe S (l1 ++ a :: r1) = 1 + countNe S (l1 ++ r1) := by
            simp [countNe, countNe_append, ha_ne]; omega
          rw [h1, hcne_lr]; simp [hb_ne]; omega
        have hcne_ys : countNe S ys ≤ k := by
          have h1 : countNe S ys ≤ 1 + countNe S rest := by
            dsimp [ys, countNe]; simp
            by_cases h2 : a + b - S = S <;> simp [h2]
          omega
        have hih := list_amgm_aux S k ys hcne_ys hsum_ys
        have hswap := swap_amgm_step S a b ha_lt hb_gt
        have hprod_le : listProd (l1 ++ a :: r1) ≤ listProd ys := by
          rw [hprod_xs, hprod_ys]
          exact Nat.mul_le_mul_right _ (Nat.le_of_lt hswap)
        constructor
        · rw [← hlen_eq]; exact Nat.le_trans hprod_le hih.1
        · intro _ hall_pos
          have hrest_pos : 0 < listProd rest := by
            have hmem_rest : ∀ x ∈ rest, 0 < x := by
              intro x hx
              have hx_lr : x ∈ l1 ++ r1 := by
                rw [hsplit]
                rcases List.mem_append.mp hx with h1 | h2
                · exact List.mem_append.mpr (Or.inl h1)
                · exact List.mem_append.mpr (Or.inr (List.Mem.tail _ h2))
              rcases List.mem_append.mp hx_lr with h1 | h2
              · exact hall_pos x (List.mem_append.mpr (Or.inl h1))
              · exact hall_pos x (List.mem_append.mpr (Or.inr (List.Mem.tail _ h2)))
            have hgo : ∀ (zs : List Nat), (∀ x ∈ zs, 0 < x) → 0 < listProd zs := by
              intro zs
              induction zs with
              | nil => intro _; exact Nat.zero_lt_one
              | cons w ws ihw =>
                  intro hp
                  exact Nat.mul_pos (hp w (List.Mem.head _)) (ihw (fun y hy => hp y (List.Mem.tail _ hy)))
            exact hgo rest hmem_rest
          have hprod_lt : listProd (l1 ++ a :: r1) < listProd ys := by
            rw [hprod_xs, hprod_ys]
            exact Nat.mul_lt_mul_of_pos_right hswap hrest_pos
          rw [← hlen_eq]; exact Nat.lt_of_lt_of_le hprod_lt hih.1

theorem list_amgm (S : Nat) (xs : List Nat) (hsum : listSum xs = xs.length * S) :
    listProd xs ≤ S ^ xs.length :=
  (list_amgm_aux S (countNe S xs) xs (Nat.le_refl _) hsum).1

theorem list_amgm_strict (S : Nat) (xs : List Nat) (hsum : listSum xs = xs.length * S)
    (hpos : ∀ x ∈ xs, 0 < x) (hne : ∃ x ∈ xs, x ≠ S) :
    listProd xs < S ^ xs.length := by
  have hcpos : 0 < countNe S xs := by
    rcases hne with ⟨x, hmem, hxne⟩
    rcases split_mem xs hmem with ⟨l, r, rfl⟩
    rw [countNe_append]; dsimp [countNe]; simp [hxne]; omega
  exact (list_amgm_aux S (countNe S xs) xs (Nat.le_refl _) hsum).2 hcpos hpos

def finToList : (n : Nat) → (Fin n → Nat) → List Nat
  | 0, _ => []
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ :: finToList n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

theorem finToList_length : (n : Nat) → (f : Fin n → Nat) → (finToList n f).length = n
  | 0, _ => rfl
  | n + 1, f => by dsimp [finToList]; rw [finToList_length n]

theorem finToList_sum : (n : Nat) → (f : Fin n → Nat) → listSum (finToList n f) = sumFin n f
  | 0, _ => rfl
  | n + 1, f => by
      dsimp [finToList, listSum, sumFin]
      rw [finToList_sum n, Nat.add_comm]

theorem finToList_prod : (n : Nat) → (f : Fin n → Nat) → listProd (finToList n f) = prodFin n f
  | 0, _ => rfl
  | n + 1, f => by
      dsimp [finToList, listProd, prodFin]
      rw [finToList_prod n, Nat.mul_comm]

theorem mem_finToList_iff : (n : Nat) → (f : Fin n → Nat) → (x : Nat) →
    x ∈ finToList n f ↔ ∃ i : Fin n, f i = x
  | 0, _, _ => Iff.intro (fun h => nomatch h) (fun ⟨i, _⟩ => Fin.elim0 i)
  | n + 1, f, x => by
      dsimp [finToList]
      constructor
      · intro h
        cases h with
        | head => exact ⟨⟨n, Nat.lt_succ_self n⟩, rfl⟩
        | tail _ hm =>
            rcases (mem_finToList_iff n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) x).mp hm with ⟨i, hi⟩
            exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hi⟩
      · rintro ⟨i, rfl⟩
        by_cases hlast : i.1 = n
        · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
          rw [hi]; exact List.Mem.head _
        · have hilt : i.1 < n := by omega
          apply List.Mem.tail
          exact (mem_finToList_iff n (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) _).mpr ⟨⟨i.1, hilt⟩, rfl⟩

/-- Universal Pure-Nat AM-GM: m^m * prod_{i < m} u(i) ≤ (sum_{i < m} u(i))^m. -/
theorem amgm_nat (m : Nat) (u : Fin m → Nat) :
    m ^ m * prodFin m u ≤ (sumFin m u) ^ m := by
  let S := sumFin m u
  let v : Fin m → Nat := fun i => m * u i
  let xs := finToList m v
  have hlen : xs.length = m := finToList_length m v
  have hsum : listSum xs = xs.length * S := by
    rw [finToList_sum, hlen]
    exact sumFin_mul_left m m u
  have hprod : listProd xs = m ^ m * prodFin m u := by
    rw [finToList_prod]
    exact prodFin_mul_left m m u
  have h := list_amgm S xs hsum
  rw [hprod, hlen] at h
  exact h

/-- Strict Pure-Nat AM-GM: if all u(i) > 0 and u(i0) ≠ u(i1), then
    m^m * prod_{i < m} u(i) < (sum_{i < m} u(i))^m. -/
theorem amgm_nat_strict (m : Nat) (u : Fin m → Nat)
    (hpos : ∀ i, 0 < u i) (i0 i1 : Fin m) (hne : u i0 ≠ u i1) :
    m ^ m * prodFin m u < (sumFin m u) ^ m := by
  have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le i0.1) i0.2
  let S := sumFin m u
  let v : Fin m → Nat := fun i => m * u i
  let xs := finToList m v
  have hlen : xs.length = m := finToList_length m v
  have hsum : listSum xs = xs.length * S := by
    rw [finToList_sum, hlen]; exact sumFin_mul_left m m u
  have hprod : listProd xs = m ^ m * prodFin m u := by
    rw [finToList_prod]; exact prodFin_mul_left m m u
  have hpos_xs : ∀ x ∈ xs, 0 < x := by
    intro x hx
    rcases (mem_finToList_iff m v x).mp hx with ⟨i, rfl⟩
    exact Nat.mul_pos hm_pos (hpos i)
  have hne_xs : ∃ x ∈ xs, x ≠ S := by
    by_cases h0 : v i0 = S
    · refine ⟨v i1, (mem_finToList_iff m v _).mpr ⟨i1, rfl⟩, ?_⟩
      intro h1
      have heq : m * u i0 = m * u i1 := h0.trans h1.symm
      exact hne (Nat.eq_of_mul_eq_mul_left hm_pos heq)
    · exact ⟨v i0, (mem_finToList_iff m v _).mpr ⟨i0, rfl⟩, h0⟩
  have h := list_amgm_strict S xs hsum hpos_xs hne_xs
  rw [hprod, hlen] at h
  exact h

/-- Weighted Pure-Nat AM-GM (repetitions w(i) summing to M):
    M^M * prod_i u(i)^{w(i)} ≤ (sum_i w(i) * u(i))^M, with strictness if all u(i) > 0
    and two indices with positive weight have distinct u values. -/
def repList : (k : Nat) → (Fin k → Nat) → (Fin k → Nat) → List Nat
  | 0, _, _ => []
  | k + 1, w, u =>
      List.replicate (w ⟨k, Nat.lt_succ_self k⟩) (u ⟨k, Nat.lt_succ_self k⟩) ++
      repList k (fun i => w ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

theorem listSum_replicate (m a : Nat) : listSum (List.replicate m a) = m * a := by
  induction m with
  | zero => simp [listSum]
  | succ m ih => simp [List.replicate_succ, listSum, ih, Nat.succ_mul]; omega

theorem listProd_replicate (m a : Nat) : listProd (List.replicate m a) = a ^ m := by
  induction m with
  | zero => simp [listProd]
  | succ m ih => simp [List.replicate_succ, listProd, ih, Nat.pow_succ, Nat.mul_comm]

theorem repList_length : (k : Nat) → (w u : Fin k → Nat) →
    (repList k w u).length = sumFin k w
  | 0, _, _ => rfl
  | k + 1, w, u => by
      dsimp [repList, sumFin]
      rw [List.length_append, List.length_replicate, repList_length k, Nat.add_comm]

theorem repList_sum : (k : Nat) → (w u : Fin k → Nat) →
    listSum (repList k w u) = sumFin k (fun i => w i * u i)
  | 0, _, _ => rfl
  | k + 1, w, u => by
      dsimp [repList, sumFin]
      rw [listSum_append, listSum_replicate, repList_sum k, Nat.add_comm]

theorem repList_prod : (k : Nat) → (w u : Fin k → Nat) →
    listProd (repList k w u) = prodFin k (fun i => u i ^ w i)
  | 0, _, _ => rfl
  | k + 1, w, u => by
      dsimp [repList, prodFin]
      rw [listProd_append, listProd_replicate, repList_prod k, Nat.mul_comm]

theorem mem_repList_iff : (k : Nat) → (w u : Fin k → Nat) → (x : Nat) →
    x ∈ repList k w u ↔ ∃ i : Fin k, 0 < w i ∧ u i = x
  | 0, _, _, _ => Iff.intro (fun h => nomatch h) (fun ⟨i, _⟩ => Fin.elim0 i)
  | k + 1, w, u, x => by
      dsimp [repList]
      rw [List.mem_append, List.mem_replicate]
      constructor
      · rintro (⟨hwne, rfl⟩ | hrest)
        · exact ⟨⟨k, Nat.lt_succ_self k⟩, Nat.pos_of_ne_zero hwne, rfl⟩
        · rcases (mem_repList_iff k _ _ x).mp hrest with ⟨i, hwi, hui⟩
          exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hwi, hui⟩
      · rintro ⟨i, hwi, rfl⟩
        by_cases hlast : i.1 = k
        · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast
          subst hi; exact Or.inl ⟨Nat.ne_of_gt hwi, rfl⟩
        · have hilt : i.1 < k := by omega
          exact Or.inr ((mem_repList_iff k _ _ _).mpr ⟨⟨i.1, hilt⟩, hwi, rfl⟩)

theorem weighted_amgm_nat (k : Nat) (w u : Fin k → Nat) :
    let M := sumFin k w
    M ^ M * prodFin k (fun i => u i ^ w i) ≤ (sumFin k (fun i => w i * u i)) ^ M := by
  intro M
  let S := sumFin k (fun i => w i * u i)
  let xs := repList k w (fun i => M * u i)
  have hlen : xs.length = M := repList_length k w _
  have hsum : listSum xs = xs.length * S := by
    rw [repList_sum, hlen]
    have hcongr : sumFin k (fun i => w i * (M * u i)) = sumFin k (fun i => M * (w i * u i)) :=
      sumFin_congr k (fun i => by rw [Nat.mul_left_comm])
    rw [hcongr, sumFin_mul_left]
  have hprod : listProd xs = M ^ M * prodFin k (fun i => u i ^ w i) := by
    rw [repList_prod]
    have hsplit : ∀ (m : Nat) (ww uu : Fin m → Nat),
        prodFin m (fun i => (M * uu i) ^ ww i) = M ^ sumFin m ww * prodFin m (fun i => uu i ^ ww i) := by
      intro m
      induction m with
      | zero => intro _ _; simp [prodFin, sumFin]
      | succ m ih =>
          intro ww uu
          dsimp [prodFin, sumFin]
          rw [ih, Nat.mul_pow, Nat.pow_add]
          rw [Nat.mul_assoc, Nat.mul_left_comm (prodFin m _) (M ^ _), ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact hsplit k w u
  have h := list_amgm S xs hsum
  rw [hprod, hlen] at h
  exact h

theorem weighted_amgm_nat_strict (k : Nat) (w u : Fin k → Nat)
    (hpos : ∀ i, 0 < w i → 0 < u i)
    (i0 i1 : Fin k) (hw0 : 0 < w i0) (hw1 : 0 < w i1) (hne : u i0 ≠ u i1) :
    let M := sumFin k w
    M ^ M * prodFin k (fun i => u i ^ w i) < (sumFin k (fun i => w i * u i)) ^ M := by
  intro M
  have hM_pos : 0 < M := by
    have hge : w i0 ≤ sumFin k w := by
      have hgo : ∀ (m : Nat) (f : Fin m → Nat) (j : Fin m), f j ≤ sumFin m f := by
        intro m
        induction m with
        | zero => intro _ j; exact Fin.elim0 j
        | succ m ih =>
            intro f j; dsimp [sumFin]
            by_cases hlast : j.1 = m
            · have hj : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast; rw [hj]; omega
            · have hjlt : j.1 < m := by omega
              have hle := ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ⟨j.1, hjlt⟩
              have heq : f ⟨j.1, Nat.lt_succ_of_lt hjlt⟩ = f j := congrArg f (Fin.ext rfl)
              rw [heq] at hle; omega
      exact hgo k w i0
    omega
  let S := sumFin k (fun i => w i * u i)
  let xs := repList k w (fun i => M * u i)
  have hlen : xs.length = M := repList_length k w _
  have hsum : listSum xs = xs.length * S := by
    rw [repList_sum, hlen]
    have hcongr : sumFin k (fun i => w i * (M * u i)) = sumFin k (fun i => M * (w i * u i)) :=
      sumFin_congr k (fun i => by rw [Nat.mul_left_comm])
    rw [hcongr, sumFin_mul_left]
  have hprod : listProd xs = M ^ M * prodFin k (fun i => u i ^ w i) := by
    rw [repList_prod]
    have hsplit : ∀ (m : Nat) (ww uu : Fin m → Nat),
        prodFin m (fun i => (M * uu i) ^ ww i) = M ^ sumFin m ww * prodFin m (fun i => uu i ^ ww i) := by
      intro m
      induction m with
      | zero => intro _ _; simp [prodFin, sumFin]
      | succ m ih =>
          intro ww uu; dsimp [prodFin, sumFin]
          rw [ih, Nat.mul_pow, Nat.pow_add]
          rw [Nat.mul_assoc, Nat.mul_left_comm (prodFin m _) (M ^ _), ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact hsplit k w u
  have hpos_xs : ∀ x ∈ xs, 0 < x := by
    intro x hx
    rcases (mem_repList_iff k w (fun i => M * u i) x).mp hx with ⟨i, hwi, rfl⟩
    exact Nat.mul_pos hM_pos (hpos i hwi)
  have hne_xs : ∃ x ∈ xs, x ≠ S := by
    by_cases h0 : M * u i0 = S
    · refine ⟨M * u i1, (mem_repList_iff k w (fun i => M * u i) _).mpr ⟨i1, hw1, rfl⟩, ?_⟩
      intro h1
      exact hne (Nat.eq_of_mul_eq_mul_left hM_pos (h0.trans h1.symm))
    · exact ⟨M * u i0, (mem_repList_iff k w (fun i => M * u i) _).mpr ⟨i0, hw0, rfl⟩, h0⟩
  have h := list_amgm_strict S xs hsum hpos_xs hne_xs
  rw [hprod, hlen] at h
  exact h

/-- Cancel a positive power in Nat: a^M ≤ b^M (with M > 0) implies a ≤ b; strict version too. -/
theorem nat_le_of_pow_le {a b M : Nat} (hM : 0 < M) (h : a ^ M ≤ b ^ M) : a ≤ b := by
  by_cases hgt : b < a
  · have hlt : b ^ M < a ^ M := by
      cases M with
      | zero => omega
      | succ m =>
          clear hM h
          induction m with
          | zero => simp; exact hgt
          | succ m ih =>
              rw [Nat.pow_succ, Nat.pow_succ]
              have hle : b ^ (m + 1) ≤ a ^ (m + 1) := Nat.le_of_lt ih
              have hpos : 0 < a ^ (m + 1) := Nat.pow_pos (by omega)
              exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right b hle) (Nat.mul_lt_mul_of_pos_left hgt hpos)
    omega
  · omega

theorem nat_lt_of_pow_lt {a b M : Nat} (_hM : 0 < M) (h : a ^ M < b ^ M) : a < b := by
  by_cases hge : b ≤ a
  · have hpow : b ^ M ≤ a ^ M := Nat.pow_le_pow_left hge M
    omega
  · omega

/-! ### 3. Choice-Free Finite Field Abstraction & Concrete F_2, F_3, F_4, F_16 -/

class FinField (F : Type) where
  q : Nat
  q_ge_two : 2 ≤ q
  elems : Fin q → F
  indexOf : F → Fin q
  elems_indexOf : ∀ x : F, elems (indexOf x) = x
  indexOf_elems : ∀ i : Fin q, indexOf (elems i) = i
  decEq : DecidableEq F
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_neg_self : ∀ a : F, add a (neg a) = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  mul_add : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero

instance instDecEqOfFinField {F : Type} [FinField F] : DecidableEq F := FinField.decEq

namespace FinField

variable {F : Type} [FinField F]

def sub (a b : F) : F := add a (neg b)
def isZero (a : F) : Bool := decide (a = zero)

theorem q_pos : 0 < q F := Nat.lt_of_lt_of_le (by omega) (q_ge_two (F := F))

theorem add_zero (a : F) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add_self (a : F) : add (neg a) a = zero := by
  rw [add_comm, add_neg_self]

theorem mul_one (a : F) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem add_mul (a b c : F) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : F} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add_self, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : add b a = add c a) : b = c := by
  rw [add_comm b a, add_comm c a] at h
  exact add_left_cancel h

theorem zero_mul (a : F) : mul zero a = zero := by
  apply add_left_cancel (a := mul zero a)
  rw [← add_mul, zero_add, add_zero]

theorem mul_zero (a : F) : mul a zero = zero := by
  rw [mul_comm, zero_mul]

theorem neg_zero : neg (zero : F) = zero := by
  apply add_left_cancel (a := (zero : F))
  rw [add_neg_self, add_zero]

theorem neg_neg (a : F) : neg (neg a) = a := by
  apply add_left_cancel (a := neg a)
  rw [add_neg_self, neg_add_self]

theorem add_left_comm (a b c : F) : add a (add b c) = add b (add a c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem mul_left_comm (a b c : F) : mul a (mul b c) = mul b (mul a c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem neg_add (a b : F) : neg (add a b) = add (neg a) (neg b) := by
  apply add_left_cancel (a := add a b)
  rw [add_neg_self]
  symm
  calc add (add a b) (add (neg a) (neg b))
      = add (add a (neg a)) (add b (neg b)) := by
          rw [add_assoc, ← add_assoc b (neg a), add_comm b (neg a), add_assoc (neg a), ← add_assoc]
    _ = zero := by rw [add_neg_self, add_neg_self, zero_add]

theorem mul_neg (a b : F) : mul a (neg b) = neg (mul a b) := by
  apply add_left_cancel (a := mul a b)
  rw [← mul_add, add_neg_self, mul_zero, add_neg_self]

theorem neg_mul (a b : F) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem sub_self (a : F) : sub a a = zero := add_neg_self a

theorem sub_zero (a : F) : sub a zero = a := by
  dsimp [sub]; rw [neg_zero, add_zero]

theorem add_sub_cancel (a b : F) : add (sub a b) b = a := by
  dsimp [sub]; rw [add_assoc, neg_add_self, add_zero]

theorem sub_add_cancel (a b : F) : sub (add a b) b = a := by
  dsimp [sub]; rw [add_assoc, add_neg_self, add_zero]

theorem mul_sub (a b c : F) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  dsimp [sub]; rw [mul_add, mul_neg]

theorem sub_mul (a b c : F) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  dsimp [sub]; rw [add_mul, neg_mul]

theorem inv_mul_cancel {a : F} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm]; exact mul_inv_cancel a ha

theorem mul_eq_zero_iff {a b : F} : mul a b = zero ↔ a = zero ∨ b = zero := by
  constructor
  · intro h
    by_cases ha : a = zero
    · exact Or.inl ha
    · right
      have h1 := congrArg (mul (inv a)) h
      rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact zero_mul b
    · exact mul_zero a

theorem eq_neg_of_add_eq_zero {a b : F} (h : add a b = zero) : a = neg b := by
  apply add_right_cancel (a := b)
  rw [h, neg_add_self]

theorem sub_eq_zero_iff {a b : F} : sub a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => add x b) h
    rw [add_sub_cancel, zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self a

end FinField

/-! #### Concrete FinField Instances: F_2, F_3, F_4, F_16 -/

abbrev F2 := Bool

instance instFinFieldF2 : FinField F2 where
  q := 2
  q_ge_two := Nat.le_refl 2
  elems := fun i => i.1 == 1
  indexOf := fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
  elems_indexOf := by decide
  indexOf_elems := by decide
  decEq := inferInstance
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  inv := id
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_add := by decide
  one_ne_zero := by decide
  mul_inv_cancel := by decide
  inv_zero := rfl

abbrev F3 := Fin 3

def f3Add (a b : F3) : F3 := ⟨(a.1 + b.1) % 3, Nat.mod_lt _ (by omega)⟩
def f3Neg (a : F3) : F3 := ⟨(3 - a.1) % 3, Nat.mod_lt _ (by omega)⟩
def f3Mul (a b : F3) : F3 := ⟨(a.1 * b.1) % 3, Nat.mod_lt _ (by omega)⟩
def f3Inv (a : F3) : F3 := a

instance instFinFieldF3 : FinField F3 where
  q := 3
  q_ge_two := by omega
  elems := id
  indexOf := id
  elems_indexOf := fun _ => rfl
  indexOf_elems := fun _ => rfl
  decEq := inferInstance
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add := f3Add
  neg := f3Neg
  mul := f3Mul
  inv := f3Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_add := by decide
  one_ne_zero := by decide
  mul_inv_cancel := by decide
  inv_zero := rfl

/-- F_4 = F_2[w]/(w^2 + w + 1), encoded in Fin 4 as bit0 + 2*bit1. -/
abbrev F4 := Fin 4

def f4Add (a b : F4) : F4 := ⟨Nat.xor a.1 b.1 % 4, Nat.mod_lt _ (by omega)⟩

def f4Mul (a b : F4) : F4 :=
  let a0 := a.1 % 2
  let a1 := a.1 / 2
  let b0 := b.1 % 2
  let b1 := b.1 / 2
  -- (a0 + a1*w)(b0 + b1*w) = (a0*b0 + a1*b1) + (a0*b1 + a1*b0 + a1*b1)*w
  let c0 := (a0 * b0 + a1 * b1) % 2
  let c1 := (a0 * b1 + a1 * b0 + a1 * b1) % 2
  ⟨c0 + 2 * c1, by omega⟩

def f4Inv (a : F4) : F4 :=
  match a.1 with
  | 0 => ⟨0, by omega⟩
  | 1 => ⟨1, by omega⟩
  | 2 => ⟨3, by omega⟩
  | _ => ⟨2, by omega⟩

instance instFinFieldF4 : FinField F4 where
  q := 4
  q_ge_two := by omega
  elems := id
  indexOf := id
  elems_indexOf := fun _ => rfl
  indexOf_elems := fun _ => rfl
  decEq := inferInstance
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add := f4Add
  neg := id
  mul := f4Mul
  inv := f4Inv
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_add := by decide
  one_ne_zero := by decide
  mul_inv_cancel := by decide
  inv_zero := rfl

/-- F_16 = F_4[s]/(s^2 + s + w), encoded in Fin 16 as a + 4*b where a, b in F_4. -/
abbrev F16 := Fin 16

def f16Fst (x : F16) : F4 := ⟨x.1 % 4, Nat.mod_lt _ (by omega)⟩
def f16Snd (x : F16) : F4 := ⟨x.1 / 4, by omega⟩
def f16OfF4 (a b : F4) : F16 := ⟨a.1 + 4 * b.1, by omega⟩
def f2ToF16 (b : F2) : F16 := if b then ⟨1, by omega⟩ else ⟨0, by omega⟩

def f16Add (x y : F16) : F16 :=
  f16OfF4 (f4Add (f16Fst x) (f16Fst y)) (f4Add (f16Snd x) (f16Snd y))

def f16Mul (x y : F16) : F16 :=
  let a := f16Fst x
  let b := f16Snd x
  let c := f16Fst y
  let d := f16Snd y
  let w : F4 := ⟨2, by omega⟩
  let bd := f4Mul b d
  -- (a + b*s)(c + d*s) = (a*c + b*d*w) + (a*d + b*c + b*d)*s
  let r0 := f4Add (f4Mul a c) (f4Mul bd w)
  let r1 := f4Add (f4Add (f4Mul a d) (f4Mul b c)) bd
  f16OfF4 r0 r1

def f16Inv (x : F16) : F16 :=
  -- Norm N(a + b*s) = a^2 + a*b + b^2*w in F_4; inverse = (a + b + b*s) * N^{-1}
  let a := f16Fst x
  let b := f16Snd x
  let w : F4 := ⟨2, by omega⟩
  let nm := f4Add (f4Add (f4Mul a a) (f4Mul a b)) (f4Mul (f4Mul b b) w)
  let ni := f4Inv nm
  f16OfF4 (f4Mul (f4Add a b) ni) (f4Mul b ni)

theorem f16OfF4_fst (a b : F4) : f16Fst (f16OfF4 a b) = a := by
  apply Fin.ext; dsimp [f16Fst, f16OfF4]; omega

theorem f16OfF4_snd (a b : F4) : f16Snd (f16OfF4 a b) = b := by
  apply Fin.ext; dsimp [f16Snd, f16OfF4]; omega

theorem f16_eta (x : F16) : f16OfF4 (f16Fst x) (f16Snd x) = x := by
  apply Fin.ext; dsimp [f16OfF4, f16Fst, f16Snd]; omega

theorem f16_ext {x y : F16} (h1 : f16Fst x = f16Fst y) (h2 : f16Snd x = f16Snd y) : x = y := by
  rw [← f16_eta x, ← f16_eta y, h1, h2]

theorem f4Add_assoc : ∀ a b c : F4, f4Add (f4Add a b) c = f4Add a (f4Add b c) := by decide
theorem f4Add_comm : ∀ a b : F4, f4Add a b = f4Add b a := by decide
theorem f4Add_zero_left : ∀ a : F4, f4Add ⟨0, by omega⟩ a = a := by decide
theorem f4Add_self : ∀ a : F4, f4Add a a = ⟨0, by omega⟩ := by decide
theorem f4Mul_assoc : ∀ a b c : F4, f4Mul (f4Mul a b) c = f4Mul a (f4Mul b c) := by decide
theorem f4Mul_comm : ∀ a b : F4, f4Mul a b = f4Mul b a := by decide
theorem f4Mul_one_left : ∀ a : F4, f4Mul ⟨1, by omega⟩ a = a := by decide
theorem f4Mul_zero_left : ∀ a : F4, f4Mul ⟨0, by omega⟩ a = ⟨0, by omega⟩ := by decide
theorem f4Mul_add : ∀ a b c : F4, f4Mul a (f4Add b c) = f4Add (f4Mul a b) (f4Mul a c) := by decide
theorem f4Add_mul : ∀ a b c : F4, f4Mul (f4Add a b) c = f4Add (f4Mul a c) (f4Mul b c) := by decide

theorem f16Add_assoc (x y z : F16) : f16Add (f16Add x y) z = f16Add x (f16Add y z) := by
  apply f16_ext <;> simp only [f16Add, f16OfF4_fst, f16OfF4_snd, f4Add_assoc]

theorem f16Add_comm (x y : F16) : f16Add x y = f16Add y x := by
  apply f16_ext <;> simp only [f16Add, f16OfF4_fst, f16OfF4_snd, f4Add_comm]

theorem f16Zero_add (x : F16) : f16Add ⟨0, by omega⟩ x = x := by
  apply f16_ext <;> simp only [f16Add, f16OfF4_fst, f16OfF4_snd]
  · exact f4Add_zero_left _
  · exact f4Add_zero_left _

theorem f16Add_self (x : F16) : f16Add x x = ⟨0, by omega⟩ := by
  apply f16_ext <;> simp only [f16Add, f16OfF4_fst, f16OfF4_snd]
  · exact f4Add_self _
  · exact f4Add_self _

theorem f16Mul_comm (x y : F16) : f16Mul x y = f16Mul y x := by
  apply f16_ext <;> simp only [f16Mul, f16OfF4_fst, f16OfF4_snd]
  · rw [f4Mul_comm (f16Fst x), f4Mul_comm (f16Snd x)]
  · rw [f4Mul_comm (f16Snd x) (f16Snd y), f4Mul_comm (f16Fst x) (f16Snd y),
        f4Mul_comm (f16Snd x) (f16Fst y), f4Add_comm (f4Mul (f16Snd y) (f16Fst x))]

theorem f16One_mul (x : F16) : f16Mul ⟨1, by omega⟩ x = x := by
  apply f16_ext <;> simp only [f16Mul, f16OfF4_fst, f16OfF4_snd]
  · change f4Add (f4Mul ⟨1, by omega⟩ (f16Fst x)) (f4Mul (f4Mul ⟨0, by omega⟩ (f16Snd x)) ⟨2, by omega⟩) = f16Fst x
    rw [f4Mul_one_left, f4Mul_zero_left, f4Mul_zero_left, f4Add_comm, f4Add_zero_left]
  · change f4Add (f4Add (f4Mul ⟨1, by omega⟩ (f16Snd x)) (f4Mul ⟨0, by omega⟩ (f16Fst x))) (f4Mul ⟨0, by omega⟩ (f16Snd x)) = f16Snd x
    rw [f4Mul_one_left, f4Mul_zero_left, f4Mul_zero_left, f4Add_comm _ ⟨0, by omega⟩, f4Add_zero_left, f4Add_comm, f4Add_zero_left]

private theorem f4Add_left_comm (a b c : F4) : f4Add a (f4Add b c) = f4Add b (f4Add a c) := by
  rw [← f4Add_assoc, f4Add_comm a b, f4Add_assoc]

-- Algebraic F4 polynomial identities for F16 associativity and distributivity (instant!)
private theorem f16_mul_assoc_fst : ∀ a b c d e f : F4,
    let w : F4 := ⟨2, by omega⟩
    let p0 := f4Add (f4Mul a c) (f4Mul (f4Mul b d) w)
    let p1 := f4Add (f4Add (f4Mul a d) (f4Mul b c)) (f4Mul b d)
    let q0 := f4Add (f4Mul c e) (f4Mul (f4Mul d f) w)
    let q1 := f4Add (f4Add (f4Mul c f) (f4Mul d e)) (f4Mul d f)
    f4Add (f4Mul p0 e) (f4Mul (f4Mul p1 f) w) = f4Add (f4Mul a q0) (f4Mul (f4Mul b q1) w) := by
  intro a b c d e f
  simp only [f4Add_mul, f4Mul_add, f4Mul_assoc]
  have hwe : f4Mul ⟨2, by omega⟩ e = f4Mul e ⟨2, by omega⟩ := f4Mul_comm _ _
  rw [hwe]
  let t1 := f4Mul a (f4Mul c e)
  let t2 := f4Mul b (f4Mul d (f4Mul e ⟨2, by omega⟩))
  let t3 := f4Mul a (f4Mul d (f4Mul f ⟨2, by omega⟩))
  let t4 := f4Mul b (f4Mul c (f4Mul f ⟨2, by omega⟩))
  let t5 := f4Mul b (f4Mul d (f4Mul f ⟨2, by omega⟩))
  change f4Add (f4Add t1 t2) (f4Add (f4Add t3 t4) t5) = f4Add (f4Add t1 t3) (f4Add (f4Add t4 t2) t5)
  have hperm : ∀ x1 x2 x3 x4 x5 : F4,
      f4Add (f4Add x1 x2) (f4Add (f4Add x3 x4) x5) = f4Add (f4Add x1 x3) (f4Add (f4Add x4 x2) x5) := by
    intro x1 x2 x3 x4 x5
    rw [f4Add_assoc x1 x2, f4Add_assoc x1 x3]; congr 1
    rw [f4Add_assoc x3 x4, f4Add_assoc x4 x2]
    rw [f4Add_left_comm x2 x3, f4Add_left_comm x2 x4]
  exact hperm t1 t2 t3 t4 t5

private theorem f16_mul_assoc_snd : ∀ a b c d e f : F4,
    let w : F4 := ⟨2, by omega⟩
    let p0 := f4Add (f4Mul a c) (f4Mul (f4Mul b d) w)
    let p1 := f4Add (f4Add (f4Mul a d) (f4Mul b c)) (f4Mul b d)
    let q0 := f4Add (f4Mul c e) (f4Mul (f4Mul d f) w)
    let q1 := f4Add (f4Add (f4Mul c f) (f4Mul d e)) (f4Mul d f)
    f4Add (f4Add (f4Mul p0 f) (f4Mul p1 e)) (f4Mul p1 f) =
    f4Add (f4Add (f4Mul a q1) (f4Mul b q0)) (f4Mul b q1) := by
  intro a b c d e f
  simp only [f4Add_mul, f4Mul_add, f4Mul_assoc]
  have hwf : f4Mul ⟨2, by omega⟩ f = f4Mul f ⟨2, by omega⟩ := f4Mul_comm _ _
  rw [hwf]
  let t1 := f4Mul a (f4Mul c f)
  let t2 := f4Mul b (f4Mul d (f4Mul f ⟨2, by omega⟩))
  let t3 := f4Mul a (f4Mul d e)
  let t4 := f4Mul b (f4Mul c e)
  let t5 := f4Mul b (f4Mul d e)
  let t6 := f4Mul a (f4Mul d f)
  let t7 := f4Mul b (f4Mul c f)
  let t8 := f4Mul b (f4Mul d f)
  change f4Add (f4Add (f4Add t1 t2) (f4Add (f4Add t3 t4) t5)) (f4Add (f4Add t6 t7) t8) =
         f4Add (f4Add (f4Add (f4Add t1 t3) t6) (f4Add t4 t2)) (f4Add (f4Add t7 t5) t8)
  have h8 : ∀ x1 x2 x3 x4 x5 x6 x7 x8 : F4,
      f4Add (f4Add (f4Add x1 x2) (f4Add (f4Add x3 x4) x5)) (f4Add (f4Add x6 x7) x8) =
      f4Add (f4Add (f4Add (f4Add x1 x3) x6) (f4Add x4 x2)) (f4Add (f4Add x7 x5) x8) := by
    intro x1 x2 x3 x4 x5 x6 x7 x8
    rw [← f4Add_assoc _ _ x8, ← f4Add_assoc _ _ x8]; congr 1
    have hl : f4Add (f4Add (f4Add x1 x2) (f4Add (f4Add x3 x4) x5)) (f4Add x6 x7) =
        f4Add x1 (f4Add x2 (f4Add x3 (f4Add x4 (f4Add x5 (f4Add x6 x7))))) := by
      rw [f4Add_assoc x1 x2, f4Add_assoc x3 x4, f4Add_assoc x1, f4Add_assoc x2, f4Add_assoc x3, f4Add_assoc x4]
    have hr : f4Add (f4Add (f4Add (f4Add x1 x3) x6) (f4Add x4 x2)) (f4Add x7 x5) =
        f4Add x1 (f4Add x2 (f4Add x3 (f4Add x4 (f4Add x5 (f4Add x6 x7))))) := by
      rw [f4Add_assoc x1 x3, f4Add_assoc x1, f4Add_assoc x1]; congr 1
      rw [f4Add_assoc x3 x6, f4Add_assoc x3, f4Add_assoc x6, f4Add_assoc x4 x2]
      rw [f4Add_left_comm x4 x2, f4Add_left_comm x6 x2, f4Add_left_comm x3 x2]; congr 1
      congr 1
      rw [f4Add_left_comm x6 x4]; congr 1
      rw [f4Add_comm x7 x5, f4Add_left_comm x6 x5]
    rw [hl, hr]
  exact h8 t1 t2 t3 t4 t5 t6 t7 t8

theorem f16Mul_assoc (x y z : F16) : f16Mul (f16Mul x y) z = f16Mul x (f16Mul y z) := by
  apply f16_ext <;> simp only [f16Mul, f16OfF4_fst, f16OfF4_snd]
  · exact f16_mul_assoc_fst _ _ _ _ _ _
  · exact f16_mul_assoc_snd _ _ _ _ _ _

theorem f16Mul_add (x y z : F16) : f16Mul x (f16Add y z) = f16Add (f16Mul x y) (f16Mul x z) := by
  apply f16_ext <;> simp only [f16Mul, f16Add, f16OfF4_fst, f16OfF4_snd]
  · simp only [f4Mul_add, f4Add_mul]
    rw [f4Add_assoc, ← f4Add_assoc (f4Mul (f16Fst x) (f16Fst z)), f4Add_comm (f4Mul (f16Fst x) (f16Fst z)),
        f4Add_assoc (f4Mul (f4Mul (f16Snd x) (f16Snd y)) _), ← f4Add_assoc]
  · simp only [f4Mul_add]
    have h6 : ∀ a1 a2 b1 b2 c1 c2 : F4,
        f4Add (f4Add (f4Add a1 a2) (f4Add b1 b2)) (f4Add c1 c2) =
        f4Add (f4Add (f4Add a1 b1) c1) (f4Add (f4Add a2 b2) c2) := by
      intro a1 a2 b1 b2 c1 c2
      rw [f4Add_assoc a1 a2, f4Add_assoc a1, f4Add_assoc a2, f4Add_assoc b1 b2]
      rw [f4Add_assoc a1 b1, f4Add_assoc a1, f4Add_assoc b1, f4Add_assoc a2 b2]
      congr 1
      rw [f4Add_left_comm a2 b1]; congr 1
      rw [f4Add_left_comm a2 b2, f4Add_left_comm a2 c1, f4Add_left_comm b2 c1, f4Add_left_comm b2 a2]
    exact h6 _ _ _ _ _ _

theorem f16Mul_inv_cancel : ∀ x : F16, x ≠ ⟨0, by omega⟩ → f16Mul x (f16Inv x) = ⟨1, by omega⟩ := by decide

instance instFinFieldF16 : FinField F16 where
  q := 16
  q_ge_two := by omega
  elems := id
  indexOf := id
  elems_indexOf := fun _ => rfl
  indexOf_elems := fun _ => rfl
  decEq := inferInstance
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add := f16Add
  neg := id
  mul := f16Mul
  inv := f16Inv
  add_assoc := f16Add_assoc
  add_comm := f16Add_comm
  zero_add := f16Zero_add
  add_neg_self := f16Add_self
  mul_assoc := f16Mul_assoc
  mul_comm := f16Mul_comm
  one_mul := f16One_mul
  mul_add := f16Mul_add
  one_ne_zero := by decide
  mul_inv_cancel := f16Mul_inv_cancel
  inv_zero := rfl

/-! ### 4. Vector & Matrix Algebra over Any FinField F -/

abbrev FVec (F : Type) (n : Nat) := Fin n → F
abbrev FMat (F : Type) (m n : Nat) := Fin m → Fin n → F

section LinAlg

variable {F : Type} [FinField F]

def sumF : (n : Nat) → (Fin n → F) → F
  | 0, _ => FinField.zero
  | n + 1, f => FinField.add (sumF n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem sumF_congr : (n : Nat) → {f g : Fin n → F} →
    (∀ i, f i = g i) → sumF n f = sumF n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
      dsimp [sumF]
      rw [sumF_congr n (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨n, Nat.lt_succ_self n⟩]

theorem sumF_zero : (n : Nat) → sumF n (fun _ => (FinField.zero : F)) = FinField.zero
  | 0 => rfl
  | n + 1 => by dsimp [sumF]; rw [sumF_zero n, FinField.zero_add]

theorem sumF_add : (n : Nat) → (f g : Fin n → F) →
    sumF n (fun i => FinField.add (f i) (g i)) = FinField.add (sumF n f) (sumF n g)
  | 0, _, _ => (FinField.zero_add FinField.zero).symm
  | n + 1, f, g => by
      dsimp [sumF]
      rw [sumF_add n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                     (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
      rw [FinField.add_assoc, ← FinField.add_assoc (sumF n (fun i => g _)) (f _),
          FinField.add_comm (sumF n (fun i => g _)) (f _),
          FinField.add_assoc (f _), ← FinField.add_assoc]

theorem sumF_neg : (n : Nat) → (f : Fin n → F) →
    sumF n (fun i => FinField.neg (f i)) = FinField.neg (sumF n f)
  | 0, _ => FinField.neg_zero.symm
  | n + 1, f => by
      dsimp [sumF]
      rw [sumF_neg n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), FinField.neg_add]

theorem sumF_sub (n : Nat) (f g : Fin n → F) :
    sumF n (fun i => FinField.sub (f i) (g i)) = FinField.sub (sumF n f) (sumF n g) := by
  dsimp [FinField.sub]
  rw [sumF_add, sumF_neg]

theorem sumF_mul_left : (n : Nat) → (c : F) → (f : Fin n → F) →
    sumF n (fun i => FinField.mul c (f i)) = FinField.mul c (sumF n f)
  | 0, c, _ => (FinField.mul_zero c).symm
  | n + 1, c, f => by
      dsimp [sumF]
      rw [sumF_mul_left n c (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), FinField.mul_add]

theorem sumF_mul_right (n : Nat) (f : Fin n → F) (c : F) :
    sumF n (fun i => FinField.mul (f i) c) = FinField.mul (sumF n f) c := by
  have h : ∀ i : Fin n, FinField.mul (f i) c = FinField.mul c (f i) := fun i => FinField.mul_comm _ _
  rw [sumF_congr n h, sumF_mul_left, FinField.mul_comm]

theorem sumF_swap : (m n : Nat) → (f : Fin m → Fin n → F) →
    sumF m (fun i => sumF n (fun j => f i j)) = sumF n (fun j => sumF m (fun i => f i j))
  | 0, n, _ => (sumF_zero n).symm
  | m + 1, n, f => by
      dsimp [sumF]
      rw [sumF_swap m n (fun i j => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j), ← sumF_add]

def deltaF {n : Nat} (i j : Fin n) : F :=
  if beqFin i j then FinField.one else FinField.zero

theorem deltaF_comm {n : Nat} (i j : Fin n) : (deltaF i j : F) = deltaF j i := by
  dsimp [deltaF]; rw [beqFin_comm]

theorem sumF_delta_left : (n : Nat) → (i : Fin n) → (f : Fin n → F) →
    sumF n (fun j => FinField.mul (deltaF i j) (f j)) = f i
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, f => by
      dsimp [sumF]
      by_cases hlast : i.1 = n
      · have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlast
        subst hi
        have hprev : ∀ j : Fin n,
            FinField.mul (deltaF (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
              (f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) = FinField.zero := by
          intro j
          have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
          dsimp [deltaF]; rw [(beqFin_false_iff _ _).mpr hne]; simp [FinField.zero_mul]
        rw [sumF_congr n hprev, sumF_zero, FinField.zero_add]
        dsimp [deltaF]; rw [beqFin_self]; simp [FinField.one_mul]
      · have hilt : i.1 < n := by omega
        have hne : i ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h => hlast (congrArg Fin.val h)
        have hlast0 : FinField.mul (deltaF i ⟨n, Nat.lt_succ_self n⟩) (f ⟨n, Nat.lt_succ_self n⟩) =
            FinField.zero := by
          dsimp [deltaF]; rw [(beqFin_false_iff _ _).mpr hne]; simp [FinField.zero_mul]
        rw [hlast0, FinField.add_zero]
        have hsub : ∀ j : Fin n,
            FinField.mul (deltaF i ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) =
            FinField.mul (deltaF (⟨i.1, hilt⟩ : Fin n) j) (f ⟨j.1, Nat.lt_succ_of_lt j.2⟩) := by
          intro j; rfl
        rw [sumF_congr n hsub, sumF_delta_left n ⟨i.1, hilt⟩ (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)]

theorem sumF_delta_right (n : Nat) (j : Fin n) (f : Fin n → F) :
    sumF n (fun i => FinField.mul (f i) (deltaF i j)) = f j := by
  have h : ∀ i : Fin n, FinField.mul (f i) (deltaF i j) = FinField.mul (deltaF j i) (f i) := by
    intro i; rw [FinField.mul_comm, deltaF_comm]
  rw [sumF_congr n h, sumF_delta_left]

theorem sumF_skip : (k : Nat) → (j0 : Fin (k + 1)) → (f : Fin (k + 1) → F) →
    sumF (k + 1) f = FinField.add (f j0) (sumF k (fun j => f (skipFin j0 j)))
  | 0, j0, f => by
      have hj0 : j0 = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      subst hj0; dsimp [sumF]; rw [FinField.zero_add, FinField.add_zero]
  | k + 1, j0, f => by
      by_cases hlast : j0.1 = k + 1
      · have hj0 : j0 = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext hlast
        subst hj0
        have hsub : ∀ j : Fin (k + 1), skipFin ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ j =
            ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
          intro j; dsimp [skipFin]; simp [j.2]
        change FinField.add (sumF (k + 1) (fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
               FinField.add (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) (sumF (k + 1) (fun j => f (skipFin ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ j)))
        rw [FinField.add_comm]
        congr 1
        exact sumF_congr (k + 1) (fun j => (congrArg f (hsub j)).symm)
      · have hjlt : j0.1 < k + 1 := by omega
        let j0' : Fin (k + 1) := ⟨j0.1, hjlt⟩
        have htop : skipFin j0 ⟨k, Nat.lt_succ_self k⟩ = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := by
          dsimp [skipFin]
          have hnot : ¬ (k < j0.1) := by omega
          simp only [hnot, ite_false]
        have hinit : ∀ j : Fin k,
            skipFin j0 ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
            ⟨(skipFin j0' j).1, Nat.lt_succ_of_lt (skipFin j0' j).2⟩ := by
          intro j; dsimp [skipFin, j0']; by_cases hlt : j.1 < j0.1 <;> simp [hlt]
        have ih := sumF_skip k j0' (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        have hjeq : (⟨j0'.1, Nat.lt_succ_of_lt j0'.2⟩ : Fin (k + 2)) = j0 := Fin.ext rfl
        calc sumF (k + 2) f
            = FinField.add (sumF (k + 1) (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) := rfl
          _ = FinField.add (FinField.add (f j0)
                (sumF k (fun j => f ⟨(skipFin j0' j).1, Nat.lt_succ_of_lt (skipFin j0' j).2⟩)))
                (f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) := by rw [ih, hjeq]
          _ = FinField.add (f j0) (FinField.add
                (sumF k (fun j => f (skipFin j0 ⟨j.1, Nat.lt_succ_of_lt j.2⟩)))
                (f (skipFin j0 ⟨k, Nat.lt_succ_self k⟩))) := by
                  rw [FinField.add_assoc, htop, sumF_congr k (fun j => (congrArg f (hinit j)).symm)]
          _ = FinField.add (f j0) (sumF (k + 1) (fun j => f (skipFin j0 j))) := rfl

def vecZero (n : Nat) : FVec F n := fun _ => FinField.zero
def unitVec (n : Nat) (j : Fin n) : FVec F n := fun i => deltaF i j
def vecAdd {n : Nat} (x y : FVec F n) : FVec F n := fun i => FinField.add (x i) (y i)
def vecNeg {n : Nat} (x : FVec F n) : FVec F n := fun i => FinField.neg (x i)
def vecSub {n : Nat} (x y : FVec F n) : FVec F n := fun i => FinField.sub (x i) (y i)
def vecScale {n : Nat} (c : F) (x : FVec F n) : FVec F n := fun i => FinField.mul c (x i)
def dotF {n : Nat} (x y : FVec F n) : F := sumF n (fun i => FinField.mul (x i) (y i))

def matZero (m n : Nat) : FMat F m n := fun _ _ => FinField.zero
def matId (n : Nat) : FMat F n n := fun i j => deltaF i j
def matTrans {m n : Nat} (A : FMat F m n) : FMat F n m := fun i j => A j i
def matAdd {m n : Nat} (A B : FMat F m n) : FMat F m n := fun i j => FinField.add (A i j) (B i j)
def matScale {m n : Nat} (c : F) (A : FMat F m n) : FMat F m n := fun i j => FinField.mul c (A i j)

def matVecMul {m n : Nat} (A : FMat F m n) (x : FVec F n) : FVec F m :=
  fun i => sumF n (fun j => FinField.mul (A i j) (x j))

def matMul {m k n : Nat} (A : FMat F m k) (B : FMat F k n) : FMat F m n :=
  fun i j => sumF k (fun r => FinField.mul (A i r) (B r j))

theorem vecAdd_zero_left {n : Nat} (x : FVec F n) : vecAdd (vecZero n) x = x := by
  funext i; exact FinField.zero_add (x i)

theorem vecAdd_zero_right {n : Nat} (x : FVec F n) : vecAdd x (vecZero n) = x := by
  funext i; exact FinField.add_zero (x i)

theorem vecAdd_comm {n : Nat} (x y : FVec F n) : vecAdd x y = vecAdd y x := by
  funext i; exact FinField.add_comm (x i) (y i)

theorem vecAdd_assoc {n : Nat} (x y z : FVec F n) : vecAdd (vecAdd x y) z = vecAdd x (vecAdd y z) := by
  funext i; exact FinField.add_assoc (x i) (y i) (z i)

theorem vecAdd_neg_self {n : Nat} (x : FVec F n) : vecAdd x (vecNeg x) = vecZero n := by
  funext i; exact FinField.add_neg_self (x i)

theorem matVecMul_zero {m n : Nat} (A : FMat F m n) : matVecMul A (vecZero n) = vecZero m := by
  funext i; dsimp [matVecMul, vecZero]
  rw [sumF_congr n (fun j => FinField.mul_zero (A i j)), sumF_zero]

theorem matVecMul_zeroMat {m n : Nat} (x : FVec F n) : matVecMul (matZero m n) x = vecZero m := by
  funext i; dsimp [matVecMul, matZero, vecZero]
  rw [sumF_congr n (fun j => FinField.zero_mul (x j)), sumF_zero]

theorem matVecMul_add {m n : Nat} (A : FMat F m n) (x y : FVec F n) :
    matVecMul A (vecAdd x y) = vecAdd (matVecMul A x) (matVecMul A y) := by
  funext i; dsimp [matVecMul, vecAdd]
  rw [sumF_congr n (fun j => FinField.mul_add (A i j) (x j) (y j)), sumF_add]

theorem matVecMul_matAdd {m n : Nat} (A B : FMat F m n) (x : FVec F n) :
    matVecMul (matAdd A B) x = vecAdd (matVecMul A x) (matVecMul B x) := by
  funext i; dsimp [matVecMul, matAdd, vecAdd]
  rw [sumF_congr n (fun j => FinField.add_mul (A i j) (B i j) (x j)), sumF_add]

theorem matVecMul_scale {m n : Nat} (A : FMat F m n) (c : F) (x : FVec F n) :
    matVecMul A (vecScale c x) = vecScale c (matVecMul A x) := by
  funext i; dsimp [matVecMul, vecScale]
  rw [← sumF_mul_left]
  exact sumF_congr n (fun j => FinField.mul_left_comm (A i j) c (x j))

theorem matVecMul_id {n : Nat} (x : FVec F n) : matVecMul (matId n) x = x := by
  funext i; exact sumF_delta_left n i x

theorem matMul_id_left {m n : Nat} (A : FMat F m n) : matMul (matId m) A = A := by
  funext i j; exact sumF_delta_left m i (fun r => A r j)

theorem matMul_id_right {m n : Nat} (A : FMat F m n) : matMul A (matId n) = A := by
  funext i j; exact sumF_delta_right n j (fun r => A i r)

theorem matMul_vec {m k n : Nat} (A : FMat F m k) (B : FMat F k n) (x : FVec F n) :
    matVecMul (matMul A B) x = matVecMul A (matVecMul B x) := by
  funext i; dsimp [matVecMul, matMul]
  have hl : ∀ j : Fin n, FinField.mul (sumF k (fun r => FinField.mul (A i r) (B r j))) (x j) =
      sumF k (fun r => FinField.mul (A i r) (FinField.mul (B r j) (x j))) := by
    intro j; rw [← sumF_mul_right]
    exact sumF_congr k (fun r => FinField.mul_assoc _ _ _)
  have hr : ∀ r : Fin k, FinField.mul (A i r) (sumF n (fun j => FinField.mul (B r j) (x j))) =
      sumF n (fun j => FinField.mul (A i r) (FinField.mul (B r j) (x j))) :=
    fun r => (sumF_mul_left n (A i r) _).symm
  rw [sumF_congr n hl, sumF_swap, sumF_congr k (fun r => (hr r).symm)]

theorem matMul_assoc {m k p n : Nat} (A : FMat F m k) (B : FMat F k p) (C : FMat F p n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j; exact congrFun (matMul_vec A B (fun r => C r j)) i

def isZeroVec {n : Nat} (x : FVec F n) : Bool :=
  match findFin n (fun i => !FinField.isZero (x i)) with
  | none => true
  | some _ => false

theorem isZeroVec_true_iff {n : Nat} (x : FVec F n) : isZeroVec x = true ↔ x = vecZero n := by
  dsimp [isZeroVec]
  cases hf : findFin n (fun i => !FinField.isZero (x i)) with
  | none =>
      constructor
      · intro _
        funext i
        have hi := findFin_none n (fun j => !FinField.isZero (x j)) hf i
        have hz : FinField.isZero (x i) = true := by
          cases hb : FinField.isZero (x i)
          · rw [hb] at hi; cases hi
          · rfl
        exact of_decide_eq_true hz
      · intro _; rfl
  | some i =>
      constructor
      · intro h; cases h
      · intro hx
        have hi := findFin_some n (fun j => !FinField.isZero (x j)) i hf
        rw [hx] at hi
        dsimp [vecZero, FinField.isZero] at hi
        simp at hi

theorem isZeroVec_false_iff {n : Nat} (x : FVec F n) : isZeroVec x = false ↔ x ≠ vecZero n := by
  cases hb : isZeroVec x
  · constructor
    · intro _ h; rw [(isZeroVec_true_iff x).mpr h] at hb; cases hb
    · intro _; rfl
  · constructor
    · intro h; cases h
    · intro hne; exact False.elim (hne ((isZeroVec_true_iff x).mp hb))

/-- Choice-free boolean equality and DecidableEq for vectors FVec F n. -/
def beqVec {n : Nat} (x y : FVec F n) : Bool :=
  isZeroVec (vecSub x y)

theorem beqVec_true_iff {n : Nat} (x y : FVec F n) : beqVec x y = true ↔ x = y := by
  dsimp [beqVec]
  rw [isZeroVec_true_iff]
  constructor
  · intro h; funext i
    exact FinField.sub_eq_zero_iff.mp (congrFun h i)
  · intro h; subst h; funext i; exact FinField.sub_self (x i)

instance instDecEqFVec {n : Nat} : DecidableEq (FVec F n) := fun x y =>
  match h : beqVec x y with
  | true => isTrue ((beqVec_true_iff x y).mp h)
  | false => isFalse (fun heq => by rw [(beqVec_true_iff x y).mpr heq] at h; cases h)

/-! ### 5. Constructive RREF KernelCert & Rank-Nullity over Any FinField F -/

structure KernelCert (m n : Nat) (A : FMat F m n) where
  rank : Nat
  free : Nat
  size_eq : rank + free = n
  rank_le_rows : rank ≤ m
  basis : FMat F n free
  coord : FMat F free n
  isPivot : Fin n → Bool
  freeCols : Fin free → Fin n
  pivot_count : countFin n isPivot = rank
  freeCols_inj : ∀ j1 j2, freeCols j1 = freeCols j2 → j1 = j2
  freeCols_not_pivot : ∀ j, isPivot (freeCols j) = false
  coord_def : ∀ j i, coord j i = deltaF i (freeCols j)
  basis_free_diag : ∀ j1 j2, basis (freeCols j1) j2 = deltaF j1 j2
  basis_support_pivot : ∀ i j, basis i j ≠ FinField.zero → i = freeCols j ∨ isPivot i = true
  kernel_sound : matMul A basis = matZero m free
  kernel_complete : ∀ z : FVec F n, matVecMul A z = vecZero m →
      matVecMul basis (matVecMul coord z) = z
  coord_left_inverse : matMul coord basis = matId free

def kernelCertZero (n : Nat) (A : FMat F 0 n) : KernelCert 0 n A where
  rank := 0
  free := n
  size_eq := Nat.zero_add n
  rank_le_rows := Nat.le_refl 0
  basis := matId n
  coord := matId n
  isPivot := fun _ => false
  freeCols := fun j => j
  pivot_count := countFin_false n
  freeCols_inj := fun _ _ h => h
  freeCols_not_pivot := fun _ => rfl
  coord_def := fun j i => deltaF_comm j i
  basis_free_diag := fun _ _ => rfl
  basis_support_pivot := fun i j h => by
    dsimp [matId, deltaF] at h
    cases hb : beqFin i j
    · rw [hb] at h; exact False.elim (h rfl)
    · exact Or.inl ((beqFin_true_iff i j).mp hb)
  kernel_sound := by funext i; exact Fin.elim0 i
  kernel_complete := fun z _ => by rw [matVecMul_id, matVecMul_id]
  coord_left_inverse := matMul_id_left (matId n)

def extendKernelCert {m n : Nat} (A : FMat F (m + 1) n)
    (kc : KernelCert m n (fun i => A ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) :
    KernelCert (m + 1) n A := by
  rcases kc with ⟨rank, free, size_eq, rank_le_rows, basis, coord, isPivot, freeCols,
                  pivot_count, freeCols_inj, freeCols_not_pivot, coord_def,
                  basis_free_diag, basis_support_pivot, kernel_sound,
                  kernel_complete, coord_left_inverse⟩
  let r : FVec F n := A ⟨m, Nat.lt_succ_self m⟩
  let s : FVec F free := fun j => sumF n (fun i => FinField.mul (r i) (basis i j))
  cases hs : findFin free (fun j => !FinField.isZero (s j)) with
  | none =>
      exact
        { rank := rank
          free := free
          size_eq := size_eq
          rank_le_rows := Nat.le_succ_of_le rank_le_rows
          basis := basis
          coord := coord
          isPivot := isPivot
          freeCols := freeCols
          pivot_count := pivot_count
          freeCols_inj := freeCols_inj
          freeCols_not_pivot := freeCols_not_pivot
          coord_def := coord_def
          basis_free_diag := basis_free_diag
          basis_support_pivot := basis_support_pivot
          kernel_sound := by
            funext i j
            by_cases hilt : i.1 < m
            · exact congrFun (congrFun kernel_sound ⟨i.1, hilt⟩) j
            · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.2; dsimp only; omega)
              subst hi
              have hj := findFin_none free (fun a => !FinField.isZero (s a)) hs j
              have hz : FinField.isZero (s j) = true := by
                cases hb : FinField.isZero (s j)
                · rw [hb] at hj; cases hj
                · rfl
              exact of_decide_eq_true hz
          kernel_complete := fun z hz =>
            kernel_complete z (by funext i; exact congrFun hz ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          coord_left_inverse := coord_left_inverse }
  | some j0 =>
      cases free with
      | zero => exact Fin.elim0 j0
      | succ k =>
          have hs0_b := findFin_some (k + 1) (fun a => !FinField.isZero (s a)) j0 hs
          have hs0 : s j0 ≠ FinField.zero := by
            intro heq
            dsimp [FinField.isZero] at hs0_b
            rw [heq] at hs0_b; simp at hs0_b
          let inv0 : F := FinField.inv (s j0)
          let coeff : Fin k → F := fun j => FinField.mul (s (skipFin j0 j)) inv0
          let newBasis : FMat F n k := fun i j =>
            FinField.sub (basis i (skipFin j0 j)) (FinField.mul (coeff j) (basis i j0))
          let newFreeCols : Fin k → Fin n := fun j => freeCols (skipFin j0 j)
          let newCoord : FMat F k n := fun j i => deltaF i (newFreeCols j)
          let newIsPivot : Fin n → Bool := fun i => cond (beqFin i (freeCols j0)) true (isPivot i)
          have hdiag_new : ∀ j1 j2 : Fin k, newBasis (newFreeCols j1) j2 = deltaF j1 j2 := by
            intro j1 j2
            dsimp [newBasis, newFreeCols]
            have h0 : basis (freeCols (skipFin j0 j1)) j0 = FinField.zero := by
              rw [basis_free_diag]
              dsimp [deltaF]; rw [(beqFin_false_iff _ _).mpr (skipFin_ne j0 j1)]; rfl
            have h1 : basis (freeCols (skipFin j0 j1)) (skipFin j0 j2) = deltaF j1 j2 := by
              rw [basis_free_diag]; dsimp [deltaF]
              cases hb : beqFin j1 j2
              · rw [(beqFin_false_iff _ _).mpr (fun heq => by
                  have hj := skipFin_inj j0 heq
                  rw [(beqFin_true_iff _ _).mpr hj] at hb; cases hb)]
              · have hj := (beqFin_true_iff j1 j2).mp hb; subst hj; rw [beqFin_self]
            rw [h0, h1, FinField.mul_zero, FinField.sub_zero]
          exact
            { rank := rank + 1
              free := k
              size_eq := by omega
              rank_le_rows := Nat.succ_le_succ rank_le_rows
              basis := newBasis
              coord := newCoord
              isPivot := newIsPivot
              freeCols := newFreeCols
              pivot_count := by
                dsimp [newIsPivot]
                rw [countFin_set_true n (freeCols j0) isPivot (freeCols_not_pivot j0), pivot_count]
              freeCols_inj := fun j1 j2 heq => skipFin_inj j0 (freeCols_inj _ _ heq)
              freeCols_not_pivot := fun j => by
                dsimp [newIsPivot, newFreeCols]
                have hne : freeCols (skipFin j0 j) ≠ freeCols j0 :=
                  fun heq => skipFin_ne j0 j (freeCols_inj _ _ heq)
                rw [(beqFin_false_iff _ _).mpr hne]; exact freeCols_not_pivot (skipFin j0 j)
              coord_def := fun _ _ => rfl
              basis_free_diag := hdiag_new
              basis_support_pivot := fun i j hij => by
                dsimp [newBasis, newFreeCols, newIsPivot] at hij ⊢
                by_cases hb1 : basis i (skipFin j0 j) = FinField.zero
                · rw [hb1] at hij
                  have hb2 : basis i j0 ≠ FinField.zero := by
                    intro h0; rw [h0, FinField.mul_zero, FinField.sub_zero] at hij; exact hij rfl
                  rcases basis_support_pivot i j0 hb2 with rfl | hpiv
                  · right; rw [beqFin_self]; rfl
                  · right; cases beqFin i (freeCols j0) <;> simp [cond, hpiv]
                · rcases basis_support_pivot i (skipFin j0 j) hb1 with rfl | hpiv
                  · exact Or.inl rfl
                  · right; cases beqFin i (freeCols j0) <;> simp [cond, hpiv]
              kernel_sound := by
                funext i j
                dsimp [matMul, newBasis, matZero]
                have hexp : ∀ c : Fin n,
                    FinField.mul (A i c) (FinField.sub (basis c (skipFin j0 j)) (FinField.mul (coeff j) (basis c j0))) =
                    FinField.sub (FinField.mul (A i c) (basis c (skipFin j0 j)))
                                 (FinField.mul (coeff j) (FinField.mul (A i c) (basis c j0))) := by
                  intro c
                  rw [FinField.mul_sub]
                  congr 1
                  rw [← FinField.mul_assoc, FinField.mul_comm (A i c) (coeff j), FinField.mul_assoc]
                rw [sumF_congr n hexp, sumF_sub, sumF_mul_left]
                by_cases hilt : i.1 < m
                · have h1 := congrFun (congrFun kernel_sound ⟨i.1, hilt⟩) (skipFin j0 j)
                  have h2 := congrFun (congrFun kernel_sound ⟨i.1, hilt⟩) j0
                  dsimp [matMul, matZero] at h1 h2
                  have hi_eq : A i = A ⟨(⟨i.1, hilt⟩ : Fin m).1, Nat.lt_succ_of_lt hilt⟩ := rfl
                  rw [hi_eq, h1, h2, FinField.mul_zero, FinField.sub_zero]
                · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.2; dsimp only; omega)
                  subst hi
                  change FinField.sub (s (skipFin j0 j)) (FinField.mul (coeff j) (s j0)) = FinField.zero
                  dsimp [coeff, inv0]
                  rw [FinField.mul_assoc, FinField.inv_mul_cancel hs0, FinField.mul_one, FinField.sub_self]
              kernel_complete := fun z hz => by
                have hz_prev : matVecMul (fun i => A ⟨i.1, Nat.lt_succ_of_lt i.2⟩) z = vecZero m := by
                  funext i; exact congrFun hz ⟨i.1, Nat.lt_succ_of_lt i.2⟩
                have hrepr0 := kernel_complete z hz_prev
                have hcoord' : ∀ a : Fin (k + 1), matVecMul coord z a = z (freeCols a) := by
                  intro a; dsimp [matVecMul]
                  rw [sumF_congr n (fun i => congrArg (fun b => FinField.mul b (z i)) (coord_def a i))]
                  rw [sumF_congr n (fun i => by rw [deltaF_comm]), sumF_delta_left]
                have hrepr : ∀ i : Fin n,
                    sumF (k + 1) (fun a => FinField.mul (basis i a) (z (freeCols a))) = z i := by
                  intro i
                  have hri : sumF (k + 1) (fun a => FinField.mul (basis i a) (matVecMul coord z a)) = z i :=
                    congrFun hrepr0 i
                  rw [sumF_congr (k + 1) (fun a => congrArg (fun b => FinField.mul (basis i a) b) (hcoord' a))] at hri
                  exact hri
                have hrz : sumF n (fun i => FinField.mul (r i) (z i)) = FinField.zero :=
                  congrFun hz ⟨m, Nat.lt_succ_self m⟩
                have hrz_exp : sumF (k + 1) (fun a => FinField.mul (s a) (z (freeCols a))) = FinField.zero := by
                  have hsub : ∀ i : Fin n, FinField.mul (r i) (z i) =
                      sumF (k + 1) (fun a => FinField.mul (FinField.mul (r i) (basis i a)) (z (freeCols a))) := by
                    intro i
                    rw [← hrepr i, ← sumF_mul_left]
                    exact sumF_congr (k + 1) (fun a => (FinField.mul_assoc _ _ _).symm)
                  rw [sumF_congr n hsub, sumF_swap] at hrz
                  have hs_eq : ∀ a : Fin (k + 1),
                      sumF n (fun i => FinField.mul (FinField.mul (r i) (basis i a)) (z (freeCols a))) =
                      FinField.mul (s a) (z (freeCols a)) := fun a => sumF_mul_right n _ _
                  rw [sumF_congr (k + 1) hs_eq] at hrz
                  exact hrz
                rw [sumF_skip k j0] at hrz_exp
                -- Solve for z (freeCols j0) = - sum_j coeff j * z (newFreeCols j)
                have hzj0 : z (freeCols j0) =
                    FinField.neg (sumF k (fun j => FinField.mul (coeff j) (z (newFreeCols j)))) := by
                  have h1 := FinField.eq_neg_of_add_eq_zero hrz_exp
                  have h2 := congrArg (FinField.mul inv0) h1
                  rw [← FinField.mul_assoc, FinField.inv_mul_cancel hs0, FinField.one_mul,
                      FinField.mul_neg, ← sumF_mul_left] at h2
                  rw [h2]
                  congr 1
                  exact sumF_congr k (fun j => by
                    dsimp [coeff, newFreeCols]
                    rw [← FinField.mul_assoc, FinField.mul_comm inv0 (s _)])
                funext i
                have hnewCoord_z : ∀ j : Fin k, matVecMul newCoord z j = z (newFreeCols j) := by
                  intro j; dsimp [matVecMul, newCoord]
                  rw [sumF_congr n (fun c => by rw [deltaF_comm]), sumF_delta_left]
                change sumF k (fun j => FinField.mul (newBasis i j) (matVecMul newCoord z j)) = z i
                rw [sumF_congr k (fun j => congrArg (fun b => FinField.mul (newBasis i j) b) (hnewCoord_z j))]
                rw [← hrepr i, sumF_skip k j0, hzj0]
                rw [FinField.mul_neg, ← sumF_mul_left, ← sumF_neg, ← sumF_add]
                refine sumF_congr k (fun j => ?_)
                dsimp [newBasis, newFreeCols]
                rw [FinField.sub_mul, FinField.add_comm]
                dsimp [FinField.sub]
                congr 1
                congr 1
                rw [FinField.mul_assoc, FinField.mul_left_comm (coeff j) (basis i j0)]
              coord_left_inverse := by
                funext j1 j2; dsimp [matMul, newCoord, matId]
                rw [sumF_congr n (fun i => by rw [deltaF_comm]), sumF_delta_left]
                exact hdiag_new j1 j2 }

def rrefKernelCert : {m n : Nat} → (A : FMat F m n) → KernelCert m n A
  | 0, n, A => kernelCertZero n A
  | _ + 1, _, A => extendKernelCert A (rrefKernelCert (fun i => A ⟨i.1, Nat.lt_succ_of_lt i.2⟩))

def matRank {m n : Nat} (A : FMat F m n) : Nat := (rrefKernelCert A).rank
def matNullity {m n : Nat} (A : FMat F m n) : Nat := (rrefKernelCert A).free

theorem rank_nullity_rect {m n : Nat} (A : FMat F m n) :
    matRank A + matNullity A = n ∧ matRank A ≤ m :=
  ⟨(rrefKernelCert A).size_eq, (rrefKernelCert A).rank_le_rows⟩

theorem matRank_le_cols {m n : Nat} (A : FMat F m n) : matRank A ≤ n := by
  have h := (rrefKernelCert A).size_eq; dsimp [matRank]; omega

theorem matRank_le_rows {m n : Nat} (A : FMat F m n) : matRank A ≤ m :=
  (rrefKernelCert A).rank_le_rows

theorem rank_le_of_kernel_sub {m1 m2 n : Nat} (A : FMat F m1 n) (B : FMat F m2 n)
    (hsub : ∀ z : FVec F n, matVecMul B z = vecZero m2 → matVecMul A z = vecZero m1) :
    matRank A ≤ matRank B := by
  let kcA := rrefKernelCert A
  let kcB := rrefKernelCert B
  let M : FMat F kcA.free kcB.free := matMul kcA.coord kcB.basis
  have hM_inj : ∀ u : FVec F kcB.free, matVecMul M u = vecZero kcA.free → u = vecZero kcB.free := by
    intro u hu
    let z := matVecMul kcB.basis u
    have hzB : matVecMul B z = vecZero m2 := by
      dsimp [z]; rw [← matMul_vec, kcB.kernel_sound, matVecMul_zeroMat]
    have hzA : matVecMul A z = vecZero m1 := hsub z hzB
    have hz_eq : matVecMul kcA.basis (matVecMul kcA.coord z) = z := kcA.kernel_complete z hzA
    have hcz : matVecMul kcA.coord z = vecZero kcA.free := by
      dsimp [z]; rw [← matMul_vec]; exact hu
    rw [hcz, matVecMul_zero] at hz_eq
    have hu_eq : u = matVecMul kcB.coord z := by
      dsimp [z]; rw [← matMul_vec, kcB.coord_left_inverse, matVecMul_id]
    rw [hu_eq, ← hz_eq, matVecMul_zero]
  have hfree_le : kcB.free ≤ kcA.free := by
    by_cases hgt : kcA.free < kcB.free
    · let kcM := rrefKernelCert M
      have hfree_pos : 0 < kcM.free := by
        have h1 := kcM.size_eq; have h2 := kcM.rank_le_rows; omega
      let u0 : FVec F kcB.free := fun i => kcM.basis i ⟨0, hfree_pos⟩
      have hu0_ker : matVecMul M u0 = vecZero kcA.free := by
        funext r; exact congrFun (congrFun kcM.kernel_sound r) ⟨0, hfree_pos⟩
      have hu0_zero : u0 = vecZero kcB.free := hM_inj u0 hu0_ker
      have h1 : u0 (kcM.freeCols ⟨0, hfree_pos⟩) = FinField.one := by
        dsimp [u0]; rw [kcM.basis_free_diag]; dsimp [deltaF]; rw [beqFin_self]; rfl
      have h0 : u0 (kcM.freeCols ⟨0, hfree_pos⟩) = FinField.zero := congrFun hu0_zero _
      rw [h1] at h0; exact False.elim (FinField.one_ne_zero h0)
    · omega
  have hA := kcA.size_eq; have hB := kcB.size_eq
  change kcA.rank ≤ kcB.rank; omega

theorem matRank_mul_le_right {m k n : Nat} (A : FMat F m k) (B : FMat F k n) :
    matRank (matMul A B) ≤ matRank B := by
  apply rank_le_of_kernel_sub
  intro z hz; rw [matMul_vec, hz, matVecMul_zero]

/-- Transpose rank inequality: rank(A^T) ≤ rank(A). -/
theorem matRank_trans_le {m n : Nat} (A : FMat F m n) :
    matRank (matTrans A) ≤ matRank A := by
  let kc := rrefKernelCert A
  let pivList : List (Fin n) := (List.finRange n).filter (fun i => kc.isPivot i)
  have hlen : pivList.length = kc.rank := by
    rw [← kc.pivot_count]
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
    exact hcnt n kc.isPivot
  let A_piv : FMat F kc.rank m := fun r i => A i (pivList.get ⟨r.1, by rw [hlen]; exact r.2⟩)
  have hsub : ∀ z : FVec F m, matVecMul A_piv z = vecZero kc.rank →
      matVecMul (matTrans A) z = vecZero n := by
    intro z hz
    have hpiv_zero : ∀ p : Fin n, kc.isPivot p = true →
        sumF m (fun i => FinField.mul (A i p) (z i)) = FinField.zero := by
      intro p hp
      have hmem : p ∈ pivList := List.mem_filter.mpr ⟨List.mem_finRange p, hp⟩
      rcases List.mem_iff_get.mp hmem with ⟨idx, hidx⟩
      have hr := congrFun hz ⟨idx.1, by rw [← hlen]; exact idx.2⟩
      dsimp [matVecMul, A_piv, vecZero] at hr
      have hget : pivList[idx.1] = p := hidx
      rw [hget] at hr; exact hr
    funext j
    let ej : FVec F n := unitVec n j
    let bj : FVec F n := matVecMul kc.basis (matVecMul kc.coord ej)
    let ej' : FVec F n := vecSub ej bj
    have hA_eq : matVecMul A ej' = matVecMul A ej := by
      dsimp [ej', bj]
      have hsub_mv : matVecMul A (vecSub ej (matVecMul kc.basis (matVecMul kc.coord ej))) =
          vecSub (matVecMul A ej) (matVecMul A (matVecMul kc.basis (matVecMul kc.coord ej))) := by
        funext i; dsimp [matVecMul, vecSub]
        rw [sumF_congr n (fun c => FinField.mul_sub _ _ _), sumF_sub]
      rw [hsub_mv, ← matMul_vec, kc.kernel_sound, matVecMul_zeroMat]
      funext i; exact FinField.sub_zero _
    have hAej : ∀ i : Fin m, matVecMul A ej i = A i j := by
      intro i; dsimp [matVecMul, ej, unitVec]; exact sumF_delta_right n j (fun c => A i c)
    have hej'_piv : ∀ c : Fin n, ej' c ≠ FinField.zero → kc.isPivot c = true := by
      intro c hc
      cases hp : kc.isPivot c with
      | true => rfl
      | false =>
          have hfree_or_piv : ∃ a : Fin kc.free, kc.freeCols a = c := by
            let inFree : Fin n → Bool := fun x =>
              match findFin kc.free (fun a => beqFin (kc.freeCols a) x) with
              | some _ => true
              | none => false
            have hdisj : ∀ x : Fin n, kc.isPivot x = true → inFree x = false := by
              intro x hxp; dsimp [inFree]
              cases hf : findFin kc.free (fun a => beqFin (kc.freeCols a) x) with
              | none => rfl
              | some a =>
                  have ha := (beqFin_true_iff _ _).mp
                    (findFin_some kc.free (fun b => beqFin (kc.freeCols b) x) a hf)
                  rw [← ha, kc.freeCols_not_pivot a] at hxp; cases hxp
            have hinFree_ge : kc.free ≤ countFin n inFree := by
              apply countFin_ge_of_inj kc.free n kc.freeCols kc.freeCols_inj
              intro a; dsimp [inFree]
              cases hf : findFin kc.free (fun b => beqFin (kc.freeCols b) (kc.freeCols a)) with
              | some _ => rfl
              | none =>
                  have ha := findFin_none kc.free (fun b => beqFin (kc.freeCols b) (kc.freeCols a)) hf a
                  rw [beqFin_self] at ha; cases ha
            have htot : countFin n (fun x => kc.isPivot x || inFree x) = n := by
              have hle := countFin_le_n n (fun x => kc.isPivot x || inFree x)
              rw [countFin_disjoint_add n kc.isPivot inFree hdisj, kc.pivot_count] at hle ⊢
              have hsz := kc.size_eq; omega
            have hc_in : (kc.isPivot c || inFree c) = true := by
              cases hb : (kc.isPivot c || inFree c)
              · have hset := countFin_set_true n c (fun x => kc.isPivot x || inFree x) hb
                have hle := countFin_le_n n (fun i => cond (beqFin i c) true (kc.isPivot i || inFree i))
                omega
              · rfl
            rw [hp] at hc_in
            dsimp [inFree] at hc_in
            cases hf : findFin kc.free (fun a => beqFin (kc.freeCols a) c) with
            | none => rw [hf] at hc_in; cases hc_in
            | some a =>
                exact ⟨a, (beqFin_true_iff _ _).mp
                  (findFin_some kc.free (fun b => beqFin (kc.freeCols b) c) a hf)⟩
          rcases hfree_or_piv with ⟨a, rfl⟩
          have hbj_a : bj (kc.freeCols a) = ej (kc.freeCols a) := by
            dsimp [bj]
            change sumF kc.free (fun b => FinField.mul (kc.basis (kc.freeCols a) b) (matVecMul kc.coord ej b)) = ej (kc.freeCols a)
            have h1 : ∀ b : Fin kc.free,
                FinField.mul (kc.basis (kc.freeCols a) b) (matVecMul kc.coord ej b) =
                FinField.mul (deltaF a b) (matVecMul kc.coord ej b) := fun b =>
              congrArg (fun x => FinField.mul x _) (kc.basis_free_diag a b)
            rw [sumF_congr kc.free h1, sumF_delta_left]
            dsimp [matVecMul]
            rw [sumF_congr n (fun i => congrArg (fun x => FinField.mul x _) (kc.coord_def a i))]
            rw [sumF_congr n (fun i => by rw [deltaF_comm]), sumF_delta_left]
          have h0 : ej' (kc.freeCols a) = FinField.zero := by
            dsimp [ej', vecSub]; rw [hbj_a, FinField.sub_self]
          exact False.elim (hc h0)
    -- Now (A^T z) j = sum_i A i j * z i = sum_i (A * ej') i * z i = sum_c ej' c * (A^T z) c = 0!
    dsimp [matVecMul, matTrans, vecZero]
    have hstep1 : sumF m (fun i => FinField.mul (A i j) (z i)) =
        sumF m (fun i => FinField.mul (matVecMul A ej' i) (z i)) := by
      refine sumF_congr m (fun i => ?_)
      rw [hA_eq, hAej i]
    rw [hstep1]
    dsimp [matVecMul]
    have hdist : ∀ i : Fin m,
        FinField.mul (sumF n (fun c => FinField.mul (A i c) (ej' c))) (z i) =
        sumF n (fun c => FinField.mul (ej' c) (FinField.mul (A i c) (z i))) := by
      intro i; rw [← sumF_mul_right]
      exact sumF_congr n (fun c => by rw [FinField.mul_assoc, FinField.mul_left_comm (A i c) (ej' c) (z i)])
    rw [sumF_congr m hdist, sumF_swap]
    have hzero_c : ∀ c : Fin n,
        sumF m (fun i => FinField.mul (ej' c) (FinField.mul (A i c) (z i))) = FinField.zero := by
      intro c
      rw [sumF_mul_left]
      by_cases hcz : ej' c = FinField.zero
      · rw [hcz, FinField.zero_mul]
      · rw [hpiv_zero c (hej'_piv c hcz), FinField.mul_zero]
    rw [sumF_congr n hzero_c, sumF_zero]
  have hrk := rank_le_of_kernel_sub (matTrans A) A_piv hsub
  exact Nat.le_trans hrk (matRank_le_rows A_piv)

theorem matRank_trans {m n : Nat} (A : FMat F m n) :
    matRank (matTrans A) = matRank A :=
  Nat.le_antisymm (matRank_trans_le A) (matRank_trans_le (matTrans A))

theorem matRank_mul_le_left {m k n : Nat} (A : FMat F m k) (B : FMat F k n) :
    matRank (matMul A B) ≤ matRank A := by
  have htr : matTrans (matMul A B) = matMul (matTrans B) (matTrans A) := by
    funext i j; dsimp [matTrans, matMul]
    exact sumF_congr k (fun r => FinField.mul_comm _ _)
  rw [← matRank_trans (matMul A B), htr, ← matRank_trans A]
  exact matRank_mul_le_right (matTrans B) (matTrans A)

theorem matRank_zero (m n : Nat) : matRank (matZero m n : FMat F m n) = 0 := by
  have hle : matRank (matZero m n : FMat F m n) ≤ matRank (matZero 0 n : FMat F 0 n) := by
    apply rank_le_of_kernel_sub
    intro z _; exact matVecMul_zeroMat z
  have h0 : matRank (matZero 0 n : FMat F 0 n) = 0 := by
    have := matRank_le_rows (matZero 0 n : FMat F 0 n); omega
  omega

theorem matRank_id (n : Nat) : matRank (matId n : FMat F n n) = n := by
  let hkc := rrefKernelCert (matId n : FMat F n n)
  have hfree0 : hkc.free = 0 := by
    by_cases hpos : 0 < hkc.free
    · let u : FVec F n := fun i => hkc.basis i ⟨0, hpos⟩
      have hu0 : matVecMul (matId n) u = vecZero n := by
        funext i; exact congrFun (congrFun hkc.kernel_sound i) ⟨0, hpos⟩
      rw [matVecMul_id] at hu0
      have h1 : u (hkc.freeCols ⟨0, hpos⟩) = FinField.one := by
        dsimp [u]; rw [hkc.basis_free_diag]; dsimp [deltaF]; rw [beqFin_self]; rfl
      have h0 : u (hkc.freeCols ⟨0, hpos⟩) = FinField.zero := congrFun hu0 _
      rw [h1] at h0; exact False.elim (FinField.one_ne_zero h0)
    · omega
  have hsz := hkc.size_eq
  change hkc.rank = n; omega

theorem matRank_eq_zero_iff {m n : Nat} (A : FMat F m n) :
    matRank A = 0 ↔ A = matZero m n := by
  constructor
  · intro hr0
    funext i j
    by_cases hne : A i j = FinField.zero
    · exact hne
    · let R : FMat F 1 m := fun _ r => deltaF i r
      let C : FMat F n 1 := fun c _ => deltaF c j
      let B : FMat F 1 1 := matMul R (matMul A C)
      have hB00 : B 0 0 = A i j := by
        dsimp [B, R, C, matMul]
        rw [sumF_delta_left m i (fun r => sumF n (fun c => FinField.mul (A r c) (deltaF c j)))]
        exact sumF_delta_right n j (fun c => A i c)
      have hsub : ∀ z : FVec F 1, matVecMul B z = vecZero 1 → matVecMul (matId 1) z = vecZero 1 := by
        intro z hz
        rw [matVecMul_id]
        have h0 := congrFun hz ⟨0, by omega⟩
        dsimp [matVecMul, sumF, vecZero] at h0
        rw [FinField.zero_add, hB00] at h0
        rcases FinField.mul_eq_zero_iff.mp h0 with hA0 | hz0
        · exact False.elim (hne hA0)
        · funext r; have hr : r = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hr]; exact hz0
      have h1 : 1 ≤ matRank B := by
        have hid := matRank_id (F := F) 1
        have hle := rank_le_of_kernel_sub (matId 1) B hsub
        omega
      have h2 : matRank B ≤ matRank (matMul A C) := matRank_mul_le_right R (matMul A C)
      have h3 : matRank (matMul A C) ≤ matRank A := matRank_mul_le_left A C
      omega
  · intro h; subst h; exact matRank_zero m n

/-! ### 6. Vector-Space Enumeration, Exact Kernel Counting & Uniform Fibers -/

def snocVec {n : Nat} (v : FVec F n) (a : F) : FVec F (n + 1) :=
  fun i => if h : i.1 < n then v ⟨i.1, h⟩ else a

def initVec {n : Nat} (v : FVec F (n + 1)) : FVec F n :=
  fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩

def sumVec : (n : Nat) → (FVec F n → Nat) → Nat
  | 0, g => g (fun i => Fin.elim0 i)
  | n + 1, g =>
      sumFin (FinField.q F) (fun c =>
        sumVec n (fun v => g (snocVec v (FinField.elems c))))

def countVec (n : Nat) (p : FVec F n → Bool) : Nat :=
  sumVec n (fun v => if p v then 1 else 0)

omit [FinField F] in
theorem snocVec_init_last {n : Nat} (v : FVec F (n + 1)) :
    snocVec (initVec v) (v ⟨n, Nat.lt_succ_self n⟩) = v := by
  funext i; dsimp [snocVec, initVec]
  split
  · rfl
  · rename_i h; have hi : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by have := i.2; dsimp only; omega); rw [hi]

theorem snocVec_add {n : Nat} (v w : FVec F n) (a b : F) :
    vecAdd (snocVec v a) (snocVec w b) = snocVec (vecAdd v w) (FinField.add a b) := by
  funext i; dsimp [vecAdd, snocVec]; split <;> rfl

theorem sumVec_congr : (n : Nat) → {f g : FVec F n → Nat} →
    (∀ v, f v = g v) → sumVec n f = sumVec n g
  | 0, _, _, h => h _
  | n + 1, _, _, h => by
      dsimp [sumVec]
      exact sumFin_congr _ (fun c => sumVec_congr n (fun v => h _))

theorem sumVec_const : (n c : Nat) → sumVec (F := F) n (fun _ => c) = (FinField.q F) ^ n * c
  | 0, c => by simp [sumVec]
  | n + 1, c => by
      dsimp [sumVec]
      rw [sumFin_congr _ (fun _ => sumVec_const n c), sumFin_const, Nat.pow_succ, Nat.mul_assoc,
          Nat.mul_left_comm (FinField.q F) ((FinField.q F) ^ n) c]

theorem sumVec_add : (n : Nat) → (f g : FVec F n → Nat) →
    sumVec n (fun v => f v + g v) = sumVec n f + sumVec n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
      dsimp [sumVec]
      rw [sumFin_congr _ (fun c => sumVec_add n _ _), sumFin_add]

theorem sumVec_mul_left : (n c : Nat) → (f : FVec F n → Nat) →
    sumVec n (fun v => c * f v) = c * sumVec n f
  | 0, _, _ => rfl
  | n + 1, c, f => by
      dsimp [sumVec]
      rw [sumFin_congr _ (fun a => sumVec_mul_left n c _), sumFin_mul_left]

theorem sumVec_le : (n : Nat) → {f g : FVec F n → Nat} →
    (∀ v, f v ≤ g v) → sumVec n f ≤ sumVec n g
  | 0, _, _, h => h _
  | n + 1, _, _, h => by
      dsimp [sumVec]
      exact sumFin_le _ (fun c => sumVec_le n (fun v => h _))

theorem sumVec_swap : (m n : Nat) → (f : FVec F m → FVec F n → Nat) →
    sumVec m (fun u => sumVec n (fun v => f u v)) = sumVec n (fun v => sumVec m (fun u => f u v))
  | 0, n, f => rfl
  | m + 1, n, f => by
      dsimp [sumVec]
      have h1 : ∀ c : Fin (FinField.q F),
          sumVec m (fun u => sumVec n (fun v => f (snocVec u (FinField.elems c)) v)) =
          sumVec n (fun v => sumVec m (fun u => f (snocVec u (FinField.elems c)) v)) :=
        fun c => sumVec_swap m n (fun u v => f (snocVec u (FinField.elems c)) v)
      rw [sumFin_congr _ h1]
      -- Push sumFin inside sumVec n
      have hpush : ∀ (k : Nat) (g : Fin (FinField.q F) → FVec F k → Nat),
          sumFin (FinField.q F) (fun c => sumVec k (fun v => g c v)) =
          sumVec k (fun v => sumFin (FinField.q F) (fun c => g c v)) := by
        intro k
        induction k with
        | zero => intro g; rfl
        | succ k ihk =>
            intro g; dsimp [sumVec]
            have hswap_fin : ∀ (a b : Nat) (h : Fin a → Fin b → Nat),
                sumFin a (fun i => sumFin b (fun j => h i j)) =
                sumFin b (fun j => sumFin a (fun i => h i j)) := by
              intro a
              induction a with
              | zero => intro b _; simp [sumFin, sumFin_const]
              | succ a iha =>
                  intro b h; dsimp [sumFin]; rw [iha, ← sumFin_add]
            rw [hswap_fin]
            exact sumFin_congr _ (fun d => ihk (fun c v => g c (snocVec v (FinField.elems d))))
      exact hpush n (fun c v => sumVec m (fun u => f (snocVec u (FinField.elems c)) v))

/-- Bijection invariance for finite sums over Fin m. -/
theorem sumFin_bij {m : Nat} (σ τ : Fin m → Fin m) (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i)
    (f : Fin m → Nat) : sumFin m (fun i => f (σ i)) = sumFin m f := by
  -- Prove via list permutation / indicator sum: sum_i f(σ i) = sum_i sum_j (if σ i = j then f j else 0)
  have h1 : ∀ i : Fin m, f (σ i) = sumFin m (fun j => if beqFin (σ i) j then f j else 0) := by
    intro i
    have hgo : ∀ (k : Nat) (a : Fin k) (g : Fin k → Nat),
        sumFin k (fun j => if beqFin a j then g j else 0) = g a := by
      intro k
      induction k with
      | zero => intro a _; exact Fin.elim0 a
      | succ k ih =>
          intro a g; dsimp [sumFin]
          by_cases hlast : a.1 = k
          · have ha : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast; subst ha
            have h0 : sumFin k (fun j => if beqFin (⟨k, Nat.lt_succ_self k⟩ : Fin (k+1)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩ then g ⟨j.1, Nat.lt_succ_of_lt j.2⟩ else 0) = 0 := by
              have hc : sumFin k (fun j => if beqFin (⟨k, Nat.lt_succ_self k⟩ : Fin (k+1)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩ then g ⟨j.1, Nat.lt_succ_of_lt j.2⟩ else 0) = sumFin k (fun _ => 0) :=
                sumFin_congr k (fun j => by
                  have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k+1)) ≠ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp at this; omega
                  simp [(beqFin_false_iff _ _).mpr hne])
              rw [hc, sumFin_const]; simp
            rw [h0, beqFin_self]; simp
          · have hne : a ≠ ⟨k, Nat.lt_succ_self k⟩ := fun h => hlast (congrArg Fin.val h)
            rw [(beqFin_false_iff _ _).mpr hne]; simp
            exact ih ⟨a.1, by omega⟩ (fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
    exact (hgo m (σ i) f).symm
  have h2 : ∀ j : Fin m, sumFin m (fun i => if beqFin (σ i) j then f j else 0) = f j := by
    intro j
    have hcongr : ∀ i : Fin m, (if beqFin (σ i) j then f j else 0) = (if beqFin (τ j) i then f j else 0) := by
      intro i
      by_cases hij : σ i = j
      · have hti : τ j = i := by rw [← hij, hτσ i]
        rw [(beqFin_true_iff _ _).mpr hij, (beqFin_true_iff _ _).mpr hti]
      · have hti : τ j ≠ i := fun h => hij (by rw [← h, hστ j])
        rw [(beqFin_false_iff _ _).mpr hij, (beqFin_false_iff _ _).mpr hti]
    rw [sumFin_congr m hcongr]
    have hgo : ∀ (k : Nat) (a : Fin k) (c : Nat),
        sumFin k (fun i => if beqFin a i then c else 0) = c := by
      intro k
      induction k with
      | zero => intro a _; exact Fin.elim0 a
      | succ k ih =>
          intro a c; dsimp [sumFin]
          by_cases hlast : a.1 = k
          · have ha : a = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hlast; subst ha
            have h0 : sumFin k (fun j => if beqFin (⟨k, Nat.lt_succ_self k⟩ : Fin (k+1)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩ then c else 0) = 0 := by
              have hc : sumFin k (fun j => if beqFin (⟨k, Nat.lt_succ_self k⟩ : Fin (k+1)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩ then c else 0) = sumFin k (fun _ => 0) :=
                sumFin_congr k (fun j => by
                  have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k+1)) ≠ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
                    intro h; have := congrArg Fin.val h; dsimp at this; omega
                  simp [(beqFin_false_iff _ _).mpr hne])
              rw [hc, sumFin_const]; simp
            rw [h0, beqFin_self]; simp
          · have hne : a ≠ ⟨k, Nat.lt_succ_self k⟩ := fun h => hlast (congrArg Fin.val h)
            rw [(beqFin_false_iff _ _).mpr hne]; simp
            exact ih ⟨a.1, by omega⟩ c
    exact hgo m (τ j) (f j)
  have hswap : ∀ (a b : Nat) (h : Fin a → Fin b → Nat),
      sumFin a (fun i => sumFin b (fun j => h i j)) = sumFin b (fun j => sumFin a (fun i => h i j)) := by
    intro a
    induction a with
    | zero => intro b _; simp [sumFin, sumFin_const]
    | succ a iha => intro b h; dsimp [sumFin]; rw [iha, ← sumFin_add]
  rw [sumFin_congr m h1, hswap, sumFin_congr m h2]

/-- Translation invariance of sumVec: sum_{v} f(v + a) = sum_{v} f(v). -/
theorem sumVec_shift_inv : (n : Nat) → (a : FVec F n) → (f : FVec F n → Nat) →
    sumVec n (fun v => f (vecAdd v a)) = sumVec n f
  | 0, a, f => by
      dsimp [sumVec]
      have h : vecAdd (F := F) (fun i => Fin.elim0 i) a = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
      rw [h]
  | n + 1, a, f => by
      dsimp [sumVec]
      let a_init := initVec a
      let a_last := a ⟨n, Nat.lt_succ_self n⟩
      have hinner : ∀ c : Fin (FinField.q F),
          sumVec n (fun v => f (vecAdd (snocVec v (FinField.elems c)) a)) =
          sumVec n (fun v => f (snocVec v (FinField.add (FinField.elems c) a_last))) := by
        intro c
        have hstep : ∀ v : FVec F n,
            vecAdd (snocVec v (FinField.elems c)) a =
            snocVec (vecAdd v a_init) (FinField.add (FinField.elems c) a_last) := by
          intro v; rw [← snocVec_add, snocVec_init_last]
        rw [sumVec_congr n (fun v => congrArg f (hstep v))]
        exact sumVec_shift_inv n a_init (fun v => f (snocVec v (FinField.add (FinField.elems c) a_last)))
      rw [sumFin_congr _ hinner]
      let σ : Fin (FinField.q F) → Fin (FinField.q F) :=
        fun c => FinField.indexOf (FinField.add (FinField.elems c) a_last)
      let τ : Fin (FinField.q F) → Fin (FinField.q F) :=
        fun c => FinField.indexOf (FinField.sub (FinField.elems c) a_last)
      have hστ : ∀ c, σ (τ c) = c := by
        intro c; dsimp [σ, τ]
        rw [FinField.elems_indexOf, FinField.add_sub_cancel, FinField.indexOf_elems]
      have hτσ : ∀ c, τ (σ c) = c := by
        intro c; dsimp [σ, τ]
        rw [FinField.elems_indexOf, FinField.sub_add_cancel, FinField.indexOf_elems]
      have hre : ∀ c : Fin (FinField.q F),
          sumVec n (fun v => f (snocVec v (FinField.add (FinField.elems c) a_last))) =
          sumVec n (fun v => f (snocVec v (FinField.elems (σ c)))) := by
        intro c; dsimp [σ]; rw [FinField.elems_indexOf]
      rw [sumFin_congr _ hre]
      exact sumFin_bij σ τ hστ hτσ (fun c => sumVec n (fun v => f (snocVec v (FinField.elems c))))

/-- General bijection invariance for sumVec via indicator double-sum. -/
theorem sumVec_delta : (n : Nat) → (a : FVec F n) → (f : FVec F n → Nat) →
    sumVec n (fun v => if v = a then f v else 0) = f a
  | 0, a, f => by
      dsimp [sumVec]
      have heq : (fun i => Fin.elim0 i) = a := by funext i; exact Fin.elim0 i
      rw [heq]; simp
  | n + 1, a, f => by
      dsimp [sumVec]
      let c0 := FinField.indexOf (a ⟨n, Nat.lt_succ_self n⟩)
      have h0 : FinField.elems c0 = a ⟨n, Nat.lt_succ_self n⟩ := FinField.elems_indexOf _
      have hinner : ∀ c : Fin (FinField.q F),
          sumVec n (fun v => if snocVec v (FinField.elems c) = a then f (snocVec v (FinField.elems c)) else 0) =
          if beqFin c0 c then f a else 0 := by
        intro c
        by_cases hc : c0 = c
        · subst hc
          rw [beqFin_self]; simp only [ite_true]
          have hcond : ∀ v : FVec F n,
              (if snocVec v (FinField.elems c0) = a then f (snocVec v (FinField.elems c0)) else 0) =
              (if v = initVec a then f (snocVec v (FinField.elems c0)) else 0) := by
            intro v
            by_cases hv : v = initVec a
            · subst hv
              have heq : snocVec (initVec a) (FinField.elems c0) = a := by rw [h0, snocVec_init_last]
              simp only [heq, ite_true]
            · have hne : snocVec v (FinField.elems c0) ≠ a := by
                intro heq; apply hv; funext i
                have hi := congrFun heq ⟨i.1, Nat.lt_succ_of_lt i.2⟩
                dsimp [snocVec] at hi; simp [i.2] at hi; exact hi
              simp [hv, hne]
          rw [sumVec_congr n hcond, sumVec_delta n (initVec a), h0, snocVec_init_last]
        · rw [(beqFin_false_iff _ _).mpr hc]; simp only [Bool.false_eq_true, ite_false]
          have hzero : ∀ v : FVec F n,
              (if snocVec v (FinField.elems c) = a then f (snocVec v (FinField.elems c)) else 0) = 0 := by
            intro v
            have hne : snocVec v (FinField.elems c) ≠ a := by
              intro heq
              have hlast := congrFun heq ⟨n, Nat.lt_succ_self n⟩
              dsimp [snocVec] at hlast; simp at hlast
              apply hc
              have := congrArg FinField.indexOf hlast
              rw [FinField.indexOf_elems] at this
              exact this.symm
            simp [hne]
          rw [sumVec_congr n hzero, sumVec_const]; simp
      rw [sumFin_congr _ hinner]
      have hgo : ∀ (k : Nat) (i0 : Fin k) (val : Nat),
          sumFin k (fun i => if beqFin i0 i then val else 0) = val := by
        intro k
        induction k with
        | zero => intro i0 _; exact Fin.elim0 i0
        | succ k ih =>
            intro i0 val; dsimp [sumFin]
            by_cases hl : i0.1 = k
            · have hi0 : i0 = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hl; subst hi0
              have hz : sumFin k (fun j => if beqFin (⟨k, Nat.lt_succ_self k⟩ : Fin (k+1)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩ then val else 0) = 0 := by
                have hc : sumFin k (fun j => if beqFin (⟨k, Nat.lt_succ_self k⟩ : Fin (k+1)) ⟨j.1, Nat.lt_succ_of_lt j.2⟩ then val else 0) = sumFin k (fun _ => 0) :=
                  sumFin_congr k (fun j => by
                    have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k+1)) ≠ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
                      intro h; have := congrArg Fin.val h; dsimp at this; omega
                    simp [(beqFin_false_iff _ _).mpr hne])
                rw [hc, sumFin_const]; simp
              rw [hz, beqFin_self]; simp
            · have hne : i0 ≠ ⟨k, Nat.lt_succ_self k⟩ := fun h => hl (congrArg Fin.val h)
              rw [(beqFin_false_iff _ _).mpr hne]; simp
              exact ih ⟨i0.1, by omega⟩ val
      exact hgo _ c0 (f a)

/-- Exact kernel sum via KernelCert: summing g over {z : A*z = 0} equals summing g(basis * u) over u : F^free! -/
theorem sumVec_kernel_eq {m n : Nat} (A : FMat F m n) (g : FVec F n → Nat) :
    let kc := rrefKernelCert A
    sumVec n (fun z => if isZeroVec (matVecMul A z) then g z else 0) =
    sumVec kc.free (fun u => g (matVecMul kc.basis u)) := by
  intro kc
  -- Double sum over (z : F^n, u : F^free) of (if z = basis * u then g z else 0)
  have hlhs : ∀ z : FVec F n,
      (if isZeroVec (matVecMul A z) then g z else 0) =
      sumVec kc.free (fun u => if matVecMul kc.basis u = z then g z else 0) := by
    intro z
    by_cases hz : matVecMul A z = vecZero m
    · rw [(isZeroVec_true_iff _).mpr hz]; simp only [ite_true]
      let u0 := matVecMul kc.coord z
      have huniq : ∀ u : FVec F kc.free, matVecMul kc.basis u = z ↔ u = u0 := by
        intro u; constructor
        · intro hu; dsimp [u0]; rw [← hu, ← matMul_vec, kc.coord_left_inverse, matVecMul_id]
        · intro hu; subst hu; exact kc.kernel_complete z hz
      have hcongr : ∀ u : FVec F kc.free,
          (if matVecMul kc.basis u = z then g z else 0) = (if u = u0 then g z else 0) := by
        intro u; by_cases hu : u = u0
        · subst hu
          have heq : matVecMul kc.basis u0 = z := (huniq u0).mpr rfl
          simp only [heq, ite_true]
        · have hne : matVecMul kc.basis u ≠ z := fun h => hu ((huniq u).mp h)
          simp [hu, hne]
      rw [sumVec_congr kc.free hcongr, sumVec_delta kc.free u0 (fun _ => g z)]
    · rw [(isZeroVec_false_iff _).mpr hz]; simp only [Bool.false_eq_true, ite_false]
      have hzero : ∀ u : FVec F kc.free, (if matVecMul kc.basis u = z then g z else 0) = 0 := by
        intro u
        have hne : matVecMul kc.basis u ≠ z := by
          intro heq; apply hz; rw [← heq, ← matMul_vec, kc.kernel_sound, matVecMul_zeroMat]
        simp [hne]
      rw [sumVec_congr kc.free hzero, sumVec_const]; simp
  rw [sumVec_congr n hlhs, sumVec_swap]
  refine sumVec_congr kc.free (fun u => ?_)
  have hsym : ∀ z : FVec F n,
      (if matVecMul kc.basis u = z then g z else 0) = (if z = matVecMul kc.basis u then g z else 0) := by
    intro z; by_cases h : z = matVecMul kc.basis u
    · simp [h]
    · have h' : matVecMul kc.basis u ≠ z := fun heq => h heq.symm
      simp [h, h']
  rw [sumVec_congr n hsym, sumVec_delta n (matVecMul kc.basis u) g]

/-- Exact Kernel Cardinality: |ker A| = q^(n - matRank A). -/
theorem countVec_kernel_eq_pow {m n : Nat} (A : FMat F m n) :
    countVec n (fun z => isZeroVec (matVecMul A z)) = (FinField.q F) ^ (n - matRank A) := by
  dsimp [countVec]
  rw [sumVec_kernel_eq A (fun _ => 1), sumVec_const, Nat.mul_one]
  have hsz := (rrefKernelCert A).size_eq
  have hfree : (rrefKernelCert A).free = n - matRank A := by dsimp [matRank]; omega
  rw [hfree]

end LinAlg

end LowCharRank
