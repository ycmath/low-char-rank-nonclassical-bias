/-
  LowCharRank/F16Descent.lean — Grand Theorem B2 (Part 2): Explicit F_16 -> F_2 Descent

  Constructive, pure-core Lean 4 (v4.35.0, ZERO mathlib, strictly [propext, Quot.sound], pure kernel):
  1. Explicit rank-6 F_4 triple-multiplication decomposition (verified by kernel decide).
  2. Explicit rank-24 F_16 triple-multiplication decomposition via F_4[s]/(s^2+s+w) Lagrange
     interpolation (proved algebraically for all x, y, z in F_16; pure kernel).
  3. Coordinate-restriction partition-rank descent: HasPR4 (extF2ToF16 T) r -> HasPR4 T (4 * r).
  4. Pullback monotonicity (all 4 slots), exact direct-sum multiplicativity of zeroCountT4,
     4th-slot zero-condition equivalence over F_16 and F_2, and analytic-rank extension bound:
       16^(nx+ny+nz) * |Z_{F_2}(T)|^24 <= (2^(nx+ny+nz))^24 * |Z_{F_16}(T_K)|
     (equivalently beta_{F_16}(T_K) >= beta_{F_2}(T)^24, i.e., a_{F_16}(T_K) <= 6 * a_{F_2}(T)).
  5. Chained Grand Theorem B2 over F_2:
       pr_{F_2}(T_4) <= 4 * 114 * 6 * a_{F_2}(T_4) = 2736 * a_{F_2}(T_4)
     in exact cleared-denominator Nat form:
       |Z_{F_2}(T)|^2736 * 2^pr <= (2^(nx+ny+nz))^2736.
-/
import LowCharRank.FinFieldCore
import LowCharRank.Order4Schur

namespace LowCharRank

/-! ### 0. Small Pure-Nat Division & Index Helpers -/

private theorem pos_of_lt_mul_left {a m n : Nat} (h : a < m * n) : 0 < n := by
  cases n with
  | zero => simp at h
  | succ _ => omega

private theorem div_lt_of_lt_mul_left {a m n : Nat} (h : a < m * n) : a / n < m := by
  have hn : 0 < n := pos_of_lt_mul_left h
  cases Nat.lt_or_ge (a / n) m with
  | inl hlt => exact hlt
  | inr hge =>
      have hmul : m * n ≤ (a / n) * n := Nat.mul_le_mul_right n hge
      have hdm : (a / n) * n ≤ a := by
        have h1 := Nat.div_add_mod a n
        rw [Nat.mul_comm n (a / n)] at h1
        omega
      exact False.elim (Nat.lt_irrefl a (Nat.lt_of_lt_of_le h (Nat.le_trans hmul hdm)))

private theorem le_div_of_mul_le_left {a k n : Nat} (hn : 0 < n) (h : k * n ≤ a) : k ≤ a / n :=
  (Nat.le_div_iff_mul_le hn).mpr h

private theorem sumF_cast {F : Type} [FinField F] {m k : Nat} (h : m = k) (f : Fin m → F) :
    sumF m f = sumF k (fun i => f ⟨i.1, h ▸ i.2⟩) := by
  subst h; rfl

private theorem sumF_add_dim {F : Type} [FinField F] (n1 : Nat) :
    ∀ (n2 : Nat) (f : Fin (n1 + n2) → F),
    sumF (n1 + n2) f = FinField.add (sumF n1 (fun i => f ⟨i.1, by omega⟩))
                                    (sumF n2 (fun j => f ⟨n1 + j.1, by omega⟩))
  | 0, f => by
      dsimp [sumF]; rw [FinField.add_zero]
  | n2 + 1, f => by
      change FinField.add (sumF (n1 + n2) (fun i => f ⟨i.1, by omega⟩)) (f ⟨n1 + n2, by omega⟩) =
             FinField.add (sumF n1 (fun i => f ⟨i.1, by omega⟩))
               (FinField.add (sumF n2 (fun j => f ⟨n1 + j.1, by omega⟩)) (f ⟨n1 + n2, by omega⟩))
      rw [sumF_add_dim n1 n2 (fun i => f ⟨i.1, by omega⟩), FinField.add_assoc]

private theorem sumF_mul_split {F : Type} [FinField F] (a b : Nat) (f : Fin (a * b) → F) :
    sumF (a * b) f = sumF a (fun i => sumF b (fun j => f ⟨i.1 * b + j.1, by
      have hi : i.1 + 1 ≤ a := i.2
      calc i.1 * b + j.1 < i.1 * b + b := Nat.add_lt_add_left j.2 _
        _ = (i.1 + 1) * b := (Nat.succ_mul i.1 b).symm
        _ ≤ a * b := Nat.mul_le_mul_right b hi⟩)) := by
  induction a with
  | zero =>
      rw [sumF_cast (Nat.zero_mul b)]; rfl
  | succ a iha =>
      rw [sumF_cast (Nat.succ_mul a b), sumF_add_dim (a * b) b]
      dsimp [sumF]
      rw [iha (fun t => f ⟨t.1, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_le t.2 (Nat.le_add_right _ b)) (Nat.succ_mul a b).symm⟩)]

/-! ### 1. Explicit Rank-6 F_4 and Rank-24 F_16 Binary Triple-Multiplication Decompositions -/

def f4Bit0 (a : F4) : F2 := (a.1 % 2) == 1
def f4Bit1 (a : F4) : F2 := (a.1 / 2) == 1
def f4ScaleF2 (b : F2) (a : F4) : F4 := if b then a else ⟨0, by omega⟩

/-- The 6 binary linear functionals for rank-6 F_4 triple multiplication. -/
def f4Phi (r : Fin 6) (a : F4) : F2 :=
  match r.1 with
  | 0 => f4Bit0 a
  | 1 => f4Bit1 a
  | 2 => xor (f4Bit0 a) (f4Bit1 a)
  | 3 => f4Bit1 a
  | 4 => f4Bit0 a
  | _ => f4Bit0 a

def f4Psi (r : Fin 6) (b : F4) : F2 :=
  match r.1 with
  | 0 => f4Bit0 b
  | 1 => f4Bit1 b
  | 2 => xor (f4Bit0 b) (f4Bit1 b)
  | 3 => f4Bit0 b
  | 4 => f4Bit1 b
  | _ => f4Bit0 b

def f4Chi (r : Fin 6) (c : F4) : F2 :=
  match r.1 with
  | 0 => f4Bit0 c
  | 1 => f4Bit1 c
  | 2 => xor (f4Bit0 c) (f4Bit1 c)
  | 3 => f4Bit0 c
  | 4 => f4Bit0 c
  | _ => f4Bit1 c

/-- Output weights in F_4: r0 = t2^t3^t4^t5, r1 = t0^t1^t2 -> (2, 2, 3, 1, 1, 1). -/
def f4Out (r : Fin 6) : F4 :=
  match r.1 with
  | 0 => ⟨2, by omega⟩
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨3, by omega⟩
  | 3 => ⟨1, by omega⟩
  | 4 => ⟨1, by omega⟩
  | _ => ⟨1, by omega⟩

theorem f4Phi_add : ∀ (r : Fin 6) (a b : F4),
    f4Phi r (f4Add a b) = FinField.add (f4Phi r a) (f4Phi r b) := by decide

theorem f4Psi_add : ∀ (r : Fin 6) (a b : F4),
    f4Psi r (f4Add a b) = FinField.add (f4Psi r a) (f4Psi r b) := by decide

theorem f4Chi_add : ∀ (r : Fin 6) (a b : F4),
    f4Chi r (f4Add a b) = FinField.add (f4Chi r a) (f4Chi r b) := by decide

/-- Exact rank-6 binary triple-multiplication identity on F_4 (64 cases, kernel decide). -/
theorem f4Triple_rank6_exact : ∀ (a b c : F4),
    sumF 6 (fun r => f4ScaleF2 (FinField.mul (FinField.mul (f4Phi r a) (f4Psi r b)) (f4Chi r c)) (f4Out r)) =
    f4Mul (f4Mul a b) c := by decide

def f16ScaleF2 (b : F2) (x : F16) : F16 := if b then x else ⟨0, by omega⟩

/-- Evaluate a + b*s in F_16 = F_4[s]/(s^2 + s + w) at alpha in F_4. -/
def f16EvalS (x : F16) (alpha : F4) : F4 :=
  f4Add (f16Fst x) (f4Mul (f16Snd x) alpha)

/-- Lagrange interpolation + reduction mod (s^2 + s + w) weights in F_16 for alpha in {0, 1, w, w+1}:
    y0 -> (3, 3), y1 -> (0, 3), yw -> (1, 2), ywp -> (3, 2). -/
def f16LagrangeWeight (alpha : F4) : F16 :=
  match alpha.1 with
  | 0 => f16OfF4 ⟨3, by omega⟩ ⟨3, by omega⟩
  | 1 => f16OfF4 ⟨0, by omega⟩ ⟨3, by omega⟩
  | 2 => f16OfF4 ⟨1, by omega⟩ ⟨2, by omega⟩
  | _ => f16OfF4 ⟨3, by omega⟩ ⟨2, by omega⟩

/-- The 24 binary linear functionals and output vectors for rank-24 F_16 triple multiplication. -/
def f16Phi (r : Fin 24) (x : F16) : F2 :=
  f4Phi ⟨r.1 % 6, Nat.mod_lt _ (by omega)⟩ (f16EvalS x ⟨r.1 / 6, by omega⟩)

def f16Psi (r : Fin 24) (x : F16) : F2 :=
  f4Psi ⟨r.1 % 6, Nat.mod_lt _ (by omega)⟩ (f16EvalS x ⟨r.1 / 6, by omega⟩)

def f16Chi (r : Fin 24) (x : F16) : F2 :=
  f4Chi ⟨r.1 % 6, Nat.mod_lt _ (by omega)⟩ (f16EvalS x ⟨r.1 / 6, by omega⟩)

def f16Out (r : Fin 24) : F16 :=
  f16Mul (f16OfF4 (f4Out ⟨r.1 % 6, Nat.mod_lt _ (by omega)⟩) ⟨0, by omega⟩)
         (f16LagrangeWeight ⟨r.1 / 6, by omega⟩)

theorem f16EvalS_add (x y : F16) (alpha : F4) :
    f16EvalS (f16Add x y) alpha = f4Add (f16EvalS x alpha) (f16EvalS y alpha) := by
  dsimp [f16EvalS, f16Add]
  rw [f16OfF4_fst, f16OfF4_snd, f4Add_mul, f4Add_assoc, f4Add_assoc]
  congr 1
  rw [← f4Add_assoc (f16Fst y), f4Add_comm (f16Fst y), f4Add_assoc]

theorem f16Phi_add (r : Fin 24) (x y : F16) :
    f16Phi r (f16Add x y) = FinField.add (f16Phi r x) (f16Phi r y) := by
  dsimp [f16Phi]; rw [f16EvalS_add, f4Phi_add]

theorem f16Psi_add (r : Fin 24) (x y : F16) :
    f16Psi r (f16Add x y) = FinField.add (f16Psi r x) (f16Psi r y) := by
  dsimp [f16Psi]; rw [f16EvalS_add, f4Psi_add]

theorem f16Chi_add (r : Fin 24) (x y : F16) :
    f16Chi r (f16Add x y) = FinField.add (f16Chi r x) (f16Chi r y) := by
  dsimp [f16Chi]; rw [f16EvalS_add, f4Chi_add]

private theorem f16OfF4_zero_add (a b : F4) :
    f16Add (f16OfF4 a ⟨0, by omega⟩) (f16OfF4 b ⟨0, by omega⟩) = f16OfF4 (f4Add a b) ⟨0, by omega⟩ := by
  apply f16_ext <;> simp only [f16Add, f16OfF4_fst, f16OfF4_snd]
  exact f4Add_zero_left _

private theorem f16OfF4_zero_mul (a : F4) (y : F16) :
    f16Mul (f16OfF4 a ⟨0, by omega⟩) y = f16OfF4 (f4Mul a (f16Fst y)) (f4Mul a (f16Snd y)) := by
  apply f16_ext <;> simp only [f16Mul, f16OfF4_fst, f16OfF4_snd]
  · rw [f4Mul_zero_left, f4Mul_zero_left, f4Add_comm, f4Add_zero_left]
  · rw [f4Mul_zero_left, f4Mul_zero_left, f4Add_comm _ ⟨0, by omega⟩, f4Add_zero_left,
        f4Add_comm, f4Add_zero_left]

private theorem f16ScaleF2_mul_right (b : F2) (a : F4) (w : F16) :
    f16ScaleF2 b (f16Mul (f16OfF4 a ⟨0, by omega⟩) w) =
    f16Mul (f16OfF4 (f4ScaleF2 b a) ⟨0, by omega⟩) w := by
  cases b
  · change (⟨0, by omega⟩ : F16) = f16Mul (f16OfF4 ⟨0, by omega⟩ ⟨0, by omega⟩) w
    rw [f16OfF4_zero_mul, f4Mul_zero_left, f4Mul_zero_left]; rfl
  · rfl

private theorem f16Lagrange_basis_0 :
    sumF 4 (fun a : F4 => f16LagrangeWeight a) = f16OfF4 ⟨1, by omega⟩ ⟨0, by omega⟩ := by decide

private theorem f16Lagrange_basis_1 :
    sumF 4 (fun a : F4 => f16Mul (f16OfF4 a ⟨0, by omega⟩) (f16LagrangeWeight a)) =
    f16OfF4 ⟨0, by omega⟩ ⟨1, by omega⟩ := by decide

private theorem f16Lagrange_basis_2 :
    sumF 4 (fun a : F4 => f16Mul (f16OfF4 (f4Mul a a) ⟨0, by omega⟩) (f16LagrangeWeight a)) =
    f16OfF4 ⟨2, by omega⟩ ⟨1, by omega⟩ := by decide

private theorem f16Lagrange_basis_3 :
    sumF 4 (fun a : F4 => f16Mul (f16OfF4 (f4Mul (f4Mul a a) a) ⟨0, by omega⟩) (f16LagrangeWeight a)) =
    f16OfF4 ⟨2, by omega⟩ ⟨3, by omega⟩ := by decide

private theorem f16Lagrange_poly3 (c0 c1 c2 c3 : F4) :
    sumF 4 (fun a : F4 =>
      f16Mul (f16OfF4 (f4Add (f4Add c0 (f4Mul c1 a))
                             (f4Add (f4Mul c2 (f4Mul a a)) (f4Mul c3 (f4Mul (f4Mul a a) a)))) ⟨0, by omega⟩)
             (f16LagrangeWeight a)) =
    f16OfF4 (f4Add c0 (f4Add (f4Mul c2 ⟨2, by omega⟩) (f4Mul c3 ⟨2, by omega⟩)))
            (f4Add c1 (f4Add c2 (f4Mul c3 ⟨3, by omega⟩))) := by
  have hterm : ∀ a : F4,
      f16Mul (f16OfF4 (f4Add (f4Add c0 (f4Mul c1 a))
                             (f4Add (f4Mul c2 (f4Mul a a)) (f4Mul c3 (f4Mul (f4Mul a a) a)))) ⟨0, by omega⟩)
             (f16LagrangeWeight a) =
      FinField.add
        (FinField.add (f16Mul (f16OfF4 c0 ⟨0, by omega⟩) (f16LagrangeWeight a))
                      (f16Mul (f16OfF4 c1 ⟨0, by omega⟩) (f16Mul (f16OfF4 a ⟨0, by omega⟩) (f16LagrangeWeight a))))
        (FinField.add (f16Mul (f16OfF4 c2 ⟨0, by omega⟩) (f16Mul (f16OfF4 (f4Mul a a) ⟨0, by omega⟩) (f16LagrangeWeight a)))
                      (f16Mul (f16OfF4 c3 ⟨0, by omega⟩) (f16Mul (f16OfF4 (f4Mul (f4Mul a a) a) ⟨0, by omega⟩) (f16LagrangeWeight a)))) := by
    intro a
    apply f16_ext <;>
      simp only [FinField.add, f16Add, f16OfF4_zero_mul, f16OfF4_fst, f16OfF4_snd,
                 f4Add_mul, f4Mul_assoc]
  rw [sumF_congr 4 hterm, sumF_add, sumF_add, sumF_add]
  have hmul : ∀ (c : F4) (f : F4 → F16),
      sumF 4 (fun a => f16Mul (f16OfF4 c ⟨0, by omega⟩) (f a)) =
      f16Mul (f16OfF4 c ⟨0, by omega⟩) (sumF 4 f) := fun c f => sumF_mul_left 4 (f16OfF4 c ⟨0, by omega⟩) f
  rw [hmul c0, hmul c1, hmul c2, hmul c3,
      f16Lagrange_basis_0, f16Lagrange_basis_1, f16Lagrange_basis_2, f16Lagrange_basis_3]
  apply f16_ext <;>
    simp only [FinField.add, f16Add, f16OfF4_zero_mul, f16OfF4_fst, f16OfF4_snd]
  · rw [f4Mul_comm c0 ⟨1, by omega⟩, f4Mul_one_left,
        f4Mul_comm c1 ⟨0, by omega⟩, f4Mul_zero_left,
        f4Add_comm c0 ⟨0, by omega⟩, f4Add_zero_left]
  · rw [f4Mul_comm c0 ⟨0, by omega⟩, f4Mul_zero_left,
        f4Mul_comm c1 ⟨1, by omega⟩, f4Mul_one_left,
        f4Mul_comm c2 ⟨1, by omega⟩, f4Mul_one_left,
        f4Add_zero_left]

private theorem f4_poly3_expand (u1 v1 u2 v2 u3 v3 a : F4) :
    let c0 := f4Mul (f4Mul u1 u2) u3
    let c1 := f4Add (f4Add (f4Mul (f4Mul u1 u2) v3) (f4Mul (f4Mul u1 v2) u3)) (f4Mul (f4Mul v1 u2) u3)
    let c2 := f4Add (f4Add (f4Mul (f4Mul u1 v2) v3) (f4Mul (f4Mul v1 u2) v3)) (f4Mul (f4Mul v1 v2) u3)
    let c3 := f4Mul (f4Mul v1 v2) v3
    f4Mul (f4Mul (f4Add u1 (f4Mul v1 a)) (f4Add u2 (f4Mul v2 a))) (f4Add u3 (f4Mul v3 a)) =
    f4Add (f4Add c0 (f4Mul c1 a))
          (f4Add (f4Mul c2 (f4Mul a a)) (f4Mul c3 (f4Mul (f4Mul a a) a))) := by
  dsimp only
  simp only [f4Mul_add, f4Add_mul, f4Mul_assoc]
  have hnorm1 : ∀ x y z : F4, f4Mul x (f4Mul y (f4Mul a z)) = f4Mul x (f4Mul y (f4Mul z a)) := fun x y z => by
    rw [f4Mul_comm a z]
  have hnorm2 : ∀ x y z : F4, f4Mul x (f4Mul a (f4Mul y z)) = f4Mul x (f4Mul y (f4Mul z a)) := fun x y z => by
    rw [f4Mul_comm a (f4Mul y z), f4Mul_assoc y z a]
  have hnorm3 : ∀ x y z : F4, f4Mul x (f4Mul a (f4Mul y (f4Mul z a))) = f4Mul x (f4Mul y (f4Mul z (f4Mul a a))) :=
    fun x y z => by
      rw [f4Mul_comm a (f4Mul y (f4Mul z a)), f4Mul_assoc y (f4Mul z a) a, f4Mul_assoc z a a]
  have hnorm4 : ∀ x y z : F4, f4Mul x (f4Mul y (f4Mul a (f4Mul z a))) = f4Mul x (f4Mul y (f4Mul z (f4Mul a a))) :=
    fun x y z => by
      rw [f4Mul_comm a (f4Mul z a), f4Mul_assoc z a a]
  have hnorm5 : ∀ x y z : F4, f4Mul x (f4Mul a (f4Mul y (f4Mul a z))) = f4Mul x (f4Mul y (f4Mul z (f4Mul a a))) :=
    fun x y z => by
      rw [f4Mul_comm a z, hnorm3]
  have hnorm6 : ∀ x y z : F4,
      f4Mul x (f4Mul a (f4Mul y (f4Mul a (f4Mul z a)))) = f4Mul x (f4Mul y (f4Mul z (f4Mul a (f4Mul a a)))) :=
    fun x y z => by
      rw [f4Mul_comm a (f4Mul z a), f4Mul_assoc z a a,
          f4Mul_comm a (f4Mul y (f4Mul z (f4Mul a a))),
          f4Mul_assoc y (f4Mul z (f4Mul a a)) a, f4Mul_assoc z (f4Mul a a) a, f4Mul_assoc a a a]
  rw [hnorm1 u1 v2 u3, hnorm4 u1 v2 v3, hnorm2 v1 u2 u3, hnorm3 v1 u2 v3, hnorm5 v1 v2 u3, hnorm6 v1 v2 v3]
  let t0 := f4Mul u1 (f4Mul u2 u3)
  let t1 := f4Mul u1 (f4Mul u2 (f4Mul v3 a))
  let t2 := f4Mul u1 (f4Mul v2 (f4Mul u3 a))
  let t3 := f4Mul v1 (f4Mul u2 (f4Mul u3 a))
  let t4 := f4Mul u1 (f4Mul v2 (f4Mul v3 (f4Mul a a)))
  let t5 := f4Mul v1 (f4Mul u2 (f4Mul v3 (f4Mul a a)))
  let t6 := f4Mul v1 (f4Mul v2 (f4Mul u3 (f4Mul a a)))
  let t7 := f4Mul v1 (f4Mul v2 (f4Mul v3 (f4Mul a (f4Mul a a))))
  change f4Add (f4Add (f4Add t0 t3) (f4Add t2 t6)) (f4Add (f4Add t1 t5) (f4Add t4 t7)) =
         f4Add (f4Add t0 (f4Add (f4Add t1 t2) t3)) (f4Add (f4Add (f4Add t4 t5) t6) t7)
  have hrearr : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : F4,
      f4Add (f4Add (f4Add x0 x3) (f4Add x2 x6)) (f4Add (f4Add x1 x5) (f4Add x4 x7)) =
      f4Add (f4Add x0 (f4Add (f4Add x1 x2) x3)) (f4Add (f4Add (f4Add x4 x5) x6) x7) := by
    intro x0 x1 x2 x3 x4 x5 x6 x7
    have hlc : ∀ p q r : F4, f4Add p (f4Add q r) = f4Add q (f4Add p r) := fun p q r => by
      rw [← f4Add_assoc, f4Add_comm p q, f4Add_assoc]
    simp only [f4Add_assoc]
    congr 1
    rw [hlc x3 x2, hlc x3 x6, hlc x3 x1, hlc x6 x1, hlc x2 x1]
    congr 1; congr 1
    rw [hlc x6 x3]
    congr 1
    rw [hlc x6 x5, hlc x6 x4, hlc x5 x4]
  exact hrearr t0 t1 t2 t3 t4 t5 t6 t7

private theorem f16_triple_poly3 (u1 v1 u2 v2 u3 v3 : F4) :
    let c0 := f4Mul (f4Mul u1 u2) u3
    let c1 := f4Add (f4Add (f4Mul (f4Mul u1 u2) v3) (f4Mul (f4Mul u1 v2) u3)) (f4Mul (f4Mul v1 u2) u3)
    let c2 := f4Add (f4Add (f4Mul (f4Mul u1 v2) v3) (f4Mul (f4Mul v1 u2) v3)) (f4Mul (f4Mul v1 v2) u3)
    let c3 := f4Mul (f4Mul v1 v2) v3
    f16Mul (f16Mul (f16OfF4 u1 v1) (f16OfF4 u2 v2)) (f16OfF4 u3 v3) =
    f16OfF4 (f4Add c0 (f4Add (f4Mul c2 ⟨2, by omega⟩) (f4Mul c3 ⟨2, by omega⟩)))
            (f4Add c1 (f4Add c2 (f4Mul c3 ⟨3, by omega⟩))) := by
  dsimp only
  apply f16_ext <;>
    simp only [f16Mul, f16OfF4_fst, f16OfF4_snd, f4Add_mul, f4Mul_assoc]
  · have hnormw : ∀ x y z : F4, f4Mul x (f4Mul y (f4Mul ⟨2, by omega⟩ z)) = f4Mul x (f4Mul y (f4Mul z ⟨2, by omega⟩)) :=
      fun x y z => by rw [f4Mul_comm ⟨2, by omega⟩ z]
    rw [hnormw v1 v2 u3]
    let t0 := f4Mul u1 (f4Mul u2 u3)
    let t4 := f4Mul u1 (f4Mul v2 (f4Mul v3 ⟨2, by omega⟩))
    let t5 := f4Mul v1 (f4Mul u2 (f4Mul v3 ⟨2, by omega⟩))
    let t6 := f4Mul v1 (f4Mul v2 (f4Mul u3 ⟨2, by omega⟩))
    let t7 := f4Mul v1 (f4Mul v2 (f4Mul v3 ⟨2, by omega⟩))
    change f4Add (f4Add t0 t6) (f4Add (f4Add t4 t5) t7) =
           f4Add t0 (f4Add (f4Add (f4Add t4 t5) t6) t7)
    have hlc : ∀ p q r : F4, f4Add p (f4Add q r) = f4Add q (f4Add p r) := fun p q r => by
      rw [← f4Add_assoc, f4Add_comm p q, f4Add_assoc]
    simp only [f4Add_assoc]
    congr 1; rw [hlc t6 t4, hlc t6 t5]
  · have hnormw : ∀ x y z : F4, f4Mul x (f4Mul y (f4Mul ⟨2, by omega⟩ z)) = f4Mul x (f4Mul y (f4Mul z ⟨2, by omega⟩)) :=
      fun x y z => by rw [f4Mul_comm ⟨2, by omega⟩ z]
    have h3eq : ∀ z : F4, f4Mul z ⟨3, by omega⟩ = f4Add (f4Mul z ⟨2, by omega⟩) z := by decide
    rw [hnormw v1 v2 v3, h3eq v3, f4Mul_add v2, f4Mul_add v1]
    let s1 := f4Mul u1 (f4Mul u2 v3)
    let s2 := f4Mul u1 (f4Mul v2 u3)
    let s3 := f4Mul v1 (f4Mul u2 u3)
    let s4 := f4Mul u1 (f4Mul v2 v3)
    let s5 := f4Mul v1 (f4Mul u2 v3)
    let s6 := f4Mul v1 (f4Mul v2 u3)
    let s7w := f4Mul v1 (f4Mul v2 (f4Mul v3 ⟨2, by omega⟩))
    let s7 := f4Mul v1 (f4Mul v2 v3)
    change f4Add (f4Add (f4Add s1 s7w) (f4Add (f4Add s2 s3) s6)) (f4Add (f4Add s4 s5) s7) =
           f4Add (f4Add (f4Add s1 s2) s3) (f4Add (f4Add (f4Add s4 s5) s6) (f4Add s7w s7))
    have hlc : ∀ p q r : F4, f4Add p (f4Add q r) = f4Add q (f4Add p r) := fun p q r => by
      rw [← f4Add_assoc, f4Add_comm p q, f4Add_assoc]
    simp only [f4Add_assoc]
    congr 1
    rw [hlc s7w s2, hlc s7w s3, hlc s7w s6, hlc s7w s4, hlc s7w s5,
        hlc s6 s4, hlc s6 s5]

/-- Exact rank-24 binary triple-multiplication identity on ALL x, y, z in F_16 (algebraic proof,
    pure kernel, strictly [propext, Quot.sound]). -/
theorem f16Triple_rank24_exact (x y z : F16) :
    sumF 24 (fun r => f16ScaleF2 (FinField.mul (FinField.mul (f16Phi r x) (f16Psi r y)) (f16Chi r z)) (f16Out r)) =
    f16Mul (f16Mul x y) z := by
  rw [sumF_mul_split (F := F16) 4 6]
  have hinner : ∀ alpha : F4,
      sumF 6 (fun j =>
        f16ScaleF2
          (FinField.mul (FinField.mul (f16Phi ⟨alpha.1 * 6 + j.1, by omega⟩ x)
                                      (f16Psi ⟨alpha.1 * 6 + j.1, by omega⟩ y))
                        (f16Chi ⟨alpha.1 * 6 + j.1, by omega⟩ z))
          (f16Out ⟨alpha.1 * 6 + j.1, by omega⟩)) =
      f16Mul (f16OfF4 (f4Mul (f4Mul (f16EvalS x alpha) (f16EvalS y alpha)) (f16EvalS z alpha)) ⟨0, by omega⟩)
             (f16LagrangeWeight alpha) := by
    intro alpha
    have hmod : ∀ j : Fin 6, (alpha.1 * 6 + j.1) % 6 = j.1 := fun j => by omega
    have hdiv : ∀ j : Fin 6, (alpha.1 * 6 + j.1) / 6 = alpha.1 := fun j => by omega
    have hterm : ∀ j : Fin 6,
        f16ScaleF2
          (FinField.mul (FinField.mul (f16Phi ⟨alpha.1 * 6 + j.1, by omega⟩ x)
                                      (f16Psi ⟨alpha.1 * 6 + j.1, by omega⟩ y))
                        (f16Chi ⟨alpha.1 * 6 + j.1, by omega⟩ z))
          (f16Out ⟨alpha.1 * 6 + j.1, by omega⟩) =
        FinField.mul
          (f16OfF4 (f4ScaleF2 (FinField.mul (FinField.mul (f4Phi j (f16EvalS x alpha))
                                                          (f4Psi j (f16EvalS y alpha)))
                                            (f4Chi j (f16EvalS z alpha))) (f4Out j)) ⟨0, by omega⟩)
          (f16LagrangeWeight alpha) := by
      intro j
      dsimp [f16Phi, f16Psi, f16Chi, f16Out]
      have hj : (⟨(alpha.1 * 6 + j.1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = j := Fin.ext (hmod j)
      have ha : (⟨(alpha.1 * 6 + j.1) / 6, by omega⟩ : F4) = alpha := Fin.ext (hdiv j)
      rw [hj, ha]
      exact f16ScaleF2_mul_right _ (f4Out j) (f16LagrangeWeight alpha)
    rw [sumF_congr 6 hterm, sumF_mul_right]
    have hsumOf : ∀ (k : Nat) (f : Fin k → F4),
        sumF k (fun i => f16OfF4 (f i) ⟨0, by omega⟩) = f16OfF4 (sumF k f) ⟨0, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro f
          change FinField.add (sumF k (fun i => f16OfF4 (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ⟨0, by omega⟩))
                              (f16OfF4 (f ⟨k, Nat.lt_succ_self k⟩) ⟨0, by omega⟩) =
                 f16OfF4 (FinField.add (sumF k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
                                       (f ⟨k, Nat.lt_succ_self k⟩)) ⟨0, by omega⟩
          rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
          exact f16OfF4_zero_add _ _
    rw [hsumOf 6, f4Triple_rank6_exact]; rfl
  rw [sumF_congr 4 hinner]
  have hpoly : ∀ alpha : F4,
      f4Mul (f4Mul (f16EvalS x alpha) (f16EvalS y alpha)) (f16EvalS z alpha) =
      f4Add (f4Add (f4Mul (f4Mul (f16Fst x) (f16Fst y)) (f16Fst z))
                   (f4Mul (f4Add (f4Add (f4Mul (f4Mul (f16Fst x) (f16Fst y)) (f16Snd z))
                                        (f4Mul (f4Mul (f16Fst x) (f16Snd y)) (f16Fst z)))
                                 (f4Mul (f4Mul (f16Snd x) (f16Fst y)) (f16Fst z))) alpha))
            (f4Add (f4Mul (f4Add (f4Add (f4Mul (f4Mul (f16Fst x) (f16Snd y)) (f16Snd z))
                                        (f4Mul (f4Mul (f16Snd x) (f16Fst y)) (f16Snd z)))
                                 (f4Mul (f4Mul (f16Snd x) (f16Snd y)) (f16Fst z))) (f4Mul alpha alpha))
                   (f4Mul (f4Mul (f4Mul (f16Snd x) (f16Snd y)) (f16Snd z)) (f4Mul (f4Mul alpha alpha) alpha))) :=
    fun alpha => f4_poly3_expand (f16Fst x) (f16Snd x) (f16Fst y) (f16Snd y) (f16Fst z) (f16Snd z) alpha
  rw [sumF_congr 4 (fun a => congrArg (fun u => f16Mul (f16OfF4 u ⟨0, by omega⟩) (f16LagrangeWeight a)) (hpoly a))]
  rw [f16Lagrange_poly3, ← f16_triple_poly3, f16_eta x, f16_eta y, f16_eta z]

/-! ### 2. Scalar Extension & Coordinate-Restriction Partition-Rank Descent (pr_{F_2} <= 4 * pr_{F_16}) -/

def f16Basis (i : Fin 4) : F16 :=
  match i.1 with
  | 0 => ⟨1, by omega⟩
  | 1 => ⟨2, by omega⟩
  | 2 => ⟨4, by omega⟩
  | _ => ⟨8, by omega⟩

def f16Coord (i : Fin 4) (x : F16) : F2 :=
  ((x.1 / (2 ^ i.1)) % 2) == 1

theorem f16Coord0_f2ToF16 (b : F2) : f16Coord ⟨0, by omega⟩ (f2ToF16 b) = b := by
  cases b <;> rfl

theorem f16Coord_add : ∀ (i : Fin 4) (x y : F16),
    f16Coord i (f16Add x y) = FinField.add (f16Coord i x) (f16Coord i y) := by decide

/-- Exact coordinate-restriction decomposition for f16Coord 0 of any product in F_16 (256 cases, decide). -/
theorem f16Coord0_mul_decomp : ∀ (a b : F16),
    f16Coord ⟨0, by omega⟩ (f16Mul a b) =
    sumF 4 (fun r => FinField.mul (f16Coord r a) (f16Coord ⟨0, by omega⟩ (f16Mul (f16Basis r) b))) := by
  decide

/-- Scalar extension of a binary 4-tensor T to F_16. -/
def extF2ToF16 {nx ny nz nw : Nat} (T : Tensor4 F2 nx ny nz nw) : Tensor4 F16 nx ny nz nw :=
  fun i j k l => f2ToF16 (T i j k l)

/-- Explicit 4-term binary descent of a single F_16 partition-rank-1 term via lambda = f16Coord 0. -/
def descendPR4Term {nx ny nz nw : Nat} : PR4Term F16 nx ny nz nw → List (PR4Term F2 nx ny nz nw)
  | .sliceX u C =>
      (List.finRange 4).map (fun r =>
        PR4Term.sliceX (fun i => f16Coord r (u i))
                       (fun j k l => f16Coord ⟨0, by omega⟩ (f16Mul (f16Basis r) (C j k l))))
  | .sliceY u C =>
      (List.finRange 4).map (fun r =>
        PR4Term.sliceY (fun j => f16Coord r (u j))
                       (fun i k l => f16Coord ⟨0, by omega⟩ (f16Mul (f16Basis r) (C i k l))))
  | .sliceZ u C =>
      (List.finRange 4).map (fun r =>
        PR4Term.sliceZ (fun k => f16Coord r (u k))
                       (fun i j l => f16Coord ⟨0, by omega⟩ (f16Mul (f16Basis r) (C i j l))))
  | .sliceW u C =>
      (List.finRange 4).map (fun r =>
        PR4Term.sliceW (fun l => f16Coord r (u l))
                       (fun i j k => f16Coord ⟨0, by omega⟩ (f16Mul (f16Basis r) (C i j k))))
  | .pair12 A B =>
      (List.finRange 4).map (fun r =>
        PR4Term.pair12 (fun i j => f16Coord r (A i j))
                       (fun k l => f16Coord ⟨0, by omega⟩ (f16Mul (f16Basis r) (B k l))))
  | .pair13 A B =>
      (List.finRange 4).map (fun r =>
        PR4Term.pair13 (fun i k => f16Coord r (A i k))
                       (fun j l => f16Coord ⟨0, by omega⟩ (f16Mul (f16Basis r) (B j l))))
  | .pair14 A B =>
      (List.finRange 4).map (fun r =>
        PR4Term.pair14 (fun i l => f16Coord r (A i l))
                       (fun j k => f16Coord ⟨0, by omega⟩ (f16Mul (f16Basis r) (B j k))))

def descendPR4List {nx ny nz nw : Nat} : List (PR4Term F16 nx ny nz nw) → List (PR4Term F2 nx ny nz nw)
  | [] => []
  | t :: ts => descendPR4Term t ++ descendPR4List ts

theorem descendPR4Term_length {nx ny nz nw : Nat} (t : PR4Term F16 nx ny nz nw) :
    (descendPR4Term t).length = 4 := by
  cases t <;> rfl

theorem descendPR4List_length {nx ny nz nw : Nat} :
    ∀ ts : List (PR4Term F16 nx ny nz nw), (descendPR4List ts).length = 4 * ts.length
  | [] => rfl
  | t :: ts => by
      dsimp [descendPR4List, List.length]
      rw [List.length_append, descendPR4Term_length, descendPR4List_length ts]
      omega

private theorem sumPR4Terms_map_fin4 {nx ny nz nw : Nat} (f : Fin 4 → PR4Term F2 nx ny nz nw)
    (i : Fin nx) (j : Fin ny) (k : Fin nz) (l : Fin nw) :
    sumPR4Terms ((List.finRange 4).map f) i j k l =
    sumF 4 (fun r => evalPR4Term (f r) i j k l) := by
  have h4 : List.finRange 4 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := rfl
  rw [h4]
  dsimp [List.map, sumPR4Terms, sumF, t4Add, t4Zero]
  rw [FinField.zero_add, FinField.add_zero, FinField.add_assoc, FinField.add_assoc]

theorem descendPR4Term_sound {nx ny nz nw : Nat} (t : PR4Term F16 nx ny nz nw)
    (i : Fin nx) (j : Fin ny) (k : Fin nz) (l : Fin nw) :
    sumPR4Terms (descendPR4Term t) i j k l = f16Coord ⟨0, by omega⟩ (evalPR4Term t i j k l) := by
  cases t <;>
    (dsimp [descendPR4Term, evalPR4Term];
     rw [sumPR4Terms_map_fin4];
     exact (f16Coord0_mul_decomp _ _).symm)

theorem descendPR4List_sound {nx ny nz nw : Nat} :
    ∀ (ts : List (PR4Term F16 nx ny nz nw)) (i : Fin nx) (j : Fin ny) (k : Fin nz) (l : Fin nw),
    sumPR4Terms (descendPR4List ts) i j k l = f16Coord ⟨0, by omega⟩ (sumPR4Terms ts i j k l)
  | [], _, _, _, _ => by dsimp [descendPR4List, sumPR4Terms, t4Zero]; rfl
  | t :: ts, i, j, k, l => by
      dsimp [descendPR4List, sumPR4Terms, t4Add]
      rw [sumPR4Terms_append]
      dsimp [t4Add]
      rw [descendPR4Term_sound, descendPR4List_sound ts]
      exact (f16Coord_add ⟨0, by omega⟩ (evalPR4Term t i j k l) (sumPR4Terms ts i j k l)).symm

/-- Coordinate-Restriction Partition-Rank Descent (Claim 3):
    pr_{F_2}(T) <= 4 * pr_{F_16}(T_K). -/
theorem pr4_descent_f16_to_f2 {nx ny nz nw r : Nat} {T : Tensor4 F2 nx ny nz nw}
    (h : HasPR4 (extF2ToF16 T) r) :
    HasPR4 T (4 * r) := by
  rcases h with ⟨ts, hlen, heq⟩
  refine ⟨descendPR4List ts, ?_, ?_⟩
  · rw [descendPR4List_length]; omega
  · funext i j k l
    rw [descendPR4List_sound, heq]
    exact f16Coord0_f2ToF16 (T i j k l)

/-! ### 3. Pullback Monotonicity, Direct-Sum Multiplicativity, & Analytic-Rank Extension Bound -/

section PullbackDirectSum

variable {F : Type} [FinField F]

/-- Linear pullbacks on each of the 4 tensor slots. -/
def pullbackX {nx nu ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) (A : FMat F nx nu) :
    Tensor4 F nu ny nz nw :=
  fun u j k l => sumF nx (fun i => FinField.mul (A i u) (T i j k l))

def pullbackY {nx ny nv nz nw : Nat} (T : Tensor4 F nx ny nz nw) (B : FMat F ny nv) :
    Tensor4 F nx nv nz nw :=
  fun i v k l => sumF ny (fun j => FinField.mul (B j v) (T i j k l))

def pullbackZ {nx ny nz nw' nw : Nat} (T : Tensor4 F nx ny nz nw) (C : FMat F nz nw') :
    Tensor4 F nx ny nw' nw :=
  fun i j w' l => sumF nz (fun k => FinField.mul (C k w') (T i j k l))

def pullbackW {nx ny nz nw ns : Nat} (T : Tensor4 F nx ny nz nw) (D : FMat F nw ns) :
    Tensor4 F nx ny nz ns :=
  fun i j k s => sumF nw (fun l => FinField.mul (D l s) (T i j k l))

private theorem xSliceMat_pullbackX {nx nu ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) (A : FMat F nx nu)
    (y : FVec F ny) (z : FVec F nz) :
    xSliceMat (pullbackX T A) y z = matMul (xSliceMat T y z) A := by
  funext l u; dsimp [xSliceMat, pullbackX, matMul]
  have h1 : ∀ j : Fin ny,
      sumF nz (fun k => FinField.mul (FinField.mul (y j) (z k)) (sumF nx (fun i => FinField.mul (A i u) (T i j k l)))) =
      sumF nx (fun i => sumF nz (fun k => FinField.mul (FinField.mul (FinField.mul (y j) (z k)) (T i j k l)) (A i u))) := by
    intro j
    have h2 : ∀ k : Fin nz,
        FinField.mul (FinField.mul (y j) (z k)) (sumF nx (fun i => FinField.mul (A i u) (T i j k l))) =
        sumF nx (fun i => FinField.mul (FinField.mul (FinField.mul (y j) (z k)) (T i j k l)) (A i u)) := by
      intro k; rw [← sumF_mul_left]
      exact sumF_congr nx (fun i => by rw [FinField.mul_comm (A i u) (T i j k l), ← FinField.mul_assoc])
    rw [sumF_congr nz h2, sumF_swap nz nx]
  rw [sumF_congr ny h1, sumF_swap ny nx]
  refine sumF_congr nx (fun i => ?_)
  rw [← sumF_mul_right]
  refine sumF_congr ny (fun j => ?_)
  exact sumF_mul_right nz _ (A i u)

private theorem ySliceMat_pullbackY {nx ny nv nz nw : Nat} (T : Tensor4 F nx ny nz nw) (B : FMat F ny nv)
    (x : FVec F nx) (z : FVec F nz) :
    ySliceMat (pullbackY T B) x z = matMul (ySliceMat T x z) B := by
  funext l v; dsimp [ySliceMat, pullbackY, matMul]
  have h1 : ∀ i : Fin nx,
      sumF nz (fun k => FinField.mul (FinField.mul (x i) (z k)) (sumF ny (fun j => FinField.mul (B j v) (T i j k l)))) =
      sumF ny (fun j => sumF nz (fun k => FinField.mul (FinField.mul (FinField.mul (x i) (z k)) (T i j k l)) (B j v))) := by
    intro i
    have h2 : ∀ k : Fin nz,
        FinField.mul (FinField.mul (x i) (z k)) (sumF ny (fun j => FinField.mul (B j v) (T i j k l))) =
        sumF ny (fun j => FinField.mul (FinField.mul (FinField.mul (x i) (z k)) (T i j k l)) (B j v)) := by
      intro k; rw [← sumF_mul_left]
      exact sumF_congr ny (fun j => by rw [FinField.mul_comm (B j v) (T i j k l), ← FinField.mul_assoc])
    rw [sumF_congr nz h2, sumF_swap nz ny]
  rw [sumF_congr nx h1, sumF_swap nx ny]
  refine sumF_congr ny (fun j => ?_)
  rw [← sumF_mul_right]
  refine sumF_congr nx (fun i => ?_)
  exact sumF_mul_right nz _ (B j v)

private theorem matSliceT4_pullbackZ {nx ny nz nw' nw : Nat} (T : Tensor4 F nx ny nz nw) (C : FMat F nz nw')
    (x : FVec F nx) (y : FVec F ny) :
    matSliceT4 (pullbackZ T C) x y = matMul (matSliceT4 T x y) C := by
  funext l w'; dsimp [matSliceT4, pullbackZ, matMul]
  have h1 : ∀ i : Fin nx,
      sumF ny (fun j => FinField.mul (FinField.mul (x i) (y j)) (sumF nz (fun k => FinField.mul (C k w') (T i j k l)))) =
      sumF nz (fun k => sumF ny (fun j => FinField.mul (FinField.mul (FinField.mul (x i) (y j)) (T i j k l)) (C k w'))) := by
    intro i
    have h2 : ∀ j : Fin ny,
        FinField.mul (FinField.mul (x i) (y j)) (sumF nz (fun k => FinField.mul (C k w') (T i j k l))) =
        sumF nz (fun k => FinField.mul (FinField.mul (FinField.mul (x i) (y j)) (T i j k l)) (C k w')) := by
      intro j; rw [← sumF_mul_left]
      exact sumF_congr nz (fun k => by rw [FinField.mul_comm (C k w') (T i j k l), ← FinField.mul_assoc])
    rw [sumF_congr ny h2, sumF_swap ny nz]
  rw [sumF_congr nx h1, sumF_swap nx nz]
  refine sumF_congr nz (fun k => ?_)
  rw [← sumF_mul_right]
  refine sumF_congr nx (fun i => ?_)
  exact sumF_mul_right ny _ (C k w')

private theorem matSliceT4_pullbackW {nx ny nz nw ns : Nat} (T : Tensor4 F nx ny nz nw) (D : FMat F nw ns)
    (x : FVec F nx) (y : FVec F ny) :
    matSliceT4 (pullbackW T D) x y = matMul (matTrans D) (matSliceT4 T x y) := by
  funext s k; dsimp [matSliceT4, pullbackW, matMul, matTrans]
  have h1 : ∀ i : Fin nx,
      sumF ny (fun j => FinField.mul (FinField.mul (x i) (y j)) (sumF nw (fun l => FinField.mul (D l s) (T i j k l)))) =
      sumF nw (fun l => sumF ny (fun j => FinField.mul (D l s) (FinField.mul (FinField.mul (x i) (y j)) (T i j k l)))) := by
    intro i
    have h2 : ∀ j : Fin ny,
        FinField.mul (FinField.mul (x i) (y j)) (sumF nw (fun l => FinField.mul (D l s) (T i j k l))) =
        sumF nw (fun l => FinField.mul (D l s) (FinField.mul (FinField.mul (x i) (y j)) (T i j k l))) := by
      intro j; rw [← sumF_mul_left]
      exact sumF_congr nw (fun l => by rw [← FinField.mul_assoc, FinField.mul_comm (FinField.mul (x i) (y j)) (D l s), FinField.mul_assoc])
    rw [sumF_congr ny h2, sumF_swap ny nw]
  rw [sumF_congr nx h1, sumF_swap nx nw]
  refine sumF_congr nw (fun l => ?_)
  rw [← sumF_mul_left]
  refine sumF_congr nx (fun i => ?_)
  exact sumF_mul_left ny (D l s) _

theorem zeroCountT4_eq_xSlice_sum {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) :
    zeroCountT4 T = sumVec ny (fun y => sumVec nz (fun z =>
      (FinField.q F) ^ (nx - matRank (xSliceMat T y z)))) := by
  dsimp [zeroCountT4, countVec]
  rw [sumVec_swap nx ny]
  refine sumVec_congr ny (fun y => ?_)
  rw [sumVec_swap nx nz]
  refine sumVec_congr nz (fun z => ?_)
  have hc : ∀ x : FVec F nx,
      (if isZeroVec (matVecMul (matSliceT4 T x y) z) = true then 1 else 0) =
      (if isZeroVec (matVecMul (xSliceMat T y z) x) = true then 1 else 0) := by
    intro x; rw [matSlice_eq_xSlice]
  rw [sumVec_congr nx hc]
  exact countVec_kernel_eq_pow (xSliceMat T y z)

theorem zeroCountT4_eq_ySlice_sum {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) :
    zeroCountT4 T = sumVec nx (fun x => sumVec nz (fun z =>
      (FinField.q F) ^ (ny - matRank (ySliceMat T x z)))) := by
  dsimp [zeroCountT4, countVec]
  refine sumVec_congr nx (fun x => ?_)
  rw [sumVec_swap ny nz]
  refine sumVec_congr nz (fun z => ?_)
  have hc : ∀ y : FVec F ny,
      (if isZeroVec (matVecMul (matSliceT4 T x y) z) = true then 1 else 0) =
      (if isZeroVec (matVecMul (ySliceMat T x z) y) = true then 1 else 0) := by
    intro y; rw [matSlice_eq_ySlice]
  rw [sumVec_congr ny hc]
  exact countVec_kernel_eq_pow (ySliceMat T x z)

private theorem pow_nullity_pullback_le (q m n r1 r2 : Nat) (hq : 0 < q)
    (h1 : r1 ≤ n) (h2 : r2 ≤ m) (hle : r2 ≤ r1) :
    q ^ m * q ^ (n - r1) ≤ q ^ n * q ^ (m - r2) := by
  rw [← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right hq (by omega)

/-- Analytic-Rank Pullback Monotonicity in all 4 slots (pure cleared-denominator Nat!). -/
theorem zeroCountT4_pullbackX {nx nu ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) (A : FMat F nx nu) :
    (FinField.q F) ^ nu * zeroCountT4 T ≤ (FinField.q F) ^ nx * zeroCountT4 (pullbackX T A) := by
  rw [zeroCountT4_eq_xSlice_sum T, zeroCountT4_eq_xSlice_sum (pullbackX T A)]
  rw [← sumVec_mul_left, ← sumVec_mul_left]
  refine sumVec_le ny (fun y => ?_)
  rw [← sumVec_mul_left, ← sumVec_mul_left]
  refine sumVec_le nz (fun z => ?_)
  rw [xSliceMat_pullbackX]
  exact pow_nullity_pullback_le (FinField.q F) nu nx _ _ (FinField.q_pos (F := F))
    (matRank_le_cols _) (matRank_le_cols _) (matRank_mul_le_left _ _)

theorem zeroCountT4_pullbackY {nx ny nv nz nw : Nat} (T : Tensor4 F nx ny nz nw) (B : FMat F ny nv) :
    (FinField.q F) ^ nv * zeroCountT4 T ≤ (FinField.q F) ^ ny * zeroCountT4 (pullbackY T B) := by
  rw [zeroCountT4_eq_ySlice_sum T, zeroCountT4_eq_ySlice_sum (pullbackY T B)]
  rw [← sumVec_mul_left, ← sumVec_mul_left]
  refine sumVec_le nx (fun x => ?_)
  rw [← sumVec_mul_left, ← sumVec_mul_left]
  refine sumVec_le nz (fun z => ?_)
  rw [ySliceMat_pullbackY]
  exact pow_nullity_pullback_le (FinField.q F) nv ny _ _ (FinField.q_pos (F := F))
    (matRank_le_cols _) (matRank_le_cols _) (matRank_mul_le_left _ _)

theorem zeroCountT4_pullbackZ {nx ny nz nw' nw : Nat} (T : Tensor4 F nx ny nz nw) (C : FMat F nz nw') :
    (FinField.q F) ^ nw' * zeroCountT4 T ≤ (FinField.q F) ^ nz * zeroCountT4 (pullbackZ T C) := by
  rw [zeroCountT4_eq_sum_pow_nullity T, zeroCountT4_eq_sum_pow_nullity (pullbackZ T C)]
  rw [← sumVec_mul_left, ← sumVec_mul_left]
  refine sumVec_le nx (fun x => ?_)
  rw [← sumVec_mul_left, ← sumVec_mul_left]
  refine sumVec_le ny (fun y => ?_)
  rw [matSliceT4_pullbackZ]
  exact pow_nullity_pullback_le (FinField.q F) nw' nz _ _ (FinField.q_pos (F := F))
    (matRank_le_cols _) (matRank_le_cols _) (matRank_mul_le_left _ _)

theorem zeroCountT4_pullbackW {nx ny nz nw ns : Nat} (T : Tensor4 F nx ny nz nw) (D : FMat F nw ns) :
    zeroCountT4 T ≤ zeroCountT4 (pullbackW T D) := by
  rw [zeroCountT4_eq_sum_pow_nullity T, zeroCountT4_eq_sum_pow_nullity (pullbackW T D)]
  refine sumVec_le nx (fun x => sumVec_le ny (fun y => ?_))
  rw [matSliceT4_pullbackW]
  have hle : matRank (matMul (matTrans D) (matSliceT4 T x y)) ≤ matRank (matSliceT4 T x y) :=
    matRank_mul_le_right _ _
  exact Nat.pow_le_pow_right (FinField.q_pos (F := F)) (Nat.sub_le_sub_left hle nz)

/-- Combined 4-slot pullback monotonicity:
    q^(nu+nv+nw') * |Z(T)| <= q^(nx+ny+nz) * |Z(pullback4 T A B C D)|! -/
theorem zeroCountT4_pullback4 {nx ny nz nw nu nv nw' ns : Nat}
    (T : Tensor4 F nx ny nz nw)
    (A : FMat F nx nu) (B : FMat F ny nv) (C : FMat F nz nw') (D : FMat F nw ns) :
    (FinField.q F) ^ (nu + nv + nw') * zeroCountT4 T ≤
    (FinField.q F) ^ (nx + ny + nz) *
      zeroCountT4 (pullbackW (pullbackZ (pullbackY (pullbackX T A) B) C) D) := by
  have hX := zeroCountT4_pullbackX T A
  have hY := zeroCountT4_pullbackY (pullbackX T A) B
  have hZ := zeroCountT4_pullbackZ (pullbackY (pullbackX T A) B) C
  have hW := zeroCountT4_pullbackW (pullbackZ (pullbackY (pullbackX T A) B) C) D
  let q := FinField.q F
  have h1 : q ^ (nu + nv + nw') * zeroCountT4 T ≤
      q ^ (nx + nv + nw') * zeroCountT4 (pullbackX T A) := by
    have hl : q ^ (nu + nv + nw') * zeroCountT4 T = q ^ (nv + nw') * (q ^ nu * zeroCountT4 T) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]; simp [Nat.mul_assoc, Nat.mul_left_comm]
    have hr : q ^ (nx + nv + nw') * zeroCountT4 (pullbackX T A) =
        q ^ (nv + nw') * (q ^ nx * zeroCountT4 (pullbackX T A)) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]; simp [Nat.mul_assoc, Nat.mul_left_comm]
    rw [hl, hr]; exact Nat.mul_le_mul_left _ hX
  have h2 : q ^ (nx + nv + nw') * zeroCountT4 (pullbackX T A) ≤
      q ^ (nx + ny + nw') * zeroCountT4 (pullbackY (pullbackX T A) B) := by
    have hl : q ^ (nx + nv + nw') * zeroCountT4 (pullbackX T A) =
        q ^ (nx + nw') * (q ^ nv * zeroCountT4 (pullbackX T A)) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]; simp [Nat.mul_assoc, Nat.mul_left_comm]
    have hr : q ^ (nx + ny + nw') * zeroCountT4 (pullbackY (pullbackX T A) B) =
        q ^ (nx + nw') * (q ^ ny * zeroCountT4 (pullbackY (pullbackX T A) B)) := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_add]; simp [Nat.mul_assoc, Nat.mul_left_comm]
    rw [hl, hr]; exact Nat.mul_le_mul_left _ hY
  have h3 : q ^ (nx + ny + nw') * zeroCountT4 (pullbackY (pullbackX T A) B) ≤
      q ^ (nx + ny + nz) * zeroCountT4 (pullbackZ (pullbackY (pullbackX T A) B) C) := by
    rw [Nat.pow_add q (nx + ny) nw', Nat.pow_add q (nx + ny) nz, Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hZ
  have h4 : q ^ (nx + ny + nz) * zeroCountT4 (pullbackZ (pullbackY (pullbackX T A) B) C) ≤
      q ^ (nx + ny + nz) * zeroCountT4 (pullbackW (pullbackZ (pullbackY (pullbackX T A) B) C) D) :=
    Nat.mul_le_mul_left _ hW
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))

/-! #### Direct-Sum Construction & Exact Multiplicativity of zeroCountT4 -/

def appendVec {n1 n2 : Nat} (u : FVec F n1) (v : FVec F n2) : FVec F (n1 + n2) :=
  fun i => if h : i.1 < n1 then u ⟨i.1, h⟩ else v ⟨i.1 - n1, by omega⟩

theorem sumVec_cast {m k : Nat} (h : m = k) (f : FVec F m → Nat) :
    sumVec m f = sumVec k (fun v => f (fun i => v ⟨i.1, h ▸ i.2⟩)) := by
  subst h; rfl

theorem sumVec_add_dim (n1 : Nat) :
    ∀ (n2 : Nat) (f : FVec F (n1 + n2) → Nat),
    sumVec (n1 + n2) f = sumVec n1 (fun u => sumVec n2 (fun v => f (appendVec u v)))
  | 0, f => by
      dsimp [sumVec]
      refine sumVec_congr n1 (fun u => congrArg f ?_)
      funext i; dsimp [appendVec]; simp [i.2]
  | n2 + 1, f => by
      change sumFin (FinField.q F) (fun c => sumVec (n1 + n2) (fun w => f (snocVec w (FinField.elems c)))) =
             sumVec n1 (fun u => sumFin (FinField.q F) (fun c => sumVec n2 (fun v => f (appendVec u (snocVec v (FinField.elems c))))))
      have hstep : ∀ c : Fin (FinField.q F),
          sumVec (n1 + n2) (fun w => f (snocVec w (FinField.elems c))) =
          sumVec n1 (fun u => sumVec n2 (fun v => f (appendVec u (snocVec v (FinField.elems c))))) := by
        intro c
        rw [sumVec_add_dim n1 n2 (fun w => f (snocVec w (FinField.elems c)))]
        refine sumVec_congr n1 (fun u => sumVec_congr n2 (fun v => congrArg f ?_))
        funext i; dsimp [snocVec, appendVec]
        by_cases h1 : i.1 < n1
        · have hlt : i.1 < n1 + n2 := by omega
          simp [hlt, h1]
        · by_cases h2 : i.1 < n1 + n2
          · have hsub : i.1 - n1 < n2 := by omega
            simp [h2, h1, hsub]
          · have hsub : ¬ (i.1 - n1 < n2) := by omega
            simp [h2, h1, hsub]
      rw [sumFin_congr _ hstep]
      have hsf : ∀ (k : Nat) (g : Fin k → FVec F n1 → Nat),
          sumFin k (fun c => sumVec n1 (fun u => g c u)) =
          sumVec n1 (fun u => sumFin k (fun c => g c u)) := by
        intro k
        induction k with
        | zero => intro _; dsimp [sumFin]; rw [sumVec_const]; simp
        | succ k ihk =>
            intro g; dsimp [sumFin]
            rw [ihk (fun c => g ⟨c.1, Nat.lt_succ_of_lt c.2⟩), ← sumVec_add]
      exact hsf (FinField.q F) _

/-- Direct sum of two 4-tensors on (nx1+nx2, ny1+ny2, nz1+nz2, nw1+nw2). -/
def directSumT4 {nx1 ny1 nz1 nw1 nx2 ny2 nz2 nw2 : Nat}
    (S : Tensor4 F nx1 ny1 nz1 nw1) (T : Tensor4 F nx2 ny2 nz2 nw2) :
    Tensor4 F (nx1 + nx2) (ny1 + ny2) (nz1 + nz2) (nw1 + nw2) :=
  fun i j k l =>
    if hi : i.1 < nx1 then
      if hj : j.1 < ny1 then
        if hk : k.1 < nz1 then
          if hl : l.1 < nw1 then S ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨k.1, hk⟩ ⟨l.1, hl⟩
          else FinField.zero
        else FinField.zero
      else FinField.zero
    else
      if hj : j.1 < ny1 then FinField.zero
      else if hk : k.1 < nz1 then FinField.zero
      else if hl : l.1 < nw1 then FinField.zero
      else T ⟨i.1 - nx1, by omega⟩ ⟨j.1 - ny1, by omega⟩ ⟨k.1 - nz1, by omega⟩ ⟨l.1 - nw1, by omega⟩

theorem matVecMul_directSumT4 {nx1 ny1 nz1 nw1 nx2 ny2 nz2 nw2 : Nat}
    (S : Tensor4 F nx1 ny1 nz1 nw1) (T : Tensor4 F nx2 ny2 nz2 nw2)
    (x1 : FVec F nx1) (x2 : FVec F nx2)
    (y1 : FVec F ny1) (y2 : FVec F ny2)
    (z1 : FVec F nz1) (z2 : FVec F nz2) :
    matVecMul (matSliceT4 (directSumT4 S T) (appendVec x1 x2) (appendVec y1 y2)) (appendVec z1 z2) =
    appendVec (matVecMul (matSliceT4 S x1 y1) z1) (matVecMul (matSliceT4 T x2 y2) z2) := by
  funext l
  dsimp [matVecMul, matSliceT4, appendVec]
  by_cases hl : l.1 < nw1
  · simp only [hl, dite_true]
    rw [sumF_add_dim nz1 nz2]
    have hright0 : sumF nz2 (fun k2 => FinField.mul (sumF (nx1 + nx2) (fun i => sumF (ny1 + ny2) (fun j =>
        FinField.mul (FinField.mul (if h : i.1 < nx1 then x1 ⟨i.1, h⟩ else x2 ⟨i.1 - nx1, by omega⟩)
                                   (if h : j.1 < ny1 then y1 ⟨j.1, h⟩ else y2 ⟨j.1 - ny1, by omega⟩))
                     (directSumT4 S T i j ⟨nz1 + k2.1, by omega⟩ l))))
        (if h : nz1 + k2.1 < nz1 then z1 ⟨nz1 + k2.1, h⟩ else z2 ⟨nz1 + k2.1 - nz1, by omega⟩)) =
        FinField.zero := by
      have hz : ∀ (k2 : Fin nz2) (i : Fin (nx1 + nx2)) (j : Fin (ny1 + ny2)),
          directSumT4 S T i j ⟨nz1 + k2.1, by omega⟩ l = FinField.zero := by
        intro k2 i j; dsimp [directSumT4]
        have hknot : ¬ (nz1 + k2.1 < nz1) := by omega
        by_cases hi : i.1 < nx1 <;> by_cases hj : j.1 < ny1 <;> simp [hi, hj, hl, hknot]
      rw [sumF_congr nz2 (fun k2 => by
        rw [sumF_congr _ (fun i => by
          rw [sumF_congr _ (fun j => by rw [hz k2 i j, FinField.mul_zero]), sumF_zero]),
          sumF_zero, FinField.zero_mul]), sumF_zero]
    rw [hright0, FinField.add_zero]
    refine sumF_congr nz1 (fun k1 => ?_)
    simp only [k1.2, dite_true]
    congr 1
    rw [sumF_add_dim nx1 nx2]
    have hx2_0 : sumF nx2 (fun i2 => sumF (ny1 + ny2) (fun j =>
        FinField.mul (FinField.mul (if h : nx1 + i2.1 < nx1 then x1 ⟨nx1 + i2.1, h⟩ else x2 ⟨nx1 + i2.1 - nx1, by omega⟩)
                                   (if h : j.1 < ny1 then y1 ⟨j.1, h⟩ else y2 ⟨j.1 - ny1, by omega⟩))
                     (directSumT4 S T ⟨nx1 + i2.1, by omega⟩ j ⟨k1.1, by omega⟩ l))) = FinField.zero := by
      have hz : ∀ (i2 : Fin nx2) (j : Fin (ny1 + ny2)),
          directSumT4 S T ⟨nx1 + i2.1, by omega⟩ j ⟨k1.1, by omega⟩ l = FinField.zero := by
        intro i2 j; dsimp [directSumT4]
        have hinot : ¬ (nx1 + i2.1 < nx1) := by omega
        by_cases hj : j.1 < ny1 <;> simp [hinot, hj, k1.2]
      rw [sumF_congr nx2 (fun i2 => by
        rw [sumF_congr _ (fun j => by rw [hz i2 j, FinField.mul_zero]), sumF_zero]), sumF_zero]
    rw [hx2_0, FinField.add_zero]
    refine sumF_congr nx1 (fun i1 => ?_)
    rw [sumF_add_dim ny1 ny2]
    have hy2_0 : sumF ny2 (fun j2 =>
        FinField.mul (FinField.mul (if h : i1.1 < nx1 then x1 ⟨i1.1, h⟩ else x2 ⟨i1.1 - nx1, by omega⟩)
                                   (if h : ny1 + j2.1 < ny1 then y1 ⟨ny1 + j2.1, h⟩ else y2 ⟨ny1 + j2.1 - ny1, by omega⟩))
                     (directSumT4 S T ⟨i1.1, by omega⟩ ⟨ny1 + j2.1, by omega⟩ ⟨k1.1, by omega⟩ l)) = FinField.zero := by
      have hz : ∀ j2 : Fin ny2,
          directSumT4 S T ⟨i1.1, by omega⟩ ⟨ny1 + j2.1, by omega⟩ ⟨k1.1, by omega⟩ l = FinField.zero := by
        intro j2; dsimp [directSumT4]
        have hjnot : ¬ (ny1 + j2.1 < ny1) := by omega
        simp [i1.2, hjnot]
      rw [sumF_congr ny2 (fun j2 => by rw [hz j2, FinField.mul_zero]), sumF_zero]
    rw [hy2_0, FinField.add_zero]
    refine sumF_congr ny1 (fun j1 => ?_)
    dsimp [directSumT4]; simp [i1.2, j1.2, k1.2, hl]
  · simp only [hl, dite_false]
    rw [sumF_add_dim nz1 nz2]
    have hleft0 : sumF nz1 (fun k1 => FinField.mul (sumF (nx1 + nx2) (fun i => sumF (ny1 + ny2) (fun j =>
        FinField.mul (FinField.mul (if h : i.1 < nx1 then x1 ⟨i.1, h⟩ else x2 ⟨i.1 - nx1, by omega⟩)
                                   (if h : j.1 < ny1 then y1 ⟨j.1, h⟩ else y2 ⟨j.1 - ny1, by omega⟩))
                     (directSumT4 S T i j ⟨k1.1, by omega⟩ l))))
        (if h : k1.1 < nz1 then z1 ⟨k1.1, h⟩ else z2 ⟨k1.1 - nz1, by omega⟩)) =
        FinField.zero := by
      have hz : ∀ (k1 : Fin nz1) (i : Fin (nx1 + nx2)) (j : Fin (ny1 + ny2)),
          directSumT4 S T i j ⟨k1.1, by omega⟩ l = FinField.zero := by
        intro k1 i j; dsimp [directSumT4]
        by_cases hi : i.1 < nx1 <;> by_cases hj : j.1 < ny1 <;> simp [hi, hj, k1.2, hl]
      rw [sumF_congr nz1 (fun k1 => by
        rw [sumF_congr _ (fun i => by
          rw [sumF_congr _ (fun j => by rw [hz k1 i j, FinField.mul_zero]), sumF_zero]),
          sumF_zero, FinField.zero_mul]), sumF_zero]
    rw [hleft0, FinField.zero_add]
    refine sumF_congr nz2 (fun k2 => ?_)
    have hk_not : ¬ (nz1 + k2.1 < nz1) := by omega
    simp only [hk_not, dite_false]
    have hk2 : (⟨nz1 + k2.1 - nz1, by omega⟩ : Fin nz2) = k2 := Fin.ext (by dsimp; omega)
    rw [hk2]
    congr 1
    rw [sumF_add_dim nx1 nx2]
    have hx1_0 : sumF nx1 (fun i1 => sumF (ny1 + ny2) (fun j =>
        FinField.mul (FinField.mul (if h : i1.1 < nx1 then x1 ⟨i1.1, h⟩ else x2 ⟨i1.1 - nx1, by omega⟩)
                                   (if h : j.1 < ny1 then y1 ⟨j.1, h⟩ else y2 ⟨j.1 - ny1, by omega⟩))
                     (directSumT4 S T ⟨i1.1, by omega⟩ j ⟨nz1 + k2.1, by omega⟩ l))) = FinField.zero := by
      have hz : ∀ (i1 : Fin nx1) (j : Fin (ny1 + ny2)),
          directSumT4 S T ⟨i1.1, by omega⟩ j ⟨nz1 + k2.1, by omega⟩ l = FinField.zero := by
        intro i1 j; dsimp [directSumT4]
        by_cases hj : j.1 < ny1 <;> simp [i1.2, hj, hk_not]
      rw [sumF_congr nx1 (fun i1 => by
        rw [sumF_congr _ (fun j => by rw [hz i1 j, FinField.mul_zero]), sumF_zero]), sumF_zero]
    rw [hx1_0, FinField.zero_add]
    refine sumF_congr nx2 (fun i2 => ?_)
    rw [sumF_add_dim ny1 ny2]
    have hy1_0 : sumF ny1 (fun j1 =>
        FinField.mul (FinField.mul (if h : nx1 + i2.1 < nx1 then x1 ⟨nx1 + i2.1, h⟩ else x2 ⟨nx1 + i2.1 - nx1, by omega⟩)
                                   (if h : j1.1 < ny1 then y1 ⟨j1.1, h⟩ else y2 ⟨j1.1 - ny1, by omega⟩))
                     (directSumT4 S T ⟨nx1 + i2.1, by omega⟩ ⟨j1.1, by omega⟩ ⟨nz1 + k2.1, by omega⟩ l)) = FinField.zero := by
      have hz : ∀ j1 : Fin ny1,
          directSumT4 S T ⟨nx1 + i2.1, by omega⟩ ⟨j1.1, by omega⟩ ⟨nz1 + k2.1, by omega⟩ l = FinField.zero := by
        intro j1; dsimp [directSumT4]
        have hinot : ¬ (nx1 + i2.1 < nx1) := by omega
        simp [hinot, j1.2]
      rw [sumF_congr ny1 (fun j1 => by rw [hz j1, FinField.mul_zero]), sumF_zero]
    rw [hy1_0, FinField.zero_add]
    refine sumF_congr ny2 (fun j2 => ?_)
    have hi_not : ¬ (nx1 + i2.1 < nx1) := by omega
    have hj_not : ¬ (ny1 + j2.1 < ny1) := by omega
    dsimp [directSumT4]
    simp only [hi_not, hj_not, hk_not, hl, dite_false]
    have hi2 : (⟨nx1 + i2.1 - nx1, by omega⟩ : Fin nx2) = i2 := Fin.ext (by dsimp; omega)
    have hj2 : (⟨ny1 + j2.1 - ny1, by omega⟩ : Fin ny2) = j2 := Fin.ext (by dsimp; omega)
    rw [hi2, hj2, hk2]

private theorem isZeroVec_appendVec {n1 n2 : Nat} (u : FVec F n1) (v : FVec F n2) :
    isZeroVec (appendVec u v) = (isZeroVec u && isZeroVec v) := by
  by_cases hu : isZeroVec u = true
  · by_cases hv : isZeroVec v = true
    · rw [hu, hv]
      apply (isZeroVec_true_iff _).mpr
      funext i; dsimp [appendVec, vecZero]
      by_cases h1 : i.1 < n1
      · simp only [h1, dite_true]; exact congrFun ((isZeroVec_true_iff u).mp hu) ⟨i.1, h1⟩
      · simp only [h1, dite_false]; exact congrFun ((isZeroVec_true_iff v).mp hv) ⟨i.1 - n1, by omega⟩
    · have hvf : isZeroVec v = false := by cases hv' : isZeroVec v <;> simp_all
      rw [hu, hvf]
      cases ha : isZeroVec (appendVec u v)
      · rfl
      · exfalso
        have hall := (isZeroVec_true_iff _).mp ha
        have hvtrue : isZeroVec v = true := (isZeroVec_true_iff v).mpr (funext fun j => by
          have hj := congrFun hall ⟨n1 + j.1, by omega⟩
          dsimp [appendVec, vecZero] at hj
          have hnot : ¬ (n1 + j.1 < n1) := by omega
          simp only [hnot, dite_false] at hj
          have hsub : (⟨n1 + j.1 - n1, by omega⟩ : Fin n2) = j := Fin.ext (by dsimp; omega)
          rw [hsub] at hj; exact hj)
        rw [hvtrue] at hvf; cases hvf
  · have huf : isZeroVec u = false := by cases hu' : isZeroVec u <;> simp_all
    rw [huf]
    cases ha : isZeroVec (appendVec u v)
    · rfl
    · exfalso
      have hall := (isZeroVec_true_iff _).mp ha
      have hutrue : isZeroVec u = true := (isZeroVec_true_iff u).mpr (funext fun i => by
        have hi := congrFun hall ⟨i.1, by omega⟩
        dsimp [appendVec, vecZero] at hi; simp only [i.2, dite_true] at hi; exact hi)
      rw [hutrue] at huf; cases huf

/-- Exact Direct-Sum Multiplicativity of zeroCountT4: |Z(S ⊕ T)| = |Z(S)| * |Z(T)|! -/
theorem zeroCountT4_directSum {nx1 ny1 nz1 nw1 nx2 ny2 nz2 nw2 : Nat}
    (S : Tensor4 F nx1 ny1 nz1 nw1) (T : Tensor4 F nx2 ny2 nz2 nw2) :
    zeroCountT4 (directSumT4 S T) = zeroCountT4 S * zeroCountT4 T := by
  dsimp [zeroCountT4, countVec]
  rw [sumVec_add_dim nx1 nx2]
  have h1 : ∀ x1 : FVec F nx1,
      sumVec nx2 (fun x2 => sumVec (ny1 + ny2) (fun y => sumVec (nz1 + nz2) (fun z =>
        if isZeroVec (matVecMul (matSliceT4 (directSumT4 S T) (appendVec x1 x2) y) z) = true then 1 else 0))) =
      (sumVec ny1 (fun y1 => sumVec nz1 (fun z1 =>
        if isZeroVec (matVecMul (matSliceT4 S x1 y1) z1) = true then 1 else 0))) *
      (sumVec nx2 (fun x2 => sumVec ny2 (fun y2 => sumVec nz2 (fun z2 =>
        if isZeroVec (matVecMul (matSliceT4 T x2 y2) z2) = true then 1 else 0)))) := by
    intro x1
    have h2 : ∀ x2 : FVec F nx2,
        sumVec (ny1 + ny2) (fun y => sumVec (nz1 + nz2) (fun z =>
          if isZeroVec (matVecMul (matSliceT4 (directSumT4 S T) (appendVec x1 x2) y) z) = true then 1 else 0)) =
        (sumVec ny1 (fun y1 => sumVec nz1 (fun z1 =>
          if isZeroVec (matVecMul (matSliceT4 S x1 y1) z1) = true then 1 else 0))) *
        (sumVec ny2 (fun y2 => sumVec nz2 (fun z2 =>
          if isZeroVec (matVecMul (matSliceT4 T x2 y2) z2) = true then 1 else 0))) := by
      intro x2
      rw [sumVec_add_dim ny1 ny2]
      have h3 : ∀ y1 : FVec F ny1,
          sumVec ny2 (fun y2 => sumVec (nz1 + nz2) (fun z =>
            if isZeroVec (matVecMul (matSliceT4 (directSumT4 S T) (appendVec x1 x2) (appendVec y1 y2)) z) = true then 1 else 0)) =
          (sumVec nz1 (fun z1 => if isZeroVec (matVecMul (matSliceT4 S x1 y1) z1) = true then 1 else 0)) *
          (sumVec ny2 (fun y2 => sumVec nz2 (fun z2 =>
            if isZeroVec (matVecMul (matSliceT4 T x2 y2) z2) = true then 1 else 0))) := by
        intro y1
        have h4 : ∀ y2 : FVec F ny2,
            sumVec (nz1 + nz2) (fun z =>
              if isZeroVec (matVecMul (matSliceT4 (directSumT4 S T) (appendVec x1 x2) (appendVec y1 y2)) z) = true then 1 else 0) =
            (sumVec nz1 (fun z1 => if isZeroVec (matVecMul (matSliceT4 S x1 y1) z1) = true then 1 else 0)) *
            (sumVec nz2 (fun z2 => if isZeroVec (matVecMul (matSliceT4 T x2 y2) z2) = true then 1 else 0)) := by
          intro y2
          rw [sumVec_add_dim nz1 nz2]
          have h5 : ∀ z1 : FVec F nz1,
              sumVec nz2 (fun z2 =>
                if isZeroVec (matVecMul (matSliceT4 (directSumT4 S T) (appendVec x1 x2) (appendVec y1 y2)) (appendVec z1 z2)) = true
                then 1 else 0) =
              (if isZeroVec (matVecMul (matSliceT4 S x1 y1) z1) = true then 1 else 0) *
              (sumVec nz2 (fun z2 => if isZeroVec (matVecMul (matSliceT4 T x2 y2) z2) = true then 1 else 0)) := by
            intro z1
            have h6 : ∀ z2 : FVec F nz2,
                (if isZeroVec (matVecMul (matSliceT4 (directSumT4 S T) (appendVec x1 x2) (appendVec y1 y2)) (appendVec z1 z2)) = true
                 then 1 else 0) =
                (if isZeroVec (matVecMul (matSliceT4 S x1 y1) z1) = true then 1 else 0) *
                (if isZeroVec (matVecMul (matSliceT4 T x2 y2) z2) = true then 1 else 0) := by
              intro z2
              rw [matVecMul_directSumT4, isZeroVec_appendVec]
              cases isZeroVec (matVecMul (matSliceT4 S x1 y1) z1) <;>
                cases isZeroVec (matVecMul (matSliceT4 T x2 y2) z2) <;> rfl
            rw [sumVec_congr nz2 h6, sumVec_mul_left]
          rw [sumVec_congr nz1 h5]
          have hmr : ∀ (m : Nat) (f : FVec F m → Nat) (c : Nat),
              sumVec m (fun v => f v * c) = sumVec m f * c := by
            intro m f c
            rw [sumVec_congr m (fun v => Nat.mul_comm (f v) c), sumVec_mul_left, Nat.mul_comm]
          exact hmr nz1 _ _
        rw [sumVec_congr ny2 h4, sumVec_mul_left]
      rw [sumVec_congr ny1 h3]
      have hmr : ∀ (m : Nat) (f : FVec F m → Nat) (c : Nat),
          sumVec m (fun v => f v * c) = sumVec m f * c := by
        intro m f c
        rw [sumVec_congr m (fun v => Nat.mul_comm (f v) c), sumVec_mul_left, Nat.mul_comm]
      exact hmr ny1 _ _
    rw [sumVec_congr nx2 h2, sumVec_mul_left]
  rw [sumVec_congr nx1 h1]
  rw [sumVec_congr nx1 (fun x1 => Nat.mul_comm _ _), sumVec_mul_left, Nat.mul_comm]

/-- Reindexing zeroCountT4 across definitional/propositional dimension equalities. -/
private theorem zeroCountT4_cast {nx1 ny1 nz1 nw1 nx2 ny2 nz2 nw2 : Nat}
    (hx : nx1 = nx2) (hy : ny1 = ny2) (hz : nz1 = nz2) (hw : nw1 = nw2)
    (T : Tensor4 F nx1 ny1 nz1 nw1) :
    zeroCountT4 (fun (i : Fin nx2) (j : Fin ny2) (k : Fin nz2) (l : Fin nw2) =>
      T ⟨i.1, hx ▸ i.2⟩ ⟨j.1, hy ▸ j.2⟩ ⟨k.1, hz ▸ k.2⟩ ⟨l.1, hw ▸ l.2⟩) =
    zeroCountT4 T := by
  subst hx; subst hy; subst hz; subst hw; rfl

/-- k-fold iterated direct sum of T (explicit entry form on dimensions k*nx, k*ny, k*nz, k*nw). -/
def directSumPowT4 {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) (m : Nat) :
    Tensor4 F (m * nx) (m * ny) (m * nz) (m * nw) :=
  fun i j k l =>
    if i.1 / nx = j.1 / ny ∧ j.1 / ny = k.1 / nz ∧ k.1 / nz = l.1 / nw then
      T ⟨i.1 % nx, Nat.mod_lt _ (pos_of_lt_mul_left i.2)⟩
        ⟨j.1 % ny, Nat.mod_lt _ (pos_of_lt_mul_left j.2)⟩
        ⟨k.1 % nz, Nat.mod_lt _ (pos_of_lt_mul_left k.2)⟩
        ⟨l.1 % nw, Nat.mod_lt _ (pos_of_lt_mul_left l.2)⟩
    else FinField.zero

theorem zeroCountT4_directSumPow {nx ny nz nw : Nat} (T : Tensor4 F nx ny nz nw) :
    ∀ k : Nat, zeroCountT4 (directSumPowT4 T k) = (zeroCountT4 T) ^ k
  | 0 => by
      have hcast := zeroCountT4_cast (Nat.zero_mul nx) (Nat.zero_mul ny)
        (Nat.zero_mul nz) (Nat.zero_mul nw) (directSumPowT4 T 0)
      rw [← hcast]
      dsimp [zeroCountT4, countVec, sumVec]
      have hz : isZeroVec (matVecMul (matSliceT4
          (fun (i : Fin 0) (j : Fin 0) (k : Fin 0) (l : Fin 0) =>
            directSumPowT4 T 0 ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.zero_mul nx).symm⟩
              ⟨j.1, Nat.lt_of_lt_of_eq j.2 (Nat.zero_mul ny).symm⟩
              ⟨k.1, Nat.lt_of_lt_of_eq k.2 (Nat.zero_mul nz).symm⟩
              ⟨l.1, Nat.lt_of_lt_of_eq l.2 (Nat.zero_mul nw).symm⟩)
          (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)) (fun i => Fin.elim0 i)) = true :=
        (isZeroVec_true_iff _).mpr (funext fun i => Fin.elim0 i)
      simp [hz]
  | k + 1 => by
      have hcast := zeroCountT4_cast (Nat.succ_mul k nx) (Nat.succ_mul k ny)
        (Nat.succ_mul k nz) (Nat.succ_mul k nw) (directSumPowT4 T (k + 1))
      have heq : (fun (i : Fin (k * nx + nx)) (j : Fin (k * ny + ny)) (k' : Fin (k * nz + nz)) (l : Fin (k * nw + nw)) =>
          directSumPowT4 T (k + 1) ⟨i.1, Nat.lt_of_lt_of_eq i.2 (Nat.succ_mul k nx).symm⟩
            ⟨j.1, Nat.lt_of_lt_of_eq j.2 (Nat.succ_mul k ny).symm⟩
            ⟨k'.1, Nat.lt_of_lt_of_eq k'.2 (Nat.succ_mul k nz).symm⟩
            ⟨l.1, Nat.lt_of_lt_of_eq l.2 (Nat.succ_mul k nw).symm⟩) =
          directSumT4 (directSumPowT4 T k) T := by
        funext i j k' l
        have hi_lt := Nat.lt_of_lt_of_eq i.2 (Nat.succ_mul k nx).symm
        have hj_lt := Nat.lt_of_lt_of_eq j.2 (Nat.succ_mul k ny).symm
        have hk_lt := Nat.lt_of_lt_of_eq k'.2 (Nat.succ_mul k nz).symm
        have hl_lt := Nat.lt_of_lt_of_eq l.2 (Nat.succ_mul k nw).symm
        have hnx : 0 < nx := pos_of_lt_mul_left hi_lt
        have hny : 0 < ny := pos_of_lt_mul_left hj_lt
        have hnz : 0 < nz := pos_of_lt_mul_left hk_lt
        have hnw : 0 < nw := pos_of_lt_mul_left hl_lt
        dsimp [directSumPowT4, directSumT4]
        by_cases hi : i.1 < k * nx
        · have hqi : i.1 / nx < k := div_lt_of_lt_mul_left hi
          by_cases hj : j.1 < k * ny
          · have hqj : j.1 / ny < k := div_lt_of_lt_mul_left hj
            by_cases hk : k'.1 < k * nz
            · have hqk : k'.1 / nz < k := div_lt_of_lt_mul_left hk
              by_cases hl : l.1 < k * nw
              · simp only [hi, hj, hk, hl, dite_true]
              · have hql : k ≤ l.1 / nw := le_div_of_mul_le_left hnw (by omega)
                have hne : ¬ (i.1 / nx = j.1 / ny ∧ j.1 / ny = k'.1 / nz ∧ k'.1 / nz = l.1 / nw) :=
                  fun ⟨h1, h2, h3⟩ => by omega
                simp only [hi, hj, hk, hl, hne, dite_true, dite_false, ite_false]
            · have hqk : k ≤ k'.1 / nz := le_div_of_mul_le_left hnz (by omega)
              have hne : ¬ (i.1 / nx = j.1 / ny ∧ j.1 / ny = k'.1 / nz ∧ k'.1 / nz = l.1 / nw) :=
                fun ⟨h1, h2, h3⟩ => by omega
              simp only [hi, hj, hk, hne, dite_true, dite_false, ite_false]
          · have hqj : k ≤ j.1 / ny := le_div_of_mul_le_left hny (by omega)
            have hne : ¬ (i.1 / nx = j.1 / ny ∧ j.1 / ny = k'.1 / nz ∧ k'.1 / nz = l.1 / nw) :=
              fun ⟨h1, h2, h3⟩ => by omega
            simp only [hi, hj, hne, dite_true, dite_false, ite_false]
        · have hqi_ge : k ≤ i.1 / nx := le_div_of_mul_le_left hnx (by omega)
          have hqi_lt : i.1 / nx < k + 1 := div_lt_of_lt_mul_left hi_lt
          have hqi : i.1 / nx = k := by omega
          by_cases hj : j.1 < k * ny
          · have hqj : j.1 / ny < k := div_lt_of_lt_mul_left hj
            have hne : ¬ (i.1 / nx = j.1 / ny ∧ j.1 / ny = k'.1 / nz ∧ k'.1 / nz = l.1 / nw) :=
              fun ⟨h1, h2, h3⟩ => by omega
            simp only [hi, hj, hne, dite_true, dite_false, ite_false]
          · have hqj_ge : k ≤ j.1 / ny := le_div_of_mul_le_left hny (by omega)
            have hqj_lt : j.1 / ny < k + 1 := div_lt_of_lt_mul_left hj_lt
            have hqj : j.1 / ny = k := by omega
            by_cases hk : k'.1 < k * nz
            · have hqk : k'.1 / nz < k := div_lt_of_lt_mul_left hk
              have hne : ¬ (i.1 / nx = j.1 / ny ∧ j.1 / ny = k'.1 / nz ∧ k'.1 / nz = l.1 / nw) :=
                fun ⟨h1, h2, h3⟩ => by omega
              simp only [hi, hj, hk, hne, dite_true, dite_false, ite_false]
            · have hqk_ge : k ≤ k'.1 / nz := le_div_of_mul_le_left hnz (by omega)
              have hqk_lt : k'.1 / nz < k + 1 := div_lt_of_lt_mul_left hk_lt
              have hqk : k'.1 / nz = k := by omega
              by_cases hl : l.1 < k * nw
              · have hql : l.1 / nw < k := div_lt_of_lt_mul_left hl
                have hne : ¬ (i.1 / nx = j.1 / ny ∧ j.1 / ny = k'.1 / nz ∧ k'.1 / nz = l.1 / nw) :=
                  fun ⟨h1, h2, h3⟩ => by omega
                simp only [hi, hj, hk, hl, hne, dite_true, dite_false, ite_false]
              · have hql_ge : k ≤ l.1 / nw := le_div_of_mul_le_left hnw (by omega)
                have hql_lt : l.1 / nw < k + 1 := div_lt_of_lt_mul_left hl_lt
                have hql : l.1 / nw = k := by omega
                have hmatch : i.1 / nx = j.1 / ny ∧ j.1 / ny = k'.1 / nz ∧ k'.1 / nz = l.1 / nw :=
                  ⟨by omega, by omega, by omega⟩
                simp only [hi, hj, hk, hl, hmatch, and_self, dite_false, ite_true]
                have ei : (⟨i.1 % nx, Nat.mod_lt _ hnx⟩ : Fin nx) = ⟨i.1 - k * nx, by omega⟩ := Fin.ext (by
                  dsimp; have := Nat.div_add_mod i.1 nx; rw [hqi, Nat.mul_comm nx k] at this; omega)
                have ej : (⟨j.1 % ny, Nat.mod_lt _ hny⟩ : Fin ny) = ⟨j.1 - k * ny, by omega⟩ := Fin.ext (by
                  dsimp; have := Nat.div_add_mod j.1 ny; rw [hqj, Nat.mul_comm ny k] at this; omega)
                have ek : (⟨k'.1 % nz, Nat.mod_lt _ hnz⟩ : Fin nz) = ⟨k'.1 - k * nz, by omega⟩ := Fin.ext (by
                  dsimp; have := Nat.div_add_mod k'.1 nz; rw [hqk, Nat.mul_comm nz k] at this; omega)
                have el : (⟨l.1 % nw, Nat.mod_lt _ hnw⟩ : Fin nw) = ⟨l.1 - k * nw, by omega⟩ := Fin.ext (by
                  dsimp; have := Nat.div_add_mod l.1 nw; rw [hql, Nat.mul_comm nw k] at this; omega)
                rw [ei, ej, ek, el]
      rw [heq] at hcast
      rw [← hcast, zeroCountT4_directSum, zeroCountT4_directSumPow T k, Nat.pow_succ]

end PullbackDirectSum

/-! ### 4. Bijection F_2^{n*4} ≃ F_16^n & Exact Analytic-Rank Extension Bound -/

/-- Pack 4 binary coordinates into a single F_16 element (and unpack back). -/
def packF16 (b0 b1 b2 b3 : F2) : F16 :=
  ⟨(if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) +
   4 * (if b2 then 1 else 0) + 8 * (if b3 then 1 else 0), by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide⟩

def packF16Vec {n : Nat} (v : FVec F2 (n * 4)) : FVec F16 n :=
  fun i => packF16 (v ⟨i.1 * 4 + 0, by omega⟩) (v ⟨i.1 * 4 + 1, by omega⟩)
                   (v ⟨i.1 * 4 + 2, by omega⟩) (v ⟨i.1 * 4 + 3, by omega⟩)

def unpackF16Vec {n : Nat} (x : FVec F16 n) : FVec F2 (n * 4) :=
  fun j => f16Coord ⟨j.1 % 4, Nat.mod_lt _ (by omega)⟩ (x ⟨j.1 / 4, by omega⟩)

theorem packF16_unpack : ∀ x : F16,
    packF16 (f16Coord ⟨0, by omega⟩ x) (f16Coord ⟨1, by omega⟩ x)
            (f16Coord ⟨2, by omega⟩ x) (f16Coord ⟨3, by omega⟩ x) = x := by decide

theorem f16Coord_pack : ∀ (r : Fin 4) (b0 b1 b2 b3 : F2),
    f16Coord r (packF16 b0 b1 b2 b3) =
    match r.1 with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3 := by decide

theorem pack_unpack_vec {n : Nat} (x : FVec F16 n) : packF16Vec (unpackF16Vec x) = x := by
  funext i; dsimp [packF16Vec, unpackF16Vec]
  have e0 : (⟨(i.1 * 4) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
  have e1 : (⟨(i.1 * 4 + 1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
  have e2 : (⟨(i.1 * 4 + 2) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
  have e3 : (⟨(i.1 * 4 + 3) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = ⟨3, by omega⟩ := Fin.ext (by dsimp; omega)
  have q0 : (⟨(i.1 * 4) / 4, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  have q1 : (⟨(i.1 * 4 + 1) / 4, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  have q2 : (⟨(i.1 * 4 + 2) / 4, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  have q3 : (⟨(i.1 * 4 + 3) / 4, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
  rw [e0, e1, e2, e3, q0, q1, q2, q3]
  exact packF16_unpack (x i)

theorem unpack_pack_vec {n : Nat} (v : FVec F2 (n * 4)) : unpackF16Vec (packF16Vec v) = v := by
  funext j; dsimp [unpackF16Vec, packF16Vec]
  rw [f16Coord_pack]; dsimp only
  match h : j.1 % 4 with
  | 0 => exact congrArg v (Fin.ext (by dsimp; omega))
  | 1 => exact congrArg v (Fin.ext (by dsimp; omega))
  | 2 => exact congrArg v (Fin.ext (by dsimp; omega))
  | 3 => exact congrArg v (Fin.ext (by dsimp; omega))
  | _ + 4 => exact False.elim (by omega)

private theorem sumVec4_eq_sumFin16 (g : F16 → Nat) :
    sumVec (F := F2) 4 (fun b => g (packF16 (b ⟨0, by omega⟩) (b ⟨1, by omega⟩) (b ⟨2, by omega⟩) (b ⟨3, by omega⟩))) =
    sumFin 16 g := by
  -- Completely explicit, choice-free evaluation of the 16 terms!
  have h16 : ∀ (f : F2 → F2 → F2 → F2 → Nat),
      sumVec (F := F2) 4 (fun b => f (b ⟨0, by omega⟩) (b ⟨1, by omega⟩) (b ⟨2, by omega⟩) (b ⟨3, by omega⟩)) =
      (((f false false false false + f true false false false) + (f false true false false + f true true false false)) +
       ((f false false true false + f true false true false) + (f false true true false + f true true true false))) +
      (((f false false false true + f true false false true) + (f false true false true + f true true false true)) +
       ((f false false true true + f true false true true) + (f false true true true + f true true true true))) := by
    intro f
    dsimp [sumVec, sumFin, FinField.q, FinField.elems, instFinFieldF2, snocVec]
    simp only [Nat.zero_add]
    rfl
  rw [h16 (fun b0 b1 b2 b3 => g (packF16 b0 b1 b2 b3))]
  change (((g ⟨0, by omega⟩ + g ⟨1, by omega⟩) + (g ⟨2, by omega⟩ + g ⟨3, by omega⟩)) +
          ((g ⟨4, by omega⟩ + g ⟨5, by omega⟩) + (g ⟨6, by omega⟩ + g ⟨7, by omega⟩))) +
         (((g ⟨8, by omega⟩ + g ⟨9, by omega⟩) + (g ⟨10, by omega⟩ + g ⟨11, by omega⟩)) +
          ((g ⟨12, by omega⟩ + g ⟨13, by omega⟩) + (g ⟨14, by omega⟩ + g ⟨15, by omega⟩))) = sumFin 16 g
  dsimp [sumFin]
  simp only [Nat.zero_add, Nat.add_assoc]
  rfl

/-- Exact bijection of finite sums over F_2^{n*4} and F_16^n! -/
theorem sumVec_f2_mul4_eq_f16 :
    ∀ (n : Nat) (f : FVec F16 n → Nat),
    sumVec (F := F2) (n * 4) (fun v => f (packF16Vec v)) = sumVec (F := F16) n f
  | 0, f => by
      dsimp [sumVec]
      exact congrArg f (funext (fun i => Fin.elim0 i))
  | n + 1, f => by
      rw [sumVec_cast (F := F2) (Nat.succ_mul n 4)]
      rw [sumVec_add_dim (F := F2) (n * 4) 4]
      have hinner : ∀ u : FVec F2 (n * 4),
          sumVec (F := F2) 4 (fun b => f (packF16Vec (fun i => appendVec u b ⟨i.1, (Nat.succ_mul n 4) ▸ i.2⟩))) =
          sumFin 16 (fun c : F16 => f (snocVec (packF16Vec u) c)) := by
        intro u
        have hcongr : ∀ b : FVec F2 4,
            f (packF16Vec (fun i => appendVec u b ⟨i.1, (Nat.succ_mul n 4) ▸ i.2⟩)) =
            f (snocVec (packF16Vec u) (packF16 (b ⟨0, by omega⟩) (b ⟨1, by omega⟩) (b ⟨2, by omega⟩) (b ⟨3, by omega⟩))) := by
          intro b; apply congrArg f
          funext i; dsimp [packF16Vec, snocVec, appendVec]
          by_cases hi : i.1 < n
          · have h0 : i.1 * 4 < n * 4 := by omega
            have h1 : i.1 * 4 + 1 < n * 4 := by omega
            have h2 : i.1 * 4 + 2 < n * 4 := by omega
            have h3 : i.1 * 4 + 3 < n * 4 := by omega
            simp only [hi, h0, h1, h2, h3, dite_true]
          · have heq : i.1 = n := by omega
            have h0 : ¬ (i.1 * 4 < n * 4) := by omega
            have h1 : ¬ (i.1 * 4 + 1 < n * 4) := by omega
            have h2 : ¬ (i.1 * 4 + 2 < n * 4) := by omega
            have h3 : ¬ (i.1 * 4 + 3 < n * 4) := by omega
            simp only [hi, h0, h1, h2, h3, dite_false]
            congr 1 <;> apply congrArg b <;> apply Fin.ext <;> dsimp <;> omega
        rw [sumVec_congr 4 hcongr]
        exact sumVec4_eq_sumFin16 (fun c => f (snocVec (packF16Vec u) c))
      rw [sumVec_congr (n * 4) hinner]
      have hsf : ∀ (k : Nat) (g : Fin k → FVec F2 (n * 4) → Nat),
          sumVec (F := F2) (n * 4) (fun u => sumFin k (fun c => g c u)) =
          sumFin k (fun c => sumVec (F := F2) (n * 4) (fun u => g c u)) := by
        intro k
        induction k with
        | zero => intro _; dsimp [sumFin]; rw [sumVec_const]; simp
        | succ k ihk =>
            intro g; dsimp [sumFin]
            rw [sumVec_add, ihk (fun c => g ⟨c.1, Nat.lt_succ_of_lt c.2⟩)]
      rw [hsf 16]
      dsimp [sumVec, FinField.q, FinField.elems, instFinFieldF16]
      refine sumFin_congr 16 (fun c => ?_)
      exact sumVec_f2_mul4_eq_f16 n (fun x => f (snocVec x c))

/-- The binary 4-tensor lambda(T_K) on (nx*4, ny*4, nz*4, nw*4), where lambda = f16Coord 0. -/
def lambdaExtT4 {nx ny nz nw : Nat} (T : Tensor4 F2 nx ny nz nw) :
    Tensor4 F2 (nx * 4) (ny * 4) (nz * 4) (nw * 4) :=
  fun i j k l =>
    let bi := f16Basis ⟨i.1 % 4, Nat.mod_lt _ (by omega)⟩
    let bj := f16Basis ⟨j.1 % 4, Nat.mod_lt _ (by omega)⟩
    let bk := f16Basis ⟨k.1 % 4, Nat.mod_lt _ (by omega)⟩
    let bl := f16Basis ⟨l.1 % 4, Nat.mod_lt _ (by omega)⟩
    let coeff := f16Coord ⟨0, by omega⟩ (f16Mul (f16Mul (f16Mul bi bj) bk) bl)
    FinField.mul coeff (T ⟨i.1 / 4, by omega⟩ ⟨j.1 / 4, by omega⟩ ⟨k.1 / 4, by omega⟩ ⟨l.1 / 4, by omega⟩)

private theorem f16_basis_sum (x : F16) :
    sumF 4 (fun r => f16ScaleF2 (f16Coord r x) (f16Basis r)) = x := by
  revert x; decide

private theorem f16Coord0_sum (m : Nat) (g : Fin m → F16) :
    f16Coord ⟨0, by omega⟩ (sumF m g) = sumF m (fun i => f16Coord ⟨0, by omega⟩ (g i)) := by
  induction m with
  | zero => dsimp [sumF]; rfl
  | succ m ihm =>
      dsimp [sumF]
      change f16Coord ⟨0, by omega⟩ (f16Add (sumF m (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (g ⟨m, Nat.lt_succ_self m⟩)) = _
      rw [f16Coord_add, ihm (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]; rfl

theorem matVecMul_lambdaExtT4 {nx ny nz nw : Nat} (T : Tensor4 F2 nx ny nz nw)
    (x : FVec F16 nx) (y : FVec F16 ny) (z : FVec F16 nz) (l : Fin (nw * 4)) :
    matVecMul (matSliceT4 (lambdaExtT4 T) (unpackF16Vec x) (unpackF16Vec y)) (unpackF16Vec z) l =
    f16Coord ⟨0, by omega⟩
      (f16Mul (matVecMul (matSliceT4 (extF2ToF16 T) x y) z ⟨l.1 / 4, by omega⟩)
              (f16Basis ⟨l.1 % 4, Nat.mod_lt _ (by omega)⟩)) := by
  let bl := f16Basis ⟨l.1 % 4, Nat.mod_lt _ (by omega)⟩
  let lw : Fin nw := ⟨l.1 / 4, by omega⟩
  dsimp [matVecMul, matSliceT4, extF2ToF16]
  change sumF (nz * 4) (fun k => FinField.mul
      (sumF (nx * 4) (fun i => sumF (ny * 4) (fun j =>
        FinField.mul (FinField.mul (unpackF16Vec x i) (unpackF16Vec y j)) (lambdaExtT4 T i j k l))))
      (unpackF16Vec z k)) =
    f16Coord ⟨0, by omega⟩
      (FinField.mul (sumF nz (fun k => FinField.mul
        (sumF nx (fun i => sumF ny (fun j =>
          FinField.mul (FinField.mul (x i) (y j)) (f2ToF16 (T i j k lw))))) (z k))) bl)
  rw [← sumF_mul_right, f16Coord0_sum nz, sumF_mul_split nz 4]
  refine sumF_congr nz (fun k => ?_)
  rw [← sumF_mul_right, ← sumF_mul_right, f16Coord0_sum nx]
  have hswap_k : sumF 4 (fun rk => FinField.mul
      (sumF (nx * 4) (fun i => sumF (ny * 4) (fun j =>
        FinField.mul (FinField.mul (unpackF16Vec x i) (unpackF16Vec y j))
                     (lambdaExtT4 T i j ⟨k.1 * 4 + rk.1, by omega⟩ l))))
      (unpackF16Vec z ⟨k.1 * 4 + rk.1, by omega⟩)) =
      sumF nx (fun i => sumF ny (fun j =>
        f16Coord ⟨0, by omega⟩
          (FinField.mul (FinField.mul (FinField.mul (FinField.mul (x i) (y j)) (f2ToF16 (T i j k lw))) (z k)) bl))) := by
    have hpull : ∀ rk : Fin 4,
        FinField.mul
          (sumF (nx * 4) (fun i => sumF (ny * 4) (fun j =>
            FinField.mul (FinField.mul (unpackF16Vec x i) (unpackF16Vec y j))
                         (lambdaExtT4 T i j ⟨k.1 * 4 + rk.1, by omega⟩ l))))
          (unpackF16Vec z ⟨k.1 * 4 + rk.1, by omega⟩) =
        sumF nx (fun i => sumF ny (fun j =>
          sumF 4 (fun ri => sumF 4 (fun rj =>
            FinField.mul (FinField.mul (FinField.mul (f16Coord ri (x i)) (f16Coord rj (y j)))
                                       (f16Coord rk (z k)))
              (FinField.mul (f16Coord ⟨0, by omega⟩ (f16Mul (f16Mul (f16Mul (f16Basis ri) (f16Basis rj)) (f16Basis rk)) bl))
                            (T i j k lw)))))) := by
      intro rk
      rw [sumF_mul_split nx 4, ← sumF_mul_right]
      refine sumF_congr nx (fun i => ?_)
      rw [← sumF_mul_right]
      have hstep1 : ∀ ri : Fin 4,
          FinField.mul (sumF (ny * 4) (fun j =>
            FinField.mul (FinField.mul (unpackF16Vec x ⟨i.1 * 4 + ri.1, by omega⟩) (unpackF16Vec y j))
                         (lambdaExtT4 T ⟨i.1 * 4 + ri.1, by omega⟩ j ⟨k.1 * 4 + rk.1, by omega⟩ l)))
            (unpackF16Vec z ⟨k.1 * 4 + rk.1, by omega⟩) =
          sumF ny (fun j => sumF 4 (fun rj =>
            FinField.mul (FinField.mul (FinField.mul (f16Coord ri (x i)) (f16Coord rj (y j)))
                                       (f16Coord rk (z k)))
              (FinField.mul (f16Coord ⟨0, by omega⟩ (f16Mul (f16Mul (f16Mul (f16Basis ri) (f16Basis rj)) (f16Basis rk)) bl))
                            (T i j k lw)))) := by
        intro ri
        rw [sumF_mul_split ny 4, ← sumF_mul_right]
        refine sumF_congr ny (fun j => ?_)
        rw [← sumF_mul_right]
        refine sumF_congr 4 (fun rj => ?_)
        dsimp [unpackF16Vec, lambdaExtT4]
        have hri : (⟨(i.1 * 4 + ri.1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = ri := Fin.ext (by dsimp; omega)
        have hrj : (⟨(j.1 * 4 + rj.1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = rj := Fin.ext (by dsimp; omega)
        have hrk : (⟨(k.1 * 4 + rk.1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = rk := Fin.ext (by dsimp; omega)
        have hdi : (⟨(i.1 * 4 + ri.1) / 4, by omega⟩ : Fin nx) = i := Fin.ext (by dsimp; omega)
        have hdj : (⟨(j.1 * 4 + rj.1) / 4, by omega⟩ : Fin ny) = j := Fin.ext (by dsimp; omega)
        have hdk : (⟨(k.1 * 4 + rk.1) / 4, by omega⟩ : Fin nz) = k := Fin.ext (by dsimp; omega)
        rw [hri, hrj, hrk, hdi, hdj, hdk]
        rw [FinField.mul_assoc, FinField.mul_comm _ (f16Coord rk (z k)), ← FinField.mul_assoc]
      rw [sumF_congr 4 hstep1, sumF_swap 4 ny]
    rw [sumF_congr 4 hpull, sumF_swap 4 nx]
    refine sumF_congr nx (fun i => ?_)
    rw [sumF_swap 4 ny]
    refine sumF_congr ny (fun j => ?_)
    have hbasis_trip : ∀ (a b c d : F16) (t : F2),
        sumF 4 (fun rk => sumF 4 (fun ri => sumF 4 (fun rj =>
          FinField.mul (FinField.mul (FinField.mul (f16Coord ri a) (f16Coord rj b)) (f16Coord rk c))
            (FinField.mul (f16Coord ⟨0, by omega⟩ (f16Mul (f16Mul (f16Mul (f16Basis ri) (f16Basis rj)) (f16Basis rk)) d)) t)))) =
        f16Coord ⟨0, by omega⟩ (FinField.mul (FinField.mul (FinField.mul (FinField.mul a b) (f2ToF16 t)) c) d) := by
      intro a b c d t
      have hterm : ∀ (rk ri rj : Fin 4),
          FinField.mul (FinField.mul (FinField.mul (f16Coord ri a) (f16Coord rj b)) (f16Coord rk c))
            (FinField.mul (f16Coord ⟨0, by omega⟩ (f16Mul (f16Mul (f16Mul (f16Basis ri) (f16Basis rj)) (f16Basis rk)) d)) t) =
          f16Coord ⟨0, by omega⟩
            (FinField.mul (FinField.mul (FinField.mul (FinField.mul (f16ScaleF2 (f16Coord ri a) (f16Basis ri))
                                                                    (f16ScaleF2 (f16Coord rj b) (f16Basis rj)))
                                                      (f2ToF16 t))
                                        (f16ScaleF2 (f16Coord rk c) (f16Basis rk))) d) := by
        intro rk ri rj
        have h0L : ∀ u : F16, f16Mul 0 u = 0 := FinField.zero_mul
        have h0R : ∀ u : F16, f16Mul u 0 = 0 := FinField.mul_zero
        have h1R : ∀ u : F16, f16Mul u 1 = u := FinField.mul_one
        cases f16Coord ri a <;> cases f16Coord rj b <;> cases f16Coord rk c <;> cases t <;>
          simp [f16ScaleF2, f2ToF16, FinField.mul, h0L, h0R, h1R] <;> rfl
      rw [sumF_congr 4 (fun rk => sumF_congr 4 (fun ri => sumF_congr 4 (fun rj => hterm rk ri rj)))]
      rw [sumF_congr 4 (fun rk => sumF_congr 4 (fun ri => (f16Coord0_sum 4 _).symm))]
      rw [sumF_congr 4 (fun rk => (f16Coord0_sum 4 _).symm)]
      rw [← f16Coord0_sum 4]
      congr 1
      have hd1 : ∀ (rk ri : Fin 4),
          sumF 4 (fun rj => FinField.mul (FinField.mul (FinField.mul (FinField.mul (f16ScaleF2 (f16Coord ri a) (f16Basis ri))
            (f16ScaleF2 (f16Coord rj b) (f16Basis rj))) (f2ToF16 t)) (f16ScaleF2 (f16Coord rk c) (f16Basis rk))) d) =
          FinField.mul (FinField.mul (FinField.mul (FinField.mul (f16ScaleF2 (f16Coord ri a) (f16Basis ri)) b) (f2ToF16 t))
            (f16ScaleF2 (f16Coord rk c) (f16Basis rk))) d := by
        intro rk ri
        rw [sumF_mul_right, sumF_mul_right, sumF_mul_right, sumF_mul_left, f16_basis_sum]
      rw [sumF_congr 4 (fun rk => sumF_congr 4 (fun ri => hd1 rk ri))]
      have hd2 : ∀ rk : Fin 4,
          sumF 4 (fun ri => FinField.mul (FinField.mul (FinField.mul (FinField.mul (f16ScaleF2 (f16Coord ri a) (f16Basis ri)) b) (f2ToF16 t))
            (f16ScaleF2 (f16Coord rk c) (f16Basis rk))) d) =
          FinField.mul (FinField.mul (FinField.mul (FinField.mul a b) (f2ToF16 t)) (f16ScaleF2 (f16Coord rk c) (f16Basis rk))) d := by
        intro rk
        rw [sumF_mul_right, sumF_mul_right, sumF_mul_right, sumF_mul_right, f16_basis_sum]
      rw [sumF_congr 4 hd2]
      rw [sumF_mul_right, sumF_mul_left, f16_basis_sum]
    exact hbasis_trip (x i) (y j) (z k) bl (T i j k lw)
  rw [hswap_k]
  refine sumF_congr nx (fun i => ?_)
  rw [← sumF_mul_right, ← sumF_mul_right, f16Coord0_sum ny]

/-- 4th-Slot Zero-Condition Equivalence: v = 0 in F_16^nw <-> ∀ l, f16Coord 0 (v_{l/4} * e_{l%4}) = false! -/
theorem isZeroVec_f16_iff_lambda {nw : Nat} (v : FVec F16 nw) :
    isZeroVec v = true ↔
    isZeroVec (fun l : Fin (nw * 4) =>
      f16Coord ⟨0, by omega⟩ (f16Mul (v ⟨l.1 / 4, by omega⟩) (f16Basis ⟨l.1 % 4, Nat.mod_lt _ (by omega)⟩))) = true := by
  have hsingle : ∀ a : F16,
      (∀ r : Fin 4, f16Coord ⟨0, by omega⟩ (f16Mul a (f16Basis r)) = false) → a = ⟨0, by omega⟩ := by
    decide
  rw [isZeroVec_true_iff, isZeroVec_true_iff]
  constructor
  · intro hv; funext l
    rw [hv]; dsimp [vecZero]
    change f16Coord 0 (FinField.mul FinField.zero (f16Basis ⟨l.1 % 4, Nat.mod_lt _ (by omega)⟩)) = false
    rw [FinField.zero_mul]; rfl
  · intro hl; funext i
    apply hsingle (v i)
    intro r
    have h := congrFun hl ⟨i.1 * 4 + r.1, by omega⟩
    dsimp [vecZero] at h
    have hd : (⟨(i.1 * 4 + r.1) / 4, by omega⟩ : Fin nw) = i := Fin.ext (by dsimp; omega)
    have hm : (⟨(i.1 * 4 + r.1) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = r := Fin.ext (by dsimp; omega)
    rw [hd, hm] at h; exact h

/-- Exact Zero-Count Equality: |Z_{F_2}(lambda(T_K))| = |Z_{F_16}(T_K)|! -/
theorem zeroCountT4_lambdaExt_eq_ext {nx ny nz nw : Nat} (T : Tensor4 F2 nx ny nz nw) :
    zeroCountT4 (lambdaExtT4 T) = zeroCountT4 (extF2ToF16 T) := by
  dsimp [zeroCountT4, countVec]
  rw [← sumVec_f2_mul4_eq_f16 nx]
  refine sumVec_congr (nx * 4) (fun x => ?_)
  rw [← sumVec_f2_mul4_eq_f16 ny]
  refine sumVec_congr (ny * 4) (fun y => ?_)
  rw [← sumVec_f2_mul4_eq_f16 nz]
  refine sumVec_congr (nz * 4) (fun z => ?_)
  have heq_vec : matVecMul (matSliceT4 (lambdaExtT4 T) x y) z =
      fun l : Fin (nw * 4) =>
        f16Coord ⟨0, by omega⟩
          (f16Mul (matVecMul (matSliceT4 (extF2ToF16 T) (packF16Vec x) (packF16Vec y)) (packF16Vec z) ⟨l.1 / 4, by omega⟩)
                  (f16Basis ⟨l.1 % 4, Nat.mod_lt _ (by omega)⟩)) := by
    funext l
    have h := matVecMul_lambdaExtT4 T (packF16Vec x) (packF16Vec y) (packF16Vec z) l
    rw [unpack_pack_vec, unpack_pack_vec, unpack_pack_vec] at h
    exact h
  simp only [heq_vec]
  by_cases h0 : isZeroVec (matVecMul (matSliceT4 (extF2ToF16 T) (packF16Vec x) (packF16Vec y)) (packF16Vec z)) = true
  · have h1 := (isZeroVec_f16_iff_lambda _).mp h0
    simp only [h0, h1, ite_true]
  · have h1 : ¬ (isZeroVec (fun l : Fin (nw * 4) =>
        f16Coord ⟨0, by omega⟩
          (f16Mul (matVecMul (matSliceT4 (extF2ToF16 T) (packF16Vec x) (packF16Vec y)) (packF16Vec z) ⟨l.1 / 4, by omega⟩)
                  (f16Basis ⟨l.1 % 4, Nat.mod_lt _ (by omega)⟩))) = true) :=
      fun ht => h0 ((isZeroVec_f16_iff_lambda _).mpr ht)
    simp only [h0, h1]

/-- Exact Pullback Matrices expressing lambda(T_K) as a 4-slot pullback of T^{⊕ 24}! -/
def phiPullMat (n : Nat) : FMat F2 (24 * n) (n * 4) :=
  fun p q =>
    if p.1 % n = q.1 / 4 then
      f16Phi ⟨p.1 / n, div_lt_of_lt_mul_left p.2⟩ (f16Basis ⟨q.1 % 4, Nat.mod_lt _ (by omega)⟩)
    else false

def psiPullMat (n : Nat) : FMat F2 (24 * n) (n * 4) :=
  fun p q =>
    if p.1 % n = q.1 / 4 then
      f16Psi ⟨p.1 / n, div_lt_of_lt_mul_left p.2⟩ (f16Basis ⟨q.1 % 4, Nat.mod_lt _ (by omega)⟩)
    else false

def chiPullMat (n : Nat) : FMat F2 (24 * n) (n * 4) :=
  fun p q =>
    if p.1 % n = q.1 / 4 then
      f16Chi ⟨p.1 / n, div_lt_of_lt_mul_left p.2⟩ (f16Basis ⟨q.1 % 4, Nat.mod_lt _ (by omega)⟩)
    else false

def lamPullMat (n : Nat) : FMat F2 (24 * n) (n * 4) :=
  fun p q =>
    if p.1 % n = q.1 / 4 then
      f16Coord ⟨0, by omega⟩ (f16Mul (f16Out ⟨p.1 / n, div_lt_of_lt_mul_left p.2⟩)
                                     (f16Basis ⟨q.1 % 4, Nat.mod_lt _ (by omega)⟩))
    else false

private theorem sumF_block_select (n : Nat) (i0 : Fin n) (f : Fin 24 → F2) :
    sumF (24 * n) (fun p => if p.1 % n = i0.1 then f ⟨p.1 / n, div_lt_of_lt_mul_left p.2⟩ else false) =
    sumF 24 f := by
  have hpos : 0 < n := by have := i0.2; omega
  rw [sumF_mul_split (F := F2) 24 n]
  refine sumF_congr 24 (fun r => ?_)
  have hterm : ∀ j : Fin n,
      (if (r.1 * n + j.1) % n = i0.1 then
        f ⟨(r.1 * n + j.1) / n, div_lt_of_lt_mul_left (by
          have hr : r.1 + 1 ≤ 24 := r.2
          calc r.1 * n + j.1 < r.1 * n + n := Nat.add_lt_add_left j.2 _
            _ = (r.1 + 1) * n := (Nat.succ_mul r.1 n).symm
            _ ≤ 24 * n := Nat.mul_le_mul_right n hr)⟩
      else false) = FinField.mul (deltaF i0 j) (f r) := by
    intro j
    have hmod : (r.1 * n + j.1) % n = j.1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.2]
    have hdiv : (r.1 * n + j.1) / n = r.1 := by
      rw [Nat.mul_comm r.1 n, Nat.mul_add_div hpos, Nat.div_eq_of_lt j.2, Nat.add_zero]
    rw [hmod]
    by_cases heq : j.1 = i0.1
    · simp only [heq, ite_true]
      have hj : i0 = j := Fin.ext heq.symm
      subst hj; dsimp [deltaF]; rw [beqFin_self]
      have hr' : ∀ hlt, (⟨(r.1 * n + i0.1) / n, hlt⟩ : Fin 24) = r := fun _ => Fin.ext hdiv
      rw [hr']; exact (FinField.one_mul _).symm
    · simp only [heq, ite_false]
      have hne : i0 ≠ j := fun h => heq (congrArg Fin.val h).symm
      dsimp [deltaF]; rw [(beqFin_false_iff _ _).mpr hne]; rfl
  rw [sumF_congr n hterm, sumF_delta_left]

private theorem sumF_block_single (n : Nat) (r : Fin 24) (i0 : Fin n) (val : F2) :
    sumF (24 * n) (fun p => if p.1 / n = r.1 ∧ p.1 % n = i0.1 then val else false) = val := by
  have hpos : 0 < n := by have := i0.2; omega
  let p0 : Fin (24 * n) := ⟨r.1 * n + i0.1, by
    have hr : r.1 + 1 ≤ 24 := r.2
    calc r.1 * n + i0.1 < r.1 * n + n := Nat.add_lt_add_left i0.2 _
      _ = (r.1 + 1) * n := (Nat.succ_mul r.1 n).symm
      _ ≤ 24 * n := Nat.mul_le_mul_right n hr⟩
  have hterm : ∀ p : Fin (24 * n),
      (if p.1 / n = r.1 ∧ p.1 % n = i0.1 then val else false) = FinField.mul (deltaF p0 p) val := by
    intro p
    by_cases h : p.1 / n = r.1 ∧ p.1 % n = i0.1
    · simp only [h]
      have hp : p0 = p := Fin.ext (by
        dsimp [p0]; have hdm := Nat.div_add_mod p.1 n; rw [h.1, h.2, Nat.mul_comm n r.1] at hdm; omega)
      subst hp; dsimp [deltaF]; rw [beqFin_self]; exact (FinField.one_mul _).symm
    · simp only [h, ite_false]
      have hne : p0 ≠ p := by
        intro heq; subst heq; apply h
        dsimp [p0]
        constructor
        · rw [Nat.mul_comm r.1 n, Nat.mul_add_div hpos, Nat.div_eq_of_lt i0.2, Nat.add_zero]
        · rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i0.2]
      dsimp [deltaF]; rw [(beqFin_false_iff _ _).mpr hne]; rfl
  rw [sumF_congr (24 * n) hterm, sumF_delta_left]

/-- Exact Pullback Identity: lambda(T_K) IS LITERALLY the 4-slot pullback of T^{⊕ 24}! -/
theorem lambdaExtT4_eq_pullback_directSum24 {nx ny nz nw : Nat} (T : Tensor4 F2 nx ny nz nw) :
    lambdaExtT4 T =
    pullbackW (pullbackZ (pullbackY (pullbackX (directSumPowT4 T 24) (phiPullMat nx))
                                    (psiPullMat ny)) (chiPullMat nz)) (lamPullMat nw) := by
  funext u v w' s
  have hnx : 0 < nx := by have := u.2; omega
  have hny : 0 < ny := by have := v.2; omega
  have hnz : 0 < nz := by have := w'.2; omega
  have hnw : 0 < nw := by have := s.2; omega
  let iu : Fin nx := ⟨u.1 / 4, by omega⟩
  let jv : Fin ny := ⟨v.1 / 4, by omega⟩
  let kw : Fin nz := ⟨w'.1 / 4, by omega⟩
  let ls : Fin nw := ⟨s.1 / 4, by omega⟩
  let bu := f16Basis ⟨u.1 % 4, Nat.mod_lt _ (by omega)⟩
  let bv := f16Basis ⟨v.1 % 4, Nat.mod_lt _ (by omega)⟩
  let bw := f16Basis ⟨w'.1 % 4, Nat.mod_lt _ (by omega)⟩
  let bs := f16Basis ⟨s.1 % 4, Nat.mod_lt _ (by omega)⟩
  dsimp [pullbackW, pullbackZ, pullbackY, pullbackX, lamPullMat, chiPullMat, psiPullMat, phiPullMat]
  change lambdaExtT4 T u v w' s = sumF (24 * nw) (fun l =>
      FinField.mul (if l.1 % nw = ls.1 then f16Coord ⟨0, by omega⟩ (f16Mul (f16Out ⟨l.1 / nw, div_lt_of_lt_mul_left l.2⟩) bs) else false)
        (sumF (24 * nz) (fun k => FinField.mul (if k.1 % nz = kw.1 then f16Chi ⟨k.1 / nz, div_lt_of_lt_mul_left k.2⟩ bw else false)
          (sumF (24 * ny) (fun j => FinField.mul (if j.1 % ny = jv.1 then f16Psi ⟨j.1 / ny, div_lt_of_lt_mul_left j.2⟩ bv else false)
            (sumF (24 * nx) (fun i => FinField.mul (if i.1 % nx = iu.1 then f16Phi ⟨i.1 / nx, div_lt_of_lt_mul_left i.2⟩ bu else false)
              (directSumPowT4 T 24 i j k l))))))))
  have hinner_l : ∀ l : Fin (24 * nw),
      FinField.mul (if l.1 % nw = ls.1 then f16Coord ⟨0, by omega⟩ (f16Mul (f16Out ⟨l.1 / nw, div_lt_of_lt_mul_left l.2⟩) bs) else false)
        (sumF (24 * nz) (fun k => FinField.mul (if k.1 % nz = kw.1 then f16Chi ⟨k.1 / nz, div_lt_of_lt_mul_left k.2⟩ bw else false)
          (sumF (24 * ny) (fun j => FinField.mul (if j.1 % ny = jv.1 then f16Psi ⟨j.1 / ny, div_lt_of_lt_mul_left j.2⟩ bv else false)
            (sumF (24 * nx) (fun i => FinField.mul (if i.1 % nx = iu.1 then f16Phi ⟨i.1 / nx, div_lt_of_lt_mul_left i.2⟩ bu else false)
              (directSumPowT4 T 24 i j k l))))))) =
      if l.1 % nw = ls.1 then
        FinField.mul (f16Coord ⟨0, by omega⟩ (f16Mul (f16Out ⟨l.1 / nw, div_lt_of_lt_mul_left l.2⟩) bs))
          (FinField.mul (f16Chi ⟨l.1 / nw, div_lt_of_lt_mul_left l.2⟩ bw)
            (FinField.mul (f16Psi ⟨l.1 / nw, div_lt_of_lt_mul_left l.2⟩ bv)
              (FinField.mul (f16Phi ⟨l.1 / nw, div_lt_of_lt_mul_left l.2⟩ bu) (T iu jv kw ls))))
      else false := by
    intro l
    by_cases hl : l.1 % nw = ls.1
    · simp only [hl, ite_true]
      let r : Fin 24 := ⟨l.1 / nw, div_lt_of_lt_mul_left l.2⟩
      congr 1
      have hk_step : ∀ k : Fin (24 * nz),
          FinField.mul (if k.1 % nz = kw.1 then f16Chi ⟨k.1 / nz, div_lt_of_lt_mul_left k.2⟩ bw else false)
            (sumF (24 * ny) (fun j => FinField.mul (if j.1 % ny = jv.1 then f16Psi ⟨j.1 / ny, div_lt_of_lt_mul_left j.2⟩ bv else false)
              (sumF (24 * nx) (fun i => FinField.mul (if i.1 % nx = iu.1 then f16Phi ⟨i.1 / nx, div_lt_of_lt_mul_left i.2⟩ bu else false)
                (directSumPowT4 T 24 i j k l))))) =
          if k.1 / nz = r.1 ∧ k.1 % nz = kw.1 then
            FinField.mul (f16Chi r bw) (FinField.mul (f16Psi r bv) (FinField.mul (f16Phi r bu) (T iu jv kw ls)))
          else false := by
        intro k
        by_cases hk : k.1 / nz = r.1 ∧ k.1 % nz = kw.1
        · simp only [hk, and_self, ite_true]
          congr 1
          have hj_step : ∀ j : Fin (24 * ny),
              FinField.mul (if j.1 % ny = jv.1 then f16Psi ⟨j.1 / ny, div_lt_of_lt_mul_left j.2⟩ bv else false)
                (sumF (24 * nx) (fun i => FinField.mul (if i.1 % nx = iu.1 then f16Phi ⟨i.1 / nx, div_lt_of_lt_mul_left i.2⟩ bu else false)
                  (directSumPowT4 T 24 i j k l))) =
              if j.1 / ny = r.1 ∧ j.1 % ny = jv.1 then
                FinField.mul (f16Psi r bv) (FinField.mul (f16Phi r bu) (T iu jv kw ls))
              else false := by
            intro j
            by_cases hj : j.1 / ny = r.1 ∧ j.1 % ny = jv.1
            · simp only [hj, and_self, ite_true]
              congr 1
              have hi_step : ∀ i : Fin (24 * nx),
                  FinField.mul (if i.1 % nx = iu.1 then f16Phi ⟨i.1 / nx, div_lt_of_lt_mul_left i.2⟩ bu else false)
                    (directSumPowT4 T 24 i j k l) =
                  if i.1 / nx = r.1 ∧ i.1 % nx = iu.1 then
                    FinField.mul (f16Phi r bu) (T iu jv kw ls)
                  else false := by
                intro i
                dsimp [directSumPowT4]
                by_cases hi : i.1 / nx = r.1 ∧ i.1 % nx = iu.1
                · have hmatch : i.1 / nx = j.1 / ny ∧ j.1 / ny = k.1 / nz ∧ k.1 / nz = l.1 / nw :=
                    ⟨by dsimp [r] at hi hj; omega, by dsimp [r] at hj hk; omega, by dsimp [r] at hk; omega⟩
                  simp only [hmatch, hi, hj, hk, hl, and_self, ite_true]
                  simp [r]
                · simp only [hi, ite_false]
                  by_cases him : i.1 % nx = iu.1
                  · have hne : ¬ (i.1 / nx = j.1 / ny ∧ j.1 / ny = k.1 / nz ∧ k.1 / nz = l.1 / nw) :=
                      fun ⟨h1, h2, h3⟩ => by dsimp [r] at hi hj hk; exact hi ⟨by omega, him⟩
                    simp only [him, hne, ite_true, ite_false]; exact FinField.mul_zero _
                  · simp only [him, ite_false]; exact FinField.zero_mul _
              rw [sumF_congr (24 * nx) hi_step, sumF_block_single nx r iu]
            · simp only [hj, ite_false]
              by_cases hjm : j.1 % ny = jv.1
              · simp only [hjm, ite_true]
                have hz : ∀ i : Fin (24 * nx),
                    FinField.mul (if i.1 % nx = iu.1 then f16Phi ⟨i.1 / nx, div_lt_of_lt_mul_left i.2⟩ bu else false)
                      (directSumPowT4 T 24 i j k l) = false := by
                  intro i; dsimp [directSumPowT4]
                  have hne : ¬ (i.1 / nx = j.1 / ny ∧ j.1 / ny = k.1 / nz ∧ k.1 / nz = l.1 / nw) :=
                    fun ⟨h1, h2, h3⟩ => by dsimp [r] at hj hk; exact hj ⟨by omega, hjm⟩
                  simp only [hne, ite_false]; exact FinField.mul_zero _
                have hs0 : sumF (24 * nx) (fun _ : Fin (24 * nx) => false) = false := sumF_zero (F := F2) (24 * nx)
                rw [sumF_congr (24 * nx) hz, hs0]; exact FinField.mul_zero _
              · simp only [hjm, ite_false]; exact FinField.zero_mul _
          rw [sumF_congr (24 * ny) hj_step, sumF_block_single ny r jv]
        · simp only [hk, ite_false]
          by_cases hkm : k.1 % nz = kw.1
          · simp only [hkm, ite_true]
            have hz : ∀ (j : Fin (24 * ny)) (i : Fin (24 * nx)), directSumPowT4 T 24 i j k l = false := by
              intro j i; dsimp [directSumPowT4]
              have hne : ¬ (i.1 / nx = j.1 / ny ∧ j.1 / ny = k.1 / nz ∧ k.1 / nz = l.1 / nw) :=
                fun ⟨h1, h2, h3⟩ => by dsimp [r] at hk; exact hk ⟨by omega, hkm⟩
              simp only [hne, ite_false]; rfl
            have hs0x : sumF (24 * nx) (fun _ : Fin (24 * nx) => false) = false := sumF_zero (F := F2) (24 * nx)
            have hs0y : sumF (24 * ny) (fun _ : Fin (24 * ny) => false) = false := sumF_zero (F := F2) (24 * ny)
            have hinner_j : ∀ j : Fin (24 * ny),
                FinField.mul (if j.1 % ny = jv.1 then f16Psi ⟨j.1 / ny, div_lt_of_lt_mul_left j.2⟩ bv else false)
                  (sumF (24 * nx) (fun i => FinField.mul (if i.1 % nx = iu.1 then f16Phi ⟨i.1 / nx, div_lt_of_lt_mul_left i.2⟩ bu else false)
                    (directSumPowT4 T 24 i j k l))) = false := by
              intro j
              have hz2 : ∀ i : Fin (24 * nx),
                  FinField.mul (if i.1 % nx = iu.1 then f16Phi ⟨i.1 / nx, div_lt_of_lt_mul_left i.2⟩ bu else false)
                    (directSumPowT4 T 24 i j k l) = false := fun i => by rw [hz j i]; exact FinField.mul_zero _
              rw [sumF_congr (24 * nx) hz2, hs0x]; exact FinField.mul_zero _
            rw [sumF_congr (24 * ny) hinner_j, hs0y]
            exact FinField.mul_zero _
          · simp only [hkm, ite_false]; exact FinField.zero_mul _
      rw [sumF_congr (24 * nz) hk_step, sumF_block_single nz r kw]
    · simp only [hl, ite_false]; exact FinField.zero_mul _
  rw [sumF_congr (24 * nw) hinner_l]
  rw [sumF_block_select nw ls (fun r =>
        FinField.mul (f16Coord ⟨0, by omega⟩ (f16Mul (f16Out r) bs))
          (FinField.mul (f16Chi r bw)
            (FinField.mul (f16Psi r bv)
              (FinField.mul (f16Phi r bu) (T iu jv kw ls)))))]
  dsimp [lambdaExtT4]
  rw [← f16Triple_rank24_exact bu bv bw]
  change FinField.mul (f16Coord ⟨0, by omega⟩ (FinField.mul (sumF 24 _) bs)) (T iu jv kw ls) = _
  rw [← sumF_mul_right, f16Coord0_sum 24, ← sumF_mul_right]
  refine sumF_congr 24 (fun r => ?_)
  have hscale : ∀ (b : F2) (a c : F16),
      f16Coord ⟨0, by omega⟩ (FinField.mul (f16ScaleF2 b a) c) =
      FinField.mul b (f16Coord ⟨0, by omega⟩ (f16Mul a c)) := by
    intro b a c; cases b
    · dsimp [f16ScaleF2]; rw [show FinField.mul (0 : F16) c = 0 from FinField.zero_mul c]; rfl
    · dsimp [f16ScaleF2]; exact (FinField.one_mul _).symm
  rw [hscale]
  change FinField.mul (FinField.mul (FinField.mul (FinField.mul (f16Phi r bu) (f16Psi r bv)) (f16Chi r bw))
           (f16Coord (0 : Fin 4) (f16Mul (f16Out r) bs))) (T iu jv kw ls) =
         FinField.mul (f16Coord (0 : Fin 4) (f16Mul (f16Out r) bs))
           (FinField.mul (f16Chi r bw) (FinField.mul (f16Psi r bv) (FinField.mul (f16Phi r bu) (T iu jv kw ls))))
  cases f16Phi r bu <;> cases f16Psi r bv <;> cases f16Chi r bw <;>
    cases f16Coord (0 : Fin 4) (f16Mul (f16Out r) bs) <;> cases T iu jv kw ls <;> rfl

/-- Exact Analytic-Rank Extension Bound (Claim 2, Eq. 61, cleared-denominator Nat form):
    16^(nx+ny+nz) * |Z_{F_2}(T)|^24 <= (2^(nx+ny+nz))^24 * |Z_{F_16}(extF2ToF16 T)|
    (equivalently beta_{F_16}(T_K) >= beta_{F_2}(T)^24, i.e. a_{F_16}(T_K) <= 6 * a_{F_2}(T)!). -/
theorem analytic_rank_ext_f16_nat {nx ny nz nw : Nat} (T : Tensor4 F2 nx ny nz nw) :
    16 ^ (nx + ny + nz) * (zeroCountT4 T) ^ 24 ≤
    (2 ^ (nx + ny + nz)) ^ 24 * zeroCountT4 (extF2ToF16 T) := by
  have hpb := zeroCountT4_pullback4 (directSumPowT4 T 24)
    (phiPullMat nx) (psiPullMat ny) (chiPullMat nz) (lamPullMat nw)
  rw [← lambdaExtT4_eq_pullback_directSum24 T, zeroCountT4_lambdaExt_eq_ext T,
      zeroCountT4_directSumPow T 24] at hpb
  have hq : FinField.q F2 = 2 := rfl
  rw [hq] at hpb
  have h16 : 2 ^ (nx * 4 + ny * 4 + nz * 4) = 16 ^ (nx + ny + nz) := by
    have he : nx * 4 + ny * 4 + nz * 4 = 4 * (nx + ny + nz) := by omega
    rw [he, Nat.pow_mul]
  have h24 : 2 ^ (24 * nx + 24 * ny + 24 * nz) = (2 ^ (nx + ny + nz)) ^ 24 := by
    have he : 24 * nx + 24 * ny + 24 * nz = (nx + ny + nz) * 24 := by omega
    rw [he, Nat.pow_mul]
  rw [h16, h24] at hpb
  exact hpb

/-! ### 5. Grand Theorem B2 over F_2: pr_{F_2}(T_4) <= 2736 * a_{F_2}(T_4) -/

/-- Pure-Nat Closure of Grand Theorem B2 Part 2:
    From the F_16 partition-rank bound HasPR4 (extF2ToF16 T) r with
      |Z_{F_16}(T_K)|^{114} * 16^r <= (16^{nx+ny+nz})^{114},
    coordinate-restriction descent (pr <= 4*r) + rank-24 analytic-rank extension bound
    (beta_{F_16}(T_K) >= beta_{F_2}(T)^{24}) immediately imply:
      ∃ pr, HasPR4 T pr ∧ |Z_{F_2}(T)|^{2736} * 2^{pr} <= (2^{nx+ny+nz})^{2736}
    (equivalently pr_{F_2}(T) <= 4 * 114 * 6 * a_{F_2}(T) = 2736 * a_{F_2}(T)!). -/
theorem order4_f2_descent_closure {nx ny nz nw r : Nat} (T : Tensor4 F2 nx ny nz nw)
    (hpr_f16 : HasPR4 (extF2ToF16 T) r)
    (har_f16 : (zeroCountT4 (extF2ToF16 T)) ^ 114 * 16 ^ r ≤ (16 ^ (nx + ny + nz)) ^ 114) :
    ∃ pr : Nat, HasPR4 T pr ∧
      (zeroCountT4 T) ^ 2736 * 2 ^ pr ≤ (2 ^ (nx + ny + nz)) ^ 2736 := by
  refine ⟨4 * r, pr4_descent_f16_to_f2 hpr_f16, ?_⟩
  have hgo : ∀ (k M2 M16 Z2 Z16 : Nat),
      24 * 114 = k →
      0 < M16 →
      M16 * Z2 ^ 24 ≤ M2 ^ 24 * Z16 →
      Z16 ^ 114 * 16 ^ r ≤ M16 ^ 114 →
      Z2 ^ k * 2 ^ (4 * r) ≤ M2 ^ k := by
    intro k M2 M16 Z2 Z16 hk hM16 hext har
    have hM16_pos : 0 < M16 ^ 114 := Nat.pow_pos hM16
    have hext114 : (M16 * Z2 ^ 24) ^ 114 ≤ (M2 ^ 24 * Z16) ^ 114 := Nat.pow_le_pow_left hext 114
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul Z2 24 114, ← Nat.pow_mul M2 24 114, hk] at hext114
    have h2pow : 2 ^ (4 * r) = 16 ^ r := by rw [Nat.pow_mul]
    have hmul : M16 ^ 114 * (Z2 ^ k * 2 ^ (4 * r)) ≤ M16 ^ 114 * M2 ^ k := by
      have s1 : M16 ^ 114 * (Z2 ^ k * 2 ^ (4 * r)) = (M16 ^ 114 * Z2 ^ k) * 16 ^ r := by
        rw [h2pow, Nat.mul_assoc]
      have s2 : (M16 ^ 114 * Z2 ^ k) * 16 ^ r ≤ (M2 ^ k * Z16 ^ 114) * 16 ^ r :=
        Nat.mul_le_mul_right (16 ^ r) hext114
      have s3 : (M2 ^ k * Z16 ^ 114) * 16 ^ r = M2 ^ k * (Z16 ^ 114 * 16 ^ r) := Nat.mul_assoc _ _ _
      have s4 : M2 ^ k * (Z16 ^ 114 * 16 ^ r) ≤ M2 ^ k * M16 ^ 114 := Nat.mul_le_mul_left (M2 ^ k) har
      have s5 : M2 ^ k * M16 ^ 114 = M16 ^ 114 * M2 ^ k := Nat.mul_comm _ _
      exact s1 ▸ s5 ▸ Nat.le_trans s2 (s3 ▸ s4)
    exact Nat.le_of_mul_le_mul_left hmul hM16_pos
  exact hgo 2736 (2 ^ (nx + ny + nz)) (16 ^ (nx + ny + nz)) (zeroCountT4 T) (zeroCountT4 (extF2ToF16 T))
    (by decide) (Nat.pow_pos (by omega)) (analytic_rank_ext_f16_nat T) har_f16

/-- End-to-End Chained Grand Theorem B2 over F_2 (conditional on the F_16 one-step Schur contraction):
    pr_{F_2}(T) <= 2736 * a_{F_2}(T) in exact cleared-denominator Nat form. -/
theorem order4_f2_pr_le_2736_ar_nat {nx ny nz nw : Nat}
    (hstep_f16 : ∀ S : Tensor4 F16 nx ny nz nw,
      zeroCountT4 S < 16 ^ (nx + ny + nz) →
      ∃ (K : Nat) (S' : Tensor4 F16 nx ny nz nw),
        HasPR4 (t4Sub S S') K ∧
        16 ^ K * (zeroCountT4 S) ^ 114 < (zeroCountT4 S') ^ 114)
    (T : Tensor4 F2 nx ny nz nw) :
    ∃ pr : Nat, HasPR4 T pr ∧
      (zeroCountT4 T) ^ 2736 * 2 ^ pr ≤ (2 ^ (nx + ny + nz)) ^ 2736 := by
  have hf16 := order4_f16_wf_induction hstep_f16
    (fun S hfull => hasPR4_zero_of_full_zeroCount S hfull) (extF2ToF16 T)
  rcases hf16 with ⟨r, hpr_f16, har_f16⟩
  exact order4_f2_descent_closure T hpr_f16 har_f16

end LowCharRank
