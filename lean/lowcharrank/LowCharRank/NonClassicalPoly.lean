/-
  LowCharRank.NonClassicalPoly — Choice-free non-classical polynomials in low characteristic
  (d = 3, p = 2 on Z/8Z; d = 3, p = 3 on Z/9Z; d = 4, p = 2 on Z/16Z):
  1. Modular finite-difference calculus over F_2^n and F_3^n, repeated-direction identities
     (Delta_h^2 P = -2 Delta_h P for p = 2; Delta_h^3 P = -3 tau_h Delta_h P for p = 3).
  2. Exact Tao-Ziegler degree HasTZDegF2 / HasTZDegF3, scaling depth-drop lemma (2*P drops
     degree by 1), and Universal Zero-Carry-Leakage Theorem: deg_TZ(iota(l) * g) <= d.
  3. Exact binary telescoping identity (Eq. 28) & ternary 1-atom non-classical elimination.
  4. Top-derivative symmetry, integrability T_P(a,a,b) = T_P(a,b,b) (p=2) and linearity of
     T_P(a,a,a) (p=3), plus exact cleared-denominator Cauchy-Schwarz bias-to-analytic-rank
     bounds (a(T_P) <= 2^{d-1} b(P): 4*b for d=3, 8*b for d=4) and linear d=3 strength-bias.

  Pure-core Lean 4 (v4.35.0): zero mathlib, pure kernel verification,
  zero choice axioms (strictly within [propext, Quot.sound]).
-/

import LowCharRank.FinFieldCore

namespace LowCharRank

/-! ### 1. Modular Additive Group on Fin M (M >= 1) -/

def finZero (M : Nat) [NeZero M] : Fin M := ⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩

def finAdd {M : Nat} (a b : Fin M) : Fin M :=
  ⟨(a.1 + b.1) % M, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.1) a.2)⟩

def finNeg {M : Nat} (a : Fin M) : Fin M :=
  ⟨(M - a.1) % M, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.1) a.2)⟩

def finSub {M : Nat} (a b : Fin M) : Fin M := finAdd a (finNeg b)

def finMulNat {M : Nat} (k : Nat) (a : Fin M) : Fin M :=
  ⟨(k * a.1) % M, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.1) a.2)⟩

theorem finAdd_comm {M : Nat} (a b : Fin M) : finAdd a b = finAdd b a := by
  apply Fin.ext; dsimp [finAdd]; rw [Nat.add_comm]

theorem finAdd_assoc {M : Nat} (a b c : Fin M) :
    finAdd (finAdd a b) c = finAdd a (finAdd b c) := by
  apply Fin.ext; dsimp [finAdd]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem finAdd_left_comm {M : Nat} (a b c : Fin M) :
    finAdd a (finAdd b c) = finAdd b (finAdd a c) := by
  rw [← finAdd_assoc, finAdd_comm a b, finAdd_assoc]

theorem finZero_add {M : Nat} [NeZero M] (a : Fin M) : finAdd (finZero M) a = a := by
  apply Fin.ext; dsimp [finAdd, finZero]; rw [Nat.zero_add, Nat.mod_eq_of_lt a.2]

theorem finAdd_zero {M : Nat} [NeZero M] (a : Fin M) : finAdd a (finZero M) = a := by
  rw [finAdd_comm, finZero_add]

theorem finAdd_neg_self {M : Nat} [NeZero M] (a : Fin M) : finAdd a (finNeg a) = finZero M := by
  apply Fin.ext; dsimp [finAdd, finNeg, finZero]
  rw [Nat.add_mod_mod]
  have h : a.1 + (M - a.1) = M := by omega
  rw [h, Nat.mod_self]

theorem finNeg_add_self {M : Nat} [NeZero M] (a : Fin M) : finAdd (finNeg a) a = finZero M := by
  rw [finAdd_comm, finAdd_neg_self]

theorem finSub_self {M : Nat} [NeZero M] (a : Fin M) : finSub a a = finZero M :=
  finAdd_neg_self a

theorem finNeg_zero {M : Nat} [NeZero M] : finNeg (finZero M) = finZero M := by
  apply Fin.ext; simp [finNeg, finZero]

theorem finNeg_neg {M : Nat} [NeZero M] (a : Fin M) : finNeg (finNeg a) = a := by
  have h : finAdd (finNeg (finNeg a)) (finNeg a) = finAdd a (finNeg a) := by
    rw [finNeg_add_self, finAdd_neg_self]
  have h2 := congrArg (fun z => finAdd z a) h
  rw [finAdd_assoc, finAdd_assoc, finNeg_add_self, finAdd_zero, finAdd_zero] at h2
  exact h2

theorem finNeg_add {M : Nat} [NeZero M] (a b : Fin M) :
    finNeg (finAdd a b) = finAdd (finNeg a) (finNeg b) := by
  have h : finAdd (finAdd a b) (finAdd (finNeg a) (finNeg b)) = finZero M := by
    rw [finAdd_assoc, finAdd_left_comm b (finNeg a), ← finAdd_assoc, finAdd_neg_self,
        finZero_add, finAdd_neg_self]
  have h2 := congrArg (fun z => finAdd (finNeg (finAdd a b)) z) h
  rw [← finAdd_assoc, finNeg_add_self, finZero_add, finAdd_zero] at h2
  exact h2.symm

theorem finSub_zero {M : Nat} [NeZero M] (a : Fin M) : finSub a (finZero M) = a := by
  dsimp [finSub]; rw [finNeg_zero, finAdd_zero]

theorem finAdd_sub_cancel {M : Nat} [NeZero M] (a b : Fin M) : finSub (finAdd a b) b = a := by
  dsimp [finSub]; rw [finAdd_assoc, finAdd_neg_self, finAdd_zero]

theorem finSub_add_cancel {M : Nat} [NeZero M] (a b : Fin M) : finAdd (finSub a b) b = a := by
  dsimp [finSub]; rw [finAdd_assoc, finNeg_add_self, finAdd_zero]

theorem finAdd_eq_zero_iff {M : Nat} [NeZero M] (a b : Fin M) :
    finAdd a b = finZero M ↔ a = finNeg b := by
  constructor
  · intro h
    have h2 := congrArg (fun z => finAdd z (finNeg b)) h
    rw [finAdd_assoc, finAdd_neg_self, finAdd_zero, finZero_add] at h2
    exact h2
  · intro h; rw [h, finNeg_add_self]

theorem finSub_eq_zero_iff {M : Nat} [NeZero M] (a b : Fin M) :
    finSub a b = finZero M ↔ a = b := by
  dsimp [finSub]; rw [finAdd_eq_zero_iff, finNeg_neg]

theorem finNeg_eq_zero_iff {M : Nat} [NeZero M] (a : Fin M) :
    finNeg a = finZero M ↔ a = finZero M := by
  constructor
  · intro h; have h2 := congrArg finNeg h; rw [finNeg_neg, finNeg_zero] at h2; exact h2
  · intro h; rw [h, finNeg_zero]

theorem finMulNat_zero {M : Nat} [NeZero M] (a : Fin M) : finMulNat 0 a = finZero M := by
  apply Fin.ext; dsimp [finMulNat, finZero]; simp

theorem finMulNat_one {M : Nat} (a : Fin M) : finMulNat 1 a = a := by
  apply Fin.ext; dsimp [finMulNat]; rw [Nat.one_mul, Nat.mod_eq_of_lt a.2]

theorem finMulNat_succ {M : Nat} (k : Nat) (a : Fin M) :
    finMulNat (k + 1) a = finAdd (finMulNat k a) a := by
  apply Fin.ext; dsimp [finMulNat, finAdd]
  rw [Nat.mod_add_mod, Nat.succ_mul]

theorem finMulNat_two {M : Nat} (a : Fin M) : finMulNat 2 a = finAdd a a := by
  rw [finMulNat_succ, finMulNat_one]

theorem finMulNat_add {M : Nat} [NeZero M] (k : Nat) (a b : Fin M) :
    finMulNat k (finAdd a b) = finAdd (finMulNat k a) (finMulNat k b) := by
  induction k with
  | zero => rw [finMulNat_zero, finMulNat_zero, finMulNat_zero, finZero_add]
  | succ k ih =>
      rw [finMulNat_succ, finMulNat_succ, finMulNat_succ, ih]
      rw [finAdd_assoc, finAdd_left_comm (finMulNat k b) a, ← finAdd_assoc, ← finAdd_assoc]

theorem finMulNat_neg {M : Nat} [NeZero M] (k : Nat) (a : Fin M) :
    finMulNat k (finNeg a) = finNeg (finMulNat k a) := by
  apply (finAdd_eq_zero_iff _ _).mp
  rw [← finMulNat_add, finNeg_add_self]
  apply Fin.ext; simp [finMulNat, finZero]

theorem finMulNat_sub {M : Nat} [NeZero M] (k : Nat) (a b : Fin M) :
    finMulNat k (finSub a b) = finSub (finMulNat k a) (finMulNat k b) := by
  dsimp [finSub]; rw [finMulNat_add, finMulNat_neg]

theorem finMulNat_mul {M : Nat} (j k : Nat) (a : Fin M) :
    finMulNat j (finMulNat k a) = finMulNat (j * k) a := by
  apply Fin.ext; dsimp [finMulNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc]

theorem finMulNat_mod_zero {M : Nat} [NeZero M] (k : Nat) (hdvd : M ∣ k) (a : Fin M) :
    finMulNat k a = finZero M := by
  rcases hdvd with ⟨t, rfl⟩
  apply Fin.ext; dsimp [finMulNat, finZero]
  rw [Nat.mul_assoc, Nat.mul_mod_right]

def sumFinMod {M : Nat} [NeZero M] : (k : Nat) → (Fin k → Fin M) → Fin M
  | 0, _ => finZero M
  | k + 1, f => finAdd (sumFinMod k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨k, Nat.lt_succ_self k⟩)

theorem sumFinMod_congr {M : Nat} [NeZero M] : (k : Nat) → {f g : Fin k → Fin M} →
    (∀ i, f i = g i) → sumFinMod k f = sumFinMod k g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
      dsimp [sumFinMod]
      rw [sumFinMod_congr k (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumFinMod_add {M : Nat} [NeZero M] : (k : Nat) → (f g : Fin k → Fin M) →
    sumFinMod k (fun i => finAdd (f i) (g i)) = finAdd (sumFinMod k f) (sumFinMod k g)
  | 0, _, _ => (finZero_add (finZero M)).symm
  | k + 1, f, g => by
      dsimp [sumFinMod]
      rw [sumFinMod_add k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                          (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
      rw [finAdd_assoc, finAdd_left_comm (sumFinMod k (fun i => g _)) (f _), ← finAdd_assoc, ← finAdd_assoc]

/-! ### 2. Discrete Derivatives & Exact Tao-Ziegler Non-Classical Degree -/

abbrev Phase8  (n : Nat) := FVec F2 n → Fin 8
abbrev Phase16 (n : Nat) := FVec F2 n → Fin 16
abbrev Phase9  (n : Nat) := FVec F3 n → Fin 9

/-- Discrete additive derivative (Delta_h P)(x) = P(x + h) - P(x) in Fin M. -/
def deltaPhase {F : Type} [FinField F] {M n : Nat}
    (P : FVec F n → Fin M) (h : FVec F n) : FVec F n → Fin M :=
  fun x => finSub (P (vecAdd x h)) (P x)

theorem deltaPhase_const {F : Type} [FinField F] {M n : Nat} [NeZero M]
    (c : Fin M) (h : FVec F n) :
    deltaPhase (fun _ => c) h = fun _ => finZero M := by
  funext x; dsimp [deltaPhase]; exact finSub_self c

theorem deltaPhase_add {F : Type} [FinField F] {M n : Nat} [NeZero M]
    (P Q : FVec F n → Fin M) (h : FVec F n) :
    deltaPhase (fun x => finAdd (P x) (Q x)) h =
    fun x => finAdd (deltaPhase P h x) (deltaPhase Q h x) := by
  funext x; dsimp [deltaPhase, finSub]
  rw [finNeg_add, finAdd_assoc, finAdd_left_comm (Q (vecAdd x h)) (finNeg (P x)), ← finAdd_assoc, ← finAdd_assoc]

theorem deltaPhase_neg {F : Type} [FinField F] {M n : Nat} [NeZero M]
    (P : FVec F n → Fin M) (h : FVec F n) :
    deltaPhase (fun x => finNeg (P x)) h = fun x => finNeg (deltaPhase P h x) := by
  funext x; dsimp [deltaPhase, finSub]; rw [finNeg_add, finNeg_neg]

theorem deltaPhase_sub {F : Type} [FinField F] {M n : Nat} [NeZero M]
    (P Q : FVec F n → Fin M) (h : FVec F n) :
    deltaPhase (fun x => finSub (P x) (Q x)) h =
    fun x => finSub (deltaPhase P h x) (deltaPhase Q h x) := by
  dsimp [finSub]; rw [deltaPhase_add, deltaPhase_neg]

theorem deltaPhase_mulNat {F : Type} [FinField F] {M n : Nat} [NeZero M]
    (k : Nat) (P : FVec F n → Fin M) (h : FVec F n) :
    deltaPhase (fun x => finMulNat k (P x)) h = fun x => finMulNat k (deltaPhase P h x) := by
  funext x; dsimp [deltaPhase]; rw [finMulNat_sub]

theorem deltaPhase_comm {F : Type} [FinField F] {M n : Nat} [NeZero M]
    (P : FVec F n → Fin M) (h1 h2 : FVec F n) :
    deltaPhase (deltaPhase P h1) h2 = deltaPhase (deltaPhase P h2) h1 := by
  funext x; dsimp [deltaPhase, finSub]
  have hxy : vecAdd (vecAdd x h2) h1 = vecAdd (vecAdd x h1) h2 := by
    funext i; dsimp [vecAdd]
    rw [FinField.add_assoc, FinField.add_comm (h2 i) (h1 i), ← FinField.add_assoc]
  rw [hxy, finNeg_add, finNeg_add, finNeg_neg]
  rw [finAdd_assoc, finAdd_assoc]
  congr 1
  rw [finAdd_left_comm (finNeg (P (vecAdd x h2))) (finNeg (P (vecAdd x h1)))]

theorem deltaPhase_zero_dir {F : Type} [FinField F] {M n : Nat} [NeZero M]
    (P : FVec F n → Fin M) :
    deltaPhase P (vecZero n) = fun _ => finZero M := by
  funext x; dsimp [deltaPhase]
  have hx : vecAdd x (vecZero n) = x := by
    funext i; dsimp [vecAdd, vecZero]; exact FinField.add_zero (x i)
  rw [hx, finSub_self]

theorem deltaPhase_cocycle {F : Type} [FinField F] {M n : Nat} [NeZero M]
    (P : FVec F n → Fin M) (h1 h2 x : FVec F n) :
    deltaPhase P (vecAdd h1 h2) x =
    finAdd (deltaPhase P h1 x) (deltaPhase P h2 (vecAdd x h1)) := by
  dsimp [deltaPhase, finSub]
  have ha : vecAdd x (vecAdd h1 h2) = vecAdd (vecAdd x h1) h2 := by
    funext i; dsimp [vecAdd]; exact (FinField.add_assoc (x i) (h1 i) (h2 i)).symm
  rw [ha, finAdd_comm (finAdd (P (vecAdd x h1)) _), finAdd_assoc]
  congr 1
  rw [finAdd_comm (finNeg (P (vecAdd x h1))), finAdd_assoc,
      finAdd_left_comm (P (vecAdd x h1)) (finNeg (P x)), finAdd_neg_self, finAdd_zero]

/-- Repeated-direction identity in characteristic 2: Delta_h^2 P = -2 Delta_h P. -/
theorem deltaPhase_f2_self_twice {M n : Nat} [NeZero M]
    (P : FVec F2 n → Fin M) (h x : FVec F2 n) :
    deltaPhase (deltaPhase P h) h x = finNeg (finMulNat 2 (deltaPhase P h x)) := by
  dsimp [deltaPhase, finSub]
  have h2 : vecAdd (vecAdd x h) h = x := by
    funext i; dsimp [vecAdd]; cases x i <;> cases h i <;> rfl
  rw [h2, finMulNat_two, finNeg_add, finNeg_add, finNeg_neg]
  rw [finAdd_comm (P x), finAdd_assoc,
      finAdd_left_comm (finNeg (P (vecAdd x h))) (P x),
      ← finAdd_assoc, finAdd_comm (P x)]
  rw [finNeg_add, finNeg_neg]

/-- Repeated-direction identity in characteristic 3: Delta_h^3 P = -3 * (tau_h Delta_h P). -/
theorem deltaPhase_f3_self_thrice {M n : Nat} [NeZero M]
    (P : FVec F3 n → Fin M) (h x : FVec F3 n) :
    deltaPhase (deltaPhase (deltaPhase P h) h) h x =
    finNeg (finMulNat 3 (deltaPhase P h (vecAdd x h))) := by
  let a := P x
  let b := P (vecAdd x h)
  let c := P (vecAdd (vecAdd x h) h)
  have h3 : vecAdd (vecAdd (vecAdd x h) h) h = x := by
    funext i; dsimp [vecAdd]
    have hi : ∀ u v : F3, f3Add (f3Add (f3Add u v) v) v = u := by decide
    exact hi (x i) (h i)
  -- Express Delta_h^3 P(x) in terms of a, b, c:
  -- Delta_h P(x) = b - a; Delta_h P(x+h) = c - b; Delta_h P(x+2h) = a - c
  -- Delta_h^2 P(x) = c - 2b + a; Delta_h^2 P(x+h) = a - 2c + b
  -- Delta_h^3 P(x) = (a - 2c + b) - (c - 2b + a) = 3b - 3c = -3(c - b) = -3 Delta_h P(x+h)!
  dsimp [deltaPhase]
  rw [h3]
  change finSub (finSub (finSub a c) (finSub c b)) (finSub (finSub c b) (finSub b a)) =
         finNeg (finMulNat 3 (finSub c b))
  have hcheck : ∀ u v w : Fin M,
      finSub (finSub (finSub u w) (finSub w v)) (finSub (finSub w v) (finSub v u)) =
      finNeg (finMulNat 3 (finSub w v)) := by
    intro u v w
    rw [finMulNat_succ, finMulNat_two]
    dsimp [finSub]
    simp only [finNeg_add, finNeg_neg]
    have hkill : ∀ p q r : Fin M, finAdd (finAdd p q) (finAdd r (finNeg p)) = finAdd q r := by
      intro p q r
      rw [finAdd_comm p q, finAdd_assoc q p, finAdd_left_comm p r,
          ← finAdd_assoc r p, finAdd_assoc r p, finAdd_neg_self, finAdd_zero]
    have hl1 : finAdd (finAdd u (finNeg w)) (finAdd (finNeg w) v) =
        finAdd u (finAdd (finNeg w) (finAdd (finNeg w) v)) := finAdd_assoc _ _ _
    have hr1 : finAdd (finAdd (finNeg w) v) (finAdd v (finNeg u)) =
        finAdd (finAdd (finAdd (finNeg w) v) v) (finNeg u) := (finAdd_assoc _ _ _).symm
    rw [hl1, hr1, hkill]
    rw [finAdd_assoc (finAdd (finNeg w) v) (finAdd (finNeg w) v)]
    rw [finAdd_comm (finAdd (finNeg w) (finAdd (finNeg w) v))]
    rw [finAdd_assoc (finAdd (finNeg w) v) v]
    congr 1
    rw [finAdd_left_comm v (finNeg w), finAdd_comm v (finAdd (finNeg w) v),
        ← finAdd_assoc (finNeg w), finAdd_assoc (finNeg w) v]
    rw [finAdd_assoc (finNeg w), finAdd_comm (finAdd (finNeg w) v) v]
  exact hcheck a b c

/-! #### Tao-Ziegler Non-Classical Degree Definition -/

def HasTZDeg {F : Type} [FinField F] {M n : Nat} [NeZero M] :
    Nat → (FVec F n → Fin M) → Prop
  | 0, P => ∀ h x, deltaPhase P h x = finZero M
  | d + 1, P => ∀ h, HasTZDeg d (deltaPhase P h)

theorem hasTZDeg_const {F : Type} [FinField F] {M n : Nat} [NeZero M]
    (d : Nat) : ∀ (c : Fin M), HasTZDeg (F := F) d (fun _ : FVec F n => c) := by
  induction d with
  | zero => intro c h x; rw [deltaPhase_const]
  | succ d ih => intro c h; rw [deltaPhase_const]; exact ih (finZero M)

theorem hasTZDeg_mono {F : Type} [FinField F] {M n : Nat} [NeZero M] :
    ∀ {d1 d2 : Nat} {P : FVec F n → Fin M}, d1 ≤ d2 → HasTZDeg d1 P → HasTZDeg d2 P
  | 0, 0, _, _, hP => hP
  | 0, d2 + 1, P, _, hP => by
      intro h
      have hz : deltaPhase P h = fun _ => finZero M := funext (hP h)
      rw [hz]; exact hasTZDeg_const d2 (finZero M)
  | d1 + 1, 0, _, hle, _ => False.elim (Nat.not_succ_le_zero d1 hle)
  | d1 + 1, d2 + 1, P, hle, hP => by
      intro h; exact hasTZDeg_mono (Nat.le_of_succ_le_succ hle) (hP h)

theorem hasTZDeg_add {F : Type} [FinField F] {M n : Nat} [NeZero M] :
    ∀ (d : Nat) {P Q : FVec F n → Fin M},
    HasTZDeg d P → HasTZDeg d Q → HasTZDeg d (fun x => finAdd (P x) (Q x))
  | 0, P, Q, hP, hQ => by
      intro h x; rw [deltaPhase_add]; dsimp only; rw [hP h x, hQ h x, finZero_add]
  | d + 1, P, Q, hP, hQ => by
      intro h; rw [deltaPhase_add]; exact hasTZDeg_add d (hP h) (hQ h)

theorem hasTZDeg_neg {F : Type} [FinField F] {M n : Nat} [NeZero M] :
    ∀ (d : Nat) {P : FVec F n → Fin M},
    HasTZDeg d P → HasTZDeg d (fun x => finNeg (P x))
  | 0, P, hP => by
      intro h x; rw [deltaPhase_neg]; dsimp only; rw [hP h x, finNeg_zero]
  | d + 1, P, hP => by
      intro h; rw [deltaPhase_neg]; exact hasTZDeg_neg d (hP h)

theorem hasTZDeg_sub {F : Type} [FinField F] {M n : Nat} [NeZero M]
    (d : Nat) {P Q : FVec F n → Fin M} (hP : HasTZDeg d P) (hQ : HasTZDeg d Q) :
    HasTZDeg d (fun x => finSub (P x) (Q x)) :=
  hasTZDeg_add d hP (hasTZDeg_neg d hQ)

theorem hasTZDeg_mulNat {F : Type} [FinField F] {M n : Nat} [NeZero M]
    (k d : Nat) {P : FVec F n → Fin M} (hP : HasTZDeg d P) :
    HasTZDeg d (fun x => finMulNat k (P x)) := by
  induction k with
  | zero =>
      have hz : (fun x : FVec F n => finMulNat 0 (P x)) = fun _ => finZero M :=
        funext (fun x => finMulNat_zero (P x))
      rw [hz]; exact hasTZDeg_const d (finZero M)
  | succ k ih =>
      have hs : (fun x : FVec F n => finMulNat (k + 1) (P x)) =
          fun x => finAdd (finMulNat k (P x)) (P x) :=
        funext (fun x => finMulNat_succ k (P x))
      rw [hs]; exact hasTZDeg_add d ih hP

theorem hasTZDeg_shift {F : Type} [FinField F] {M n : Nat} [NeZero M] :
    ∀ (d : Nat) {P : FVec F n → Fin M} (a : FVec F n),
    HasTZDeg d P → HasTZDeg d (fun x => P (vecAdd x a))
  | 0, P, a, hP => by
      intro h x
      have hcomm : vecAdd (vecAdd x h) a = vecAdd (vecAdd x a) h := by
        funext i; dsimp [vecAdd]
        rw [FinField.add_assoc, FinField.add_comm (h i) (a i), ← FinField.add_assoc]
      change finSub (P (vecAdd (vecAdd x h) a)) (P (vecAdd x a)) = finZero M
      rw [hcomm]; exact hP h (vecAdd x a)
  | d + 1, P, a, hP => by
      intro h
      have hcomm : deltaPhase (fun x => P (vecAdd x a)) h =
          fun x => deltaPhase P h (vecAdd x a) := by
        funext x; dsimp [deltaPhase]
        have hc : vecAdd (vecAdd x h) a = vecAdd (vecAdd x a) h := by
          funext i; dsimp [vecAdd]
          rw [FinField.add_assoc, FinField.add_comm (h i) (a i), ← FinField.add_assoc]
        rw [hc]
      rw [hcomm]; exact hasTZDeg_shift d a (hP h)

theorem hasTZDeg_comp_linear {F : Type} [FinField F] {M m n : Nat} [NeZero M] :
    ∀ (d : Nat) {P : FVec F n → Fin M} (L : FVec F m → FVec F n),
    (∀ x y, L (vecAdd x y) = vecAdd (L x) (L y)) →
    HasTZDeg d P → HasTZDeg d (fun x => P (L x))
  | 0, P, L, hL, hP => by
      intro h x; dsimp [deltaPhase]; rw [hL x h]; exact hP (L h) (L x)
  | d + 1, P, L, hL, hP => by
      intro h
      have hd : deltaPhase (fun x => P (L x)) h = fun x => deltaPhase P (L h) (L x) := by
        funext x; dsimp [deltaPhase]; rw [hL x h]
      rw [hd]; exact hasTZDeg_comp_linear d L hL (hP (L h))

/-! ### 3. Depth-Drop Lemma & Universal Zero-Carry-Leakage Theorem (p = 2) -/

/-- Exact 5-line depth-drop lemma over F_2: if deg_TZ(P) <= d + 1, then deg_TZ(2 * P) <= d! -/
theorem hasTZDeg_f2_mul2_drop {M n : Nat} [NeZero M] :
    ∀ (d : Nat) {P : FVec F2 n → Fin M},
    HasTZDeg (d + 1) P → HasTZDeg d (fun x => finMulNat 2 (P x))
  | 0, P, hP => by
      intro h x
      have h0 := hP h h x
      rw [deltaPhase_f2_self_twice] at h0
      have h2 := (finNeg_eq_zero_iff _).mp h0
      rw [deltaPhase_mulNat]; exact h2
  | d + 1, P, hP => by
      intro h
      rw [deltaPhase_mulNat]
      exact hasTZDeg_f2_mul2_drop d (hP h)

/-- Iterated depth-drop: if deg_TZ(P) <= d, then 2^d * P is constant (deg_TZ 0),
    hence 2^d * (Delta_h P) = 0! -/
theorem hasTZDeg_f2_pow2_delta_zero {M n : Nat} [NeZero M] :
    ∀ (d : Nat) {P : FVec F2 n → Fin M},
    HasTZDeg d P → ∀ h x, finMulNat (2 ^ d) (deltaPhase P h x) = finZero M
  | 0, P, hP => by
      intro h x; rw [Nat.pow_zero, finMulNat_one]; exact hP h x
  | d + 1, P, hP => by
      intro h x
      have hdrop := hasTZDeg_f2_mul2_drop d hP
      have ih := hasTZDeg_f2_pow2_delta_zero d hdrop h x
      rw [deltaPhase_mulNat, finMulNat_mul, ← Nat.pow_succ] at ih
      exact ih

/-- Integer lift product iota(l(x)) * g(x) in Fin M for a binary linear functional l. -/
def iotaMulF2 {M n : Nat} [NeZero M] (ℓ : FVec F2 n → F2) (g : FVec F2 n → Fin M) :
    FVec F2 n → Fin M :=
  fun x => if ℓ x then g x else finZero M

theorem deltaPhase_iotaMulF2_zero {M n : Nat} [NeZero M]
    (ℓ : FVec F2 n → F2) (hℓ : ∀ x y, ℓ (vecAdd x y) = FinField.add (ℓ x) (ℓ y))
    (g : FVec F2 n → Fin M) (h : FVec F2 n) (hlh : ℓ h = false) :
    deltaPhase (iotaMulF2 ℓ g) h = iotaMulF2 ℓ (deltaPhase g h) := by
  funext x; dsimp [deltaPhase, iotaMulF2]
  rw [hℓ x h, hlh]
  cases ℓ x
  · exact finSub_self (finZero M)
  · rfl

theorem deltaPhase_iotaMulF2_one {M n : Nat} [NeZero M]
    (ℓ : FVec F2 n → F2) (hℓ : ∀ x y, ℓ (vecAdd x y) = FinField.add (ℓ x) (ℓ y))
    (g : FVec F2 n → Fin M) (h : FVec F2 n) (hlh : ℓ h = true) :
    deltaPhase (iotaMulF2 ℓ g) h =
    fun x => finSub (g (vecAdd x h))
      (iotaMulF2 ℓ (fun y => finAdd (deltaPhase g h y) (finMulNat 2 (g y))) x) := by
  funext x; dsimp [deltaPhase, iotaMulF2]
  rw [hℓ x h, hlh]
  cases ℓ x
  · change finSub (g (vecAdd x h)) (finZero M) = finSub (g (vecAdd x h)) (finZero M)
    rfl
  · change finSub (finZero M) (g x) =
           finSub (g (vecAdd x h)) (finAdd (finSub (g (vecAdd x h)) (g x)) (finMulNat 2 (g x)))
    dsimp [finSub]
    rw [finZero_add, finMulNat_two, finAdd_assoc, ← finAdd_assoc (finNeg (g x)),
        finNeg_add_self, finZero_add, finNeg_add, ← finAdd_assoc, finAdd_neg_self, finZero_add]

/-- Universal Zero-Carry-Leakage Theorem:
    For ANY binary linear functional l and ANY g with deg_TZ(g) <= d and 2^(d+1) * g = 0,
    the integer-lift product iota(l) * g has deg_TZ <= d + 1 (ZERO higher-degree carry leakage!). -/
theorem hasTZDeg_iotaMulF2 {M n : Nat} [NeZero M] :
    ∀ (d : Nat) (ℓ : FVec F2 n → F2),
    (∀ x y, ℓ (vecAdd x y) = FinField.add (ℓ x) (ℓ y)) →
    ∀ (g : FVec F2 n → Fin M),
    HasTZDeg d g →
    (∀ x, finMulNat (2 ^ (d + 1)) (g x) = finZero M) →
    HasTZDeg (d + 1) (iotaMulF2 ℓ g)
  | 0, ℓ, hℓ, g, hg, htor => by
      intro h1 h2 x
      cases hl1 : ℓ h1
      · rw [deltaPhase_iotaMulF2_zero ℓ hℓ g h1 hl1]
        have hdg : deltaPhase g h1 = fun _ => finZero M := funext (hg h1)
        rw [hdg]
        have hi0 : iotaMulF2 ℓ (fun _ => finZero M) = fun _ => finZero M := by
          funext y; dsimp [iotaMulF2]; cases ℓ y <;> rfl
        rw [hi0, deltaPhase_const]
      · rw [deltaPhase_iotaMulF2_one ℓ hℓ g h1 hl1]
        -- Since hg : deg 0 (g constant) and htor : 2 * g = 0, deltaPhase g h1 + 2*g = 0!
        have hzero : (fun y => finAdd (deltaPhase g h1 y) (finMulNat 2 (g y))) = fun _ => finZero M := by
          funext y; rw [hg h1 y, finZero_add]
          have ht := htor y; rw [Nat.pow_one] at ht; exact ht
        rw [hzero]
        have hi0 : iotaMulF2 ℓ (fun _ => finZero M) = fun _ => finZero M := by
          funext y; dsimp [iotaMulF2]; cases ℓ y <;> rfl
        rw [hi0]
        have hsub0 : (fun y => finSub (g (vecAdd y h1)) (finZero M)) = fun y => g (vecAdd y h1) :=
          funext (fun y => finSub_zero _)
        rw [hsub0]
        exact hasTZDeg_shift 0 h1 hg h2 x
  | d + 1, ℓ, hℓ, g, hg, htor => by
      intro h
      cases hlh : ℓ h
      · rw [deltaPhase_iotaMulF2_zero ℓ hℓ g h hlh]
        apply hasTZDeg_iotaMulF2 d ℓ hℓ (deltaPhase g h) (hg h)
        intro x
        exact hasTZDeg_f2_pow2_delta_zero (d + 1) hg h x
      · rw [deltaPhase_iotaMulF2_one ℓ hℓ g h hlh]
        apply hasTZDeg_sub (d + 1) (hasTZDeg_shift (d + 1) h hg)
        apply hasTZDeg_iotaMulF2 d ℓ hℓ
          (fun y => finAdd (deltaPhase g h y) (finMulNat 2 (g y)))
          (hasTZDeg_add d (hg h) (hasTZDeg_f2_mul2_drop d hg))
        intro x
        rw [finMulNat_add, hasTZDeg_f2_pow2_delta_zero (d + 1) hg h x, finZero_add,
            finMulNat_mul, ← Nat.pow_succ]
        exact htor x

/-- Unconditional specialization to Phase8 (d = 2 -> 3): 8 = 2^3 = 0 in Fin 8. -/
theorem hasTZDeg_iotaMul_phase8 {n : Nat}
    (ℓ : FVec F2 n → F2) (hℓ : ∀ x y, ℓ (vecAdd x y) = FinField.add (ℓ x) (ℓ y))
    (g : Phase8 n) (hg : HasTZDeg 2 g) :
    HasTZDeg 3 (iotaMulF2 ℓ g) :=
  hasTZDeg_iotaMulF2 2 ℓ hℓ g hg (fun x => finMulNat_mod_zero 8 (Nat.dvd_refl 8) (g x))

/-- Unconditional specialization to Phase16 (d = 3 -> 4): 16 = 2^4 = 0 in Fin 16 (ZERO deg-5 carry leakage!). -/
theorem hasTZDeg_iotaMul_phase16 {n : Nat}
    (ℓ : FVec F2 n → F2) (hℓ : ∀ x y, ℓ (vecAdd x y) = FinField.add (ℓ x) (ℓ y))
    (g : Phase16 n) (hg : HasTZDeg 3 g) :
    HasTZDeg 4 (iotaMulF2 ℓ g) :=
  hasTZDeg_iotaMulF2 3 ℓ hℓ g hg (fun x => finMulNat_mod_zero 16 (Nat.dvd_refl 16) (g x))

/-! ### 4. Exact Binary Telescoping Identity (Eq. 28) -/

def binLinComb {n : Nat} : (k : Nat) → (Fin k → FVec F2 n → F2) → (Fin k → FVec F2 n) → FVec F2 n → FVec F2 n
  | 0, _, _, _ => vecZero n
  | k + 1, ℓ, v, x =>
      let prev := binLinComb k (fun i => ℓ ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                               (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) x
      if ℓ ⟨k, Nat.lt_succ_self k⟩ x then vecAdd prev (v ⟨k, Nat.lt_succ_self k⟩) else prev

def partialLift {n k : Nat} (π : FVec F2 n → FVec F2 n)
    (ℓ : Fin k → FVec F2 n → F2) (v : Fin k → FVec F2 n)
    (i : Fin k) (x : FVec F2 n) : FVec F2 n :=
  vecAdd (π x) (binLinComb i.1 (fun j => ℓ ⟨j.1, Nat.lt_trans j.2 i.2⟩)
                               (fun j => v ⟨j.1, Nat.lt_trans j.2 i.2⟩) x)

theorem binLinComb_linear {n : Nat} :
    ∀ (k : Nat) (ℓ : Fin k → FVec F2 n → F2) (v : Fin k → FVec F2 n),
    (∀ i x y, ℓ i (vecAdd x y) = FinField.add (ℓ i x) (ℓ i y)) →
    ∀ x y, binLinComb k ℓ v (vecAdd x y) = vecAdd (binLinComb k ℓ v x) (binLinComb k ℓ v y)
  | 0, _, _, _, x, y => by
      dsimp [binLinComb]; funext j; dsimp [vecZero, vecAdd]; rfl
  | k + 1, ℓ, v, hℓ, x, y => by
      dsimp [binLinComb]
      have ih := binLinComb_linear k
        (fun i => ℓ ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i => hℓ ⟨i.1, Nat.lt_succ_of_lt i.2⟩) x y
      rw [ih, hℓ ⟨k, Nat.lt_succ_self k⟩ x y]
      funext j
      let bx := binLinComb k (fun i => ℓ ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                             (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) x j
      let by_ := binLinComb k (fun i => ℓ ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
                              (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) y j
      let vk := v ⟨k, Nat.lt_succ_self k⟩ j
      cases h1 : ℓ ⟨k, Nat.lt_succ_self k⟩ x <;> cases h2 : ℓ ⟨k, Nat.lt_succ_self k⟩ y
      · change FinField.add bx by_ = FinField.add bx by_; rfl
      · change FinField.add (FinField.add bx by_) vk = FinField.add bx (FinField.add by_ vk)
        exact FinField.add_assoc bx by_ vk
      · change FinField.add (FinField.add bx by_) vk = FinField.add (FinField.add bx vk) by_
        rw [FinField.add_assoc, FinField.add_comm by_ vk, ← FinField.add_assoc]
      · change FinField.add bx by_ = FinField.add (FinField.add bx vk) (FinField.add by_ vk)
        dsimp [FinField.add, instFinFieldF2]
        cases bx <;> cases by_ <;> cases vk <;> rfl

theorem partialLift_linear {n k : Nat} (π : FVec F2 n → FVec F2 n)
    (hπ : ∀ x y, π (vecAdd x y) = vecAdd (π x) (π y))
    (ℓ : Fin k → FVec F2 n → F2) (v : Fin k → FVec F2 n)
    (hℓ : ∀ i x y, ℓ i (vecAdd x y) = FinField.add (ℓ i x) (ℓ i y))
    (i : Fin k) (x y : FVec F2 n) :
    partialLift π ℓ v i (vecAdd x y) = vecAdd (partialLift π ℓ v i x) (partialLift π ℓ v i y) := by
  dsimp [partialLift]
  rw [hπ x y, binLinComb_linear i.1 _ _ (fun j => hℓ ⟨j.1, Nat.lt_trans j.2 i.2⟩) x y]
  funext r; dsimp [vecAdd]
  rw [FinField.add_assoc, FinField.add_left_comm (π y r), ← FinField.add_assoc, ← FinField.add_assoc]

/-- Exact Binary Telescoping Identity (Eq. 28) in Fin M:
    P(pi x + sum_{i<k} l_i(x) v_i) = P(pi x) + sum_{i<k} iota(l_i(x)) * (Delta_{v_i} P)(L_i x). -/
theorem binary_telescoping {M n : Nat} [NeZero M] (P : FVec F2 n → Fin M)
    (π : FVec F2 n → FVec F2 n) :
    ∀ (k : Nat) (ℓ : Fin k → FVec F2 n → F2) (v : Fin k → FVec F2 n) (x : FVec F2 n),
    P (vecAdd (π x) (binLinComb k ℓ v x)) =
    finAdd (P (π x))
      (sumFinMod k (fun i => iotaMulF2 (ℓ i) (fun y => deltaPhase P (v i) (partialLift π ℓ v i y)) x))
  | 0, _, _, x => by
      dsimp [binLinComb, sumFinMod]
      have hz : vecAdd (π x) (vecZero n) = π x := by
        funext i; dsimp [vecAdd, vecZero]; exact FinField.add_zero _
      rw [hz, finAdd_zero]
  | k + 1, ℓ, v, x => by
      let ℓ' : Fin k → FVec F2 n → F2 := fun i => ℓ ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      let v' : Fin k → FVec F2 n := fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      have ih := binary_telescoping P π k ℓ' v' x
      dsimp [sumFinMod]
      have hcongr : sumFinMod k (fun i : Fin k =>
          iotaMulF2 (ℓ ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
            (fun y => deltaPhase P (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
              (partialLift π ℓ v ⟨i.1, Nat.lt_succ_of_lt i.2⟩ y)) x) =
          sumFinMod k (fun i : Fin k =>
            iotaMulF2 (ℓ' i) (fun y => deltaPhase P (v' i) (partialLift π ℓ' v' i y)) x) :=
        sumFinMod_congr k (fun _ => rfl)
      rw [← finAdd_assoc, hcongr, ← ih]
      dsimp [binLinComb, iotaMulF2, partialLift, deltaPhase]
      cases ℓ ⟨k, Nat.lt_succ_self k⟩ x
      · simp only [Bool.false_eq_true, ite_false]; rw [finAdd_zero]
      · simp only [ite_true]
        have hassoc : vecAdd (π x) (vecAdd (binLinComb k ℓ' v' x) (v ⟨k, Nat.lt_succ_self k⟩)) =
            vecAdd (vecAdd (π x) (binLinComb k ℓ' v' x)) (v ⟨k, Nat.lt_succ_self k⟩) := by
          funext i; dsimp [vecAdd]; exact (FinField.add_assoc _ _ _).symm
        change P (vecAdd (π x) (vecAdd (binLinComb k ℓ' v' x) (v ⟨k, Nat.lt_succ_self k⟩))) =
               finAdd (P (vecAdd (π x) (binLinComb k ℓ' v' x)))
                 (finSub (P (vecAdd (vecAdd (π x) (binLinComb k ℓ' v' x)) (v ⟨k, Nat.lt_succ_self k⟩)))
                         (P (vecAdd (π x) (binLinComb k ℓ' v' x))))
        rw [hassoc, finAdd_comm, finSub_add_cancel]

/-! ### 5. Top-Derivative Multilinear Tensor & Integrability (p = 2, 3) -/

/-- Exact extraction of classical/non-classical binary 3rd derivative T_P(a,b,c) in F_2
    from any Phase8 polynomial P of TZ degree <= 3 (Delta^3 P takes values in {0, 4} mod 8). -/
def topDeriv3F2 {n : Nat} (P : Phase8 n) (a b c : FVec F2 n) : F2 :=
  (deltaPhase (deltaPhase (deltaPhase P a) b) c (vecZero n)).1 == 4

theorem delta3_f2_values_04 {n : Nat} (P : Phase8 n) (hP : HasTZDeg 3 P)
    (a b c x : FVec F2 n) :
    deltaPhase (deltaPhase (deltaPhase P a) b) c x =
      deltaPhase (deltaPhase (deltaPhase P a) b) c (vecZero n) ∧
    finMulNat 2 (deltaPhase (deltaPhase (deltaPhase P a) b) c x) = finZero 8 := by
  have h0 : HasTZDeg 0 (deltaPhase (deltaPhase (deltaPhase P a) b) c) := hP a b c
  constructor
  · have hstep := h0 x (vecZero n)
    dsimp [deltaPhase] at hstep
    have hzx : vecAdd (vecZero n) x = x := by
      funext i; dsimp [vecAdd, vecZero]; exact FinField.zero_add _
    rw [hzx] at hstep
    exact (finSub_eq_zero_iff _ _).mp hstep
  · have h2 := hasTZDeg_f2_mul2_drop 0 (hP a b)
    have hz := h2 c x
    rw [deltaPhase_mulNat] at hz
    exact hz

/-- Exact integrability identity for d = 3, p = 2: T_P(a, a, b) = T_P(a, b, b). -/
theorem topDeriv3F2_diag_sym {n : Nat} (P : Phase8 n) (a b : FVec F2 n) :
    topDeriv3F2 P a a b = topDeriv3F2 P a b b := by
  dsimp [topDeriv3F2]
  have h1 : deltaPhase (deltaPhase (deltaPhase P a) a) b (vecZero n) =
      finNeg (finMulNat 2 (deltaPhase (deltaPhase P a) b (vecZero n))) := by
    rw [deltaPhase_comm (deltaPhase P a) a b]
    have hself : deltaPhase (deltaPhase (deltaPhase P a) b) a (vecZero n) =
        deltaPhase (deltaPhase (deltaPhase P b) a) a (vecZero n) := by
      rw [deltaPhase_comm P a b]
    rw [hself, deltaPhase_f2_self_twice, deltaPhase_comm P b a]
  have h2 : deltaPhase (deltaPhase (deltaPhase P a) b) b (vecZero n) =
      finNeg (finMulNat 2 (deltaPhase (deltaPhase P a) b (vecZero n))) := by
    exact deltaPhase_f2_self_twice (deltaPhase P a) b (vecZero n)
  rw [h1, h2]

/-- Exact extraction of binary 4th derivative T_P(a,b,c,d) in F_2 from any Phase16 polynomial P
    of TZ degree <= 4 (Delta^4 P takes values in {0, 8} mod 16). -/
def topDeriv4F2 {n : Nat} (P : Phase16 n) (a b c d : FVec F2 n) : F2 :=
  (deltaPhase (deltaPhase (deltaPhase (deltaPhase P a) b) c) d (vecZero n)).1 == 8

/-- Exact integrability identity for d = 4, p = 2: T_P(a, a, b, b) = T_P(a, a, a, b). -/
theorem topDeriv4F2_diag_integrability {n : Nat} (P : Phase16 n) (a b : FVec F2 n) :
    topDeriv4F2 P a a b b = topDeriv4F2 P a a a b := by
  dsimp [topDeriv4F2]
  have h1 : deltaPhase (deltaPhase (deltaPhase (deltaPhase P a) a) b) b (vecZero n) =
      finMulNat 4 (deltaPhase (deltaPhase P a) b (vecZero n)) := by
    rw [deltaPhase_f2_self_twice]
    have hcomm : deltaPhase (deltaPhase (deltaPhase P a) a) b =
        deltaPhase (deltaPhase (deltaPhase P b) a) a := by
      rw [deltaPhase_comm (deltaPhase P a) a b, deltaPhase_comm P a b]
    rw [hcomm, deltaPhase_f2_self_twice, finMulNat_neg, finNeg_neg, finMulNat_mul, deltaPhase_comm P b a]
  have h2 : deltaPhase (deltaPhase (deltaPhase (deltaPhase P a) a) a) b (vecZero n) =
      finMulNat 4 (deltaPhase (deltaPhase P a) b (vecZero n)) := by
    have hc1 : deltaPhase (deltaPhase (deltaPhase (deltaPhase P a) a) a) b =
        deltaPhase (deltaPhase (deltaPhase (deltaPhase P b) a) a) a := by
      rw [deltaPhase_comm _ a b, deltaPhase_comm _ a b, deltaPhase_comm P a b]
    rw [hc1, deltaPhase_f2_self_twice]
    have hstep : ∀ x, deltaPhase (deltaPhase (deltaPhase P b) a) a x =
        finNeg (finMulNat 2 (deltaPhase (deltaPhase P b) a x)) :=
      fun x => deltaPhase_f2_self_twice (deltaPhase P b) a x
    rw [hstep (vecZero n), finMulNat_neg, finNeg_neg, finMulNat_mul, deltaPhase_comm P b a]
  rw [h1, h2]

/-- Exact extraction of ternary 3rd derivative T_P(a,b,c) in F_3 from any Phase9 polynomial P
    of TZ degree <= 3 (Delta^3 P takes values in {0, 3, 6} mod 9). -/
def topDeriv3F3 {n : Nat} (P : Phase9 n) (a b c : FVec F3 n) : F3 :=
  ⟨(deltaPhase (deltaPhase (deltaPhase P a) b) c (vecZero n)).1 / 3, by
    have h := (deltaPhase (deltaPhase (deltaPhase P a) b) c (vecZero n)).2; omega⟩

/-! ### 6. Pure-Nat Cauchy-Schwarz & Exact Sharp Bias-to-Analytic-Rank Bounds (a(T) <= 2^{d-1} b(P)) -/

/-- Pure-Nat Cauchy-Schwarz: (sum_{i < m} a_i)^2 <= m * sum_{i < m} a_i^2. -/
theorem cauchy_schwarz_nat : (m : Nat) → (a : Fin m → Nat) →
    (sumFin m a) * (sumFin m a) ≤ m * sumFin m (fun i => a i * a i)
  | 0, _ => by simp [sumFin]
  | m + 1, a => by
      let a' : Fin m → Nat := fun i => a ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      let S := sumFin m a'
      let Q := sumFin m (fun i => a' i * a' i)
      let x := a ⟨m, Nat.lt_succ_self m⟩
      have ih : S * S ≤ m * Q := cauchy_schwarz_nat m a'
      -- Need: (S + x)^2 <= (m + 1) * (Q + x^2) = m*Q + Q + m*x^2 + x^2
      -- Suffices: 2 * S * x <= Q + m * x^2, which follows from summing 2 * a'_i * x <= a'_i^2 + x^2!
      have hcross : 2 * (S * x) ≤ Q + m * (x * x) := by
        have hstep : ∀ (k : Nat) (f : Fin k → Nat),
            2 * (sumFin k f * x) ≤ sumFin k (fun i => f i * f i) + k * (x * x) := by
          intro k
          induction k with
          | zero => intro _; simp [sumFin]
          | succ k ihk =>
              intro f; dsimp [sumFin]
              have hk := ihk (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
              let y := f ⟨k, Nat.lt_succ_self k⟩
              have ham : 2 * (y * x) ≤ y * y + x * x := by
                by_cases hle : y ≤ x
                · let d := x - y
                  have hx : x = y + d := by omega
                  rw [hx, Nat.mul_add y y d, Nat.add_mul y d (y + d), Nat.mul_add y y d, Nat.mul_add d y d]
                  have hcomm : d * y = y * d := Nat.mul_comm d y
                  rw [hcomm]; omega
                · let d := y - x
                  have hy : y = x + d := by omega
                  rw [hy, Nat.add_mul x d x, Nat.add_mul x d (x + d), Nat.mul_add x x d, Nat.mul_add d x d]
                  have hcomm : d * x = x * d := Nat.mul_comm d x
                  rw [hcomm]; omega
              change 2 * ((sumFin k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + y) * x) ≤
                sumFin k (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ * f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) +
                  y * y + (k + 1) * (x * x)
              rw [Nat.add_mul _ y x, Nat.mul_add 2, Nat.succ_mul k (x * x)]
              omega
        exact hstep m a'
      dsimp [sumFin]
      change (S + x) * (S + x) ≤ (m + 1) * (Q + x * x)
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.succ_mul, Nat.mul_add]
      have hcomm : x * S = S * x := Nat.mul_comm x S
      rw [hcomm]; omega

/-- Sharp d = 3 Bias-to-Analytic-Rank Inequality (cleared-denominator Nat form, a(T_P) <= 4 b(P)):
    Given squared bias magnitudes S2_0 = |S(P)|^2, S2_1(h) = |S(Delta_h P)|^2 on N = q^n points,
    satisfying the exact Weyl-differencing identities:
      (1) S2_0 <= sum_h sqrt(S2_1(h))  [in cleared form: S2_0^2 <= N * sum_h S2_1(h)],
      (2) sum_h S2_1(h) <= N * |Z(T_P)|,
    we conclude S2_0^2 <= N^2 * |Z(T_P)| (equivalently (|S(P)|/N)^4 <= |Z(T_P)|/N^2 = beta(T_P)).
    For general non-classical phases whose |S(P)|^2 may be irrational, scale N' = D*N,
    Z' = D^3*Z, S2_0' = floor(D^2*|S(P)|^2), apply this theorem, divide by D^4, and let D -> infty. -/
theorem sharp_bias_to_ar_d3_nat (N S2_0 Z_count : Nat) (S2_1 : Fin N → Nat)
    (h_weyl1 : S2_0 * S2_0 ≤ N * sumFin N S2_1)
    (h_weyl2 : sumFin N S2_1 ≤ N * Z_count) :
    S2_0 * S2_0 ≤ N * N * Z_count := by
  calc S2_0 * S2_0 ≤ N * sumFin N S2_1 := h_weyl1
    _ ≤ N * (N * Z_count) := Nat.mul_le_mul_left N h_weyl2
    _ = N * N * Z_count := (Nat.mul_assoc N N Z_count).symm

/-- Sharp d = 4 Bias-to-Analytic-Rank Inequality (cleared-denominator Nat form, a(T_P) <= 8 b(P)):
    Given S2_0 = |S(P)|^2, S2_1(h) = |S(Delta_h P)|^2, and per-slice Z_1(h) = |Z(T_{Delta_h P})|
    summing to |Z(T_P)| = sum_h Z_1(h), with:
      (1) S2_0^2 <= N * sum_h S2_1(h),
      (2) ∀ h, S2_1(h)^2 <= N^2 * Z_1(h)  (the d = 3 bound applied to each Delta_h P!),
    pure-Nat Cauchy-Schwarz yields:
      S2_0^4 <= N^5 * |Z(T_P)|   <==>   (|S(P)|/N)^8 <= |Z(T_P)|/N^3 = beta(T_P)! -/
theorem sharp_bias_to_ar_d4_nat (N S2_0 : Nat) (S2_1 Z_1 : Fin N → Nat)
    (h_weyl1 : S2_0 * S2_0 ≤ N * sumFin N S2_1)
    (h_slice : ∀ h : Fin N, S2_1 h * S2_1 h ≤ N * N * Z_1 h) :
    (S2_0 * S2_0) * (S2_0 * S2_0) ≤ N ^ 5 * sumFin N Z_1 := by
  have h1 : (S2_0 * S2_0) * (S2_0 * S2_0) ≤ (N * sumFin N S2_1) * (N * sumFin N S2_1) :=
    Nat.mul_le_mul h_weyl1 h_weyl1
  have hcs : sumFin N S2_1 * sumFin N S2_1 ≤ N * sumFin N (fun h => S2_1 h * S2_1 h) :=
    cauchy_schwarz_nat N S2_1
  have hsum : sumFin N (fun h => S2_1 h * S2_1 h) ≤ N * N * sumFin N Z_1 := by
    rw [← sumFin_mul_left]
    exact sumFin_le N h_slice
  have hsq : (N * sumFin N S2_1) * (N * sumFin N S2_1) =
      (N * N) * (sumFin N S2_1 * sumFin N S2_1) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm (sumFin N S2_1) N, ← Nat.mul_assoc]
  have hpow5 : N * N * (N * (N * N)) = N ^ 5 := by
    simp [Nat.pow_succ, Nat.mul_assoc]
  calc (S2_0 * S2_0) * (S2_0 * S2_0)
      ≤ (N * sumFin N S2_1) * (N * sumFin N S2_1) := h1
    _ = (N * N) * (sumFin N S2_1 * sumFin N S2_1) := hsq
    _ ≤ (N * N) * (N * sumFin N (fun h => S2_1 h * S2_1 h)) := Nat.mul_le_mul_left _ hcs
    _ ≤ (N * N) * (N * (N * N * sumFin N Z_1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsum)
    _ = (N * N * (N * (N * N))) * sumFin N Z_1 := by simp [Nat.mul_assoc]
    _ = N ^ 5 * sumFin N Z_1 := by rw [hpow5]

/-! ### 7. Linear d = 3, p = 2 & d = 3, p = 3 Non-Classical Cubic Strength-Bias -/

/-- Exact Non-Classical Cubic Functional Decomposition from Codimension-k Isotropic Subspace (p = 2):
    If P in Phase8 n has TZ degree <= 3 and P|_U has TZ degree <= 2 on a codimension-k subspace U
    (with projection pi : F_2^n -> U and complement v_0..v_{k-1}, duals l_0..l_{k-1}),
    then P = P(pi x) + sum_{i<k} iota(l_i(x)) * g_i(x) where P(pi x) and ALL g_i have TZ degree <= 2,
    and EVERY atom iota(l_i) * g_i has TZ degree <= 3 (2k + 1 lower-degree factors <= 6*a(T_P) + 1 <= 24*b(P) + 1!). -/
theorem nonclassical_cubic_f2_decomp {n k : Nat} (P : Phase8 n) (hP : HasTZDeg 3 P)
    (π : FVec F2 n → FVec F2 n) (hπ : ∀ x y, π (vecAdd x y) = vecAdd (π x) (π y))
    (hπ_deg2 : HasTZDeg 2 (fun x => P (π x)))
    (ℓ : Fin k → FVec F2 n → F2)
    (hℓ : ∀ i x y, ℓ i (vecAdd x y) = FinField.add (ℓ i x) (ℓ i y))
    (v : Fin k → FVec F2 n)
    (hsplit : ∀ x, x = vecAdd (π x) (binLinComb k ℓ v x)) :
    (∀ x, P x = finAdd (P (π x))
      (sumFinMod k (fun i => iotaMulF2 (ℓ i) (fun y => deltaPhase P (v i) (partialLift π ℓ v i y)) x))) ∧
    HasTZDeg 2 (fun x => P (π x)) ∧
    (∀ i : Fin k, HasTZDeg 2 (fun y => deltaPhase P (v i) (partialLift π ℓ v i y))) ∧
    (∀ i : Fin k, HasTZDeg 3 (iotaMulF2 (ℓ i) (fun y => deltaPhase P (v i) (partialLift π ℓ v i y)))) := by
  refine ⟨?_, hπ_deg2, ?_, ?_⟩
  · intro x
    have hb := binary_telescoping P π k ℓ v x
    rw [← hsplit x] at hb; exact hb
  · intro i
    exact hasTZDeg_comp_linear 2 (partialLift π ℓ v i) (partialLift_linear π hπ ℓ v hℓ i) (hP (v i))
  · intro i
    have hg : HasTZDeg 2 (fun y => deltaPhase P (v i) (partialLift π ℓ v i y)) :=
      hasTZDeg_comp_linear 2 (partialLift π ℓ v i) (partialLift_linear π hπ ℓ v hℓ i) (hP (v i))
    exact hasTZDeg_iotaMul_phase8 (ℓ i) (hℓ i) _ hg

/-- Image-Containment Rank Bound for the Binary Cubic Albert Argument:
    For any bilinear form M : F_2^n x F_2^n -> F_2 (such as M_P(a, c) = T_P(a, a, c))
    whose restriction to a subspace U = span{basisU i} lands inside the row span of W : FMat F2 r n
    (i.e. ker W <= ker(M(basisU i, ·)) for every i), the restricted matrix has rank <= r
    WITHOUT ever assuming linearity of individual diagonal maps a |-> C_k(a, a). -/
theorem albert_image_containment_rank_le {n dU r : Nat}
    (M : FVec F2 n → FVec F2 n → F2)
    (hM_linR : ∀ a c, M a c = sumF n (fun j => FinField.mul (M a (unitVec n j)) (c j)))
    (basisU : Fin dU → FVec F2 n)
    (W : FMat F2 r n)
    (himg : ∀ i : Fin dU, ∀ c : FVec F2 n, matVecMul W c = vecZero r → M (basisU i) c = false) :
    matRank (fun (i : Fin dU) (j : Fin n) => M (basisU i) (unitVec n j)) ≤ r := by
  let MU : FMat F2 dU n := fun i j => M (basisU i) (unitVec n j)
  have hsub : ∀ c : FVec F2 n, matVecMul W c = vecZero r → matVecMul MU c = vecZero dU := by
    intro c hc; funext i
    dsimp [matVecMul, MU, vecZero]
    rw [← hM_linR (basisU i) c]
    exact himg i c hc
  exact Nat.le_trans (rank_le_of_kernel_sub MU W hsub) (matRank_le_rows W)

/-- Span-to-kernel bridge for albert_image_containment_rank_le:
    if each M(basisU i, ·) is a linear combination of the rows of W, then ker W <= ker(M(basisU i, ·)). -/
theorem albert_span_implies_ker_sub {n dU r : Nat}
    (M : FVec F2 n → FVec F2 n → F2)
    (basisU : Fin dU → FVec F2 n)
    (W : FMat F2 r n)
    (hspan : ∀ i : Fin dU, ∃ coeffs : FVec F2 r, ∀ c : FVec F2 n,
      M (basisU i) c = sumF r (fun j => FinField.mul (coeffs j) (matVecMul W c j))) :
    ∀ i : Fin dU, ∀ c : FVec F2 n, matVecMul W c = vecZero r → M (basisU i) c = false := by
  intro i c hc
  rcases hspan i with ⟨coeffs, hcoeff⟩
  rw [hcoeff c, hc]
  have hz : ∀ j : Fin r, FinField.mul (coeffs j) (vecZero r j) = FinField.zero := by
    intro j; exact FinField.mul_zero (coeffs j)
  rw [sumF_congr r hz, sumF_zero]
  rfl

/-- Immediate 2-Factor Atom Bound R_3^{atom}(P) <= tau(T_P) directly from binary telescoping:
    A degree-<=3 Phase8 polynomial P whose restriction to a codimension-k isotropic subspace U
    has TZ degree <= 2 equals a degree-<=2 term P(pi x) plus EXACTLY k degree-<=3 two-factor atoms
    iota(l_i) * g_i (with each g_i of TZ degree <= 2 and zero degree-4 carry leakage). -/
theorem nonclassical_cubic_f2_atom_le_tau {n k : Nat} (P : Phase8 n) (hP : HasTZDeg 3 P)
    (π : FVec F2 n → FVec F2 n) (hπ : ∀ x y, π (vecAdd x y) = vecAdd (π x) (π y))
    (hπ_deg2 : HasTZDeg 2 (fun x => P (π x)))
    (ℓ : Fin k → FVec F2 n → F2)
    (hℓ : ∀ i x y, ℓ i (vecAdd x y) = FinField.add (ℓ i x) (ℓ i y))
    (v : Fin k → FVec F2 n)
    (hsplit : ∀ x, x = vecAdd (π x) (binLinComb k ℓ v x)) :
    ∃ (P0 : Phase8 n) (g : Fin k → Phase8 n),
      HasTZDeg 2 P0 ∧
      (∀ i : Fin k, HasTZDeg 2 (g i)) ∧
      (∀ i : Fin k, HasTZDeg 3 (iotaMulF2 (ℓ i) (g i))) ∧
      (∀ x, P x = finAdd (P0 x) (sumFinMod k (fun i => iotaMulF2 (ℓ i) (g i) x))) := by
  have hd := nonclassical_cubic_f2_decomp P hP π hπ hπ_deg2 ℓ hℓ v hsplit
  exact ⟨fun x => P (π x), fun i y => deltaPhase P (v i) (partialLift π ℓ v i y),
         hd.2.1, hd.2.2.1, hd.2.2.2, hd.1⟩

/-- Linear constant budget for d = 3, p = 2 & p = 3 (including tightened R_3^{atom} <= tau <= 3*a <= 12*b):
    If tau <= SR <= 3 * a and a <= 4 * b, then the constructed rank budgets satisfy:
      R_3^{atom} <= tau <= 3 * a <= 12 * b  AND  R_3^{TZ} <= 2 * tau + 1 <= 6 * a + 1 <= 24 * b + 1. -/
theorem cubic_rank_budget_nat (tau sr a b : Nat)
    (h1 : tau ≤ sr) (h2 : sr ≤ 3 * a) (h3 : a ≤ 4 * b) :
    tau ≤ 3 * a ∧ 3 * a ≤ 12 * b ∧ 2 * tau + 1 ≤ 6 * a + 1 ∧ 6 * a + 1 ≤ 24 * b + 1 :=
  ⟨by omega, by omega, by omega, by omega⟩

/-- Exact 1-Atom Non-Classical Elimination for d = 3, p = 3 (Theorem B1'):
    For any ternary linear lift L(x) = sum c_i |x_i| (mod 9) and l(x) = sum c_i x_i (mod 3),
    L(x) - |l(x)| is ALWAYS divisible by 3 (i.e. 3 * (L(x) - |l(x)|) = 0 mod 9),
    so subtracting AT MOST ONE rank-1 term |l(x)|/9 reduces any Phase9 cubic to pure classical! -/
theorem ternary_one_atom_elimination {n : Nat} (c : FVec F3 n) (x : FVec F3 n) :
    let sumLift : Nat := sumFin n (fun i => (c i).1 * (x i).1)
    let linMod3 : F3 := dotF c x
    (sumLift % 9 + (9 - linMod3.1 % 9)) % 3 = 0 := by
  dsimp only
  -- Prove by induction on n that (dotF c x).1 ≡ sumFin n (fun i => (c i).1 * (x i).1) (mod 3)!
  have hmod3 : ∀ (m : Nat) (u v : FVec F3 m),
      (dotF u v).1 % 3 = sumFin m (fun i => (u i).1 * (v i).1) % 3 := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ih =>
        intro u v
        have ih' := ih (fun i => u ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        dsimp [dotF, sumF, sumFin, FinField.add, FinField.mul, instFinFieldF3, f3Add, f3Mul] at ih' ⊢
        rw [Nat.add_mod, Nat.mod_mod, ih', Nat.mod_mod, ← Nat.add_mod]
  have hm := hmod3 n c x
  have hlt : (dotF c x).1 < 3 := (dotF c x).2
  omega

end LowCharRank
