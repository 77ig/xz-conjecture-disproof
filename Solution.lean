/-
Copyright (c) 2026. All rights reserved.
Released under the MIT license.
-/
module

public import Init

/-!
# Disproof of the `xz`-Conjecture

This module proves the disproof of the `xz`-conjecture for Laurent polynomials in
`ℚ[x, z, z⁻¹]`.

The `xz`-conjecture (arising in the study of Mathieu–Zhao subspaces and the Mathieu
conjecture for `SU(2)`) asks whether the kernel of the integration functional
`I : ℚ[x, z, z⁻¹] → ℚ`, defined by
```
I(∑ c_{j,k} x^j z^k) = ∫_0^1 (1/(2π) ∫_0^{2π} ∑ c_{j,k} x^j e^{ikθ} dθ) dx
                     = ∑_{k = 0} c_{j,0} / (j + 1),
```
is a Mathieu–Zhao subspace of `ℚ[x, z, z⁻¹]`.

Following Christopher D. Long (*Counterexamples to the xz-Conjecture and the Mathieu
Conjecture for SU(2)*, `arXiv:2607.19012`, July 2026), we exhibit
`f = (1 - z⁻¹)((1 - x) + x z)` and `g = z⁻¹` and prove that
`I(f^n) = 0` and `I(g · f^n) = (-1)^(n - 1) / (n + 1) ≠ 0` for all `n ≥ 1`.
-/

namespace XZConjecture

/-- Unreduced rational numbers `num / den` with strictly positive denominator `den`. -/
public structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

/-- Rational zero `0 / 1`. -/
@[expose] public def Q.zero : Q :=
  ⟨0, 1, Nat.zero_lt_one⟩

/-- Rational one `1 / 1`. -/
@[expose] public def Q.one : Q :=
  ⟨1, 1, Nat.zero_lt_one⟩

/-- Rational addition. -/
@[expose] public def Q.add (a b : Q) : Q :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den,
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

/-- Rational multiplication. -/
@[expose] public def Q.mul (a b : Q) : Q :=
  ⟨a.num * b.num,
   a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

/-- Equivalence of rational numbers by cross-multiplication. -/
@[expose] public def Q.eq (a b : Q) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

/--
A Laurent polynomial in `ℚ[x, z, z⁻¹]` represented as a finite list of terms
`(j, k, c)` denoting the sum `∑ c · x^j · z^k`.
-/
public abbrev LPoly := List (Nat × Int × Q)

/-- Multiplication of two monomials `(j₁, k₁, c₁)` and `(j₂, k₂, c₂)`. -/
@[expose] public def termMul (t₁ t₂ : Nat × Int × Q) : Nat × Int × Q :=
  (t₁.1 + t₂.1, t₁.2.1 + t₂.2.1, Q.mul t₁.2.2 t₂.2.2)

/-- Multiplication of a Laurent polynomial by a single monomial on the left. -/
@[expose] public def lpolyScaleTerm (t : Nat × Int × Q) : LPoly → LPoly
  | [] => []
  | u :: us => termMul t u :: lpolyScaleTerm t us

/-- Multiplication of two Laurent polynomials in `ℚ[x, z, z⁻¹]`. -/
@[expose] public def lpolyMul : LPoly → LPoly → LPoly
  | [], _ => []
  | t :: ts, q => lpolyScaleTerm t q ++ lpolyMul ts q

/-- Natural-number powers of a Laurent polynomial in `ℚ[x, z, z⁻¹]`. -/
@[expose] public def lpolyPow (p : LPoly) : Nat → LPoly
  | 0 => [(0, 0, Q.one)]
  | n + 1 => lpolyMul (lpolyPow p n) p

/--
The `xz`-integral of a single monomial `c · x^j · z^k`:
`c / (j + 1)` if `k = 0`, and `0` otherwise.
-/
@[expose] public def termIntegral (t : Nat × Int × Q) : Q :=
  if t.2.1 = 0 then
    ⟨t.2.2.num, t.2.2.den * (t.1 + 1), Nat.mul_pos t.2.2.den_pos (Nat.succ_pos t.1)⟩
  else
    Q.zero

/-- The `xz`-integration functional `I : ℚ[x, z, z⁻¹] → ℚ`. -/
@[expose] public def xzIntegral : LPoly → Q
  | [] => Q.zero
  | t :: ts => Q.add (termIntegral t) (xzIntegral ts)

/--
The `xz`-conjecture asserts that the kernel of `xzIntegral` is a Mathieu–Zhao subspace
of `ℚ[x, z, z⁻¹]`: whenever `I(f^n) = 0` for all `n ≥ 1`, every `g` satisfies
`I(g · f^n) = 0` for all sufficiently large `n`.
-/
@[expose] public def IsMathieuSubspaceKer : Prop :=
  ∀ f g : LPoly,
    (∀ n : Nat, 1 ≤ n → Q.eq (xzIntegral (lpolyPow f n)) Q.zero) →
    ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.eq (xzIntegral (lpolyMul g (lpolyPow f n))) Q.zero

/-! ### Section 1: Rational Arithmetic -/

def Q.ofInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩

def Q.ofNat (n : Nat) : Q := Q.ofInt (Int.ofNat n)

def Q.neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def Q.invNat (d : Nat) (h : 0 < d) : Q := ⟨1, d, h⟩

theorem ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

theorem ofNat_mul (a b : Nat) : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl

theorem int_ofNat_ne_zero {d : Nat} (hd : 0 < d) : Int.ofNat d ≠ 0 := by
  simp only [Int.ofNat_eq_natCast]
  omega

theorem int_mul_mul_mul_comm (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]

theorem Q.eq_refl (a : Q) : Q.eq a a := rfl

theorem Q.eq_symm {a b : Q} (h : Q.eq a b) : Q.eq b a := h.symm

theorem Q.eq_trans {a b c : Q} (hab : Q.eq a b) (hbc : Q.eq b c) : Q.eq a c := by
  unfold Q.eq at *
  have hb : Int.ofNat b.den ≠ 0 := int_ofNat_ne_zero b.den_pos
  have h1 : a.num * Int.ofNat c.den * Int.ofNat b.den =
            c.num * Int.ofNat a.den * Int.ofNat b.den := by
    calc a.num * Int.ofNat c.den * Int.ofNat b.den
        = a.num * Int.ofNat b.den * Int.ofNat c.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den), ← Int.mul_assoc]
      _ = b.num * Int.ofNat a.den * Int.ofNat c.den := by rw [hab]
      _ = b.num * Int.ofNat c.den * Int.ofNat a.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den), ← Int.mul_assoc]
      _ = c.num * Int.ofNat b.den * Int.ofNat a.den := by rw [hbc]
      _ = c.num * Int.ofNat a.den * Int.ofNat b.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb h1

theorem Q.eq_of_mul_left_cancel {a b : Q} {k : Nat} (hk : 0 < k)
    (h : Q.eq (Q.mul (Q.ofNat k) a) (Q.mul (Q.ofNat k) b)) : Q.eq a b := by
  unfold Q.eq Q.mul Q.ofNat Q.ofInt at *
  simp only [Nat.one_mul] at h
  have h1 : Int.ofNat k * (a.num * Int.ofNat b.den) =
            Int.ofNat k * (b.num * Int.ofNat a.den) := by
    rw [← Int.mul_assoc, ← Int.mul_assoc]
    exact h
  exact Int.eq_of_mul_eq_mul_left (int_ofNat_ne_zero hk) h1

theorem Q.add_congr {a₁ a₂ b₁ b₂ : Q} (ha : Q.eq a₁ a₂) (hb : Q.eq b₁ b₂) :
    Q.eq (Q.add a₁ b₁) (Q.add a₂ b₂) := by
  unfold Q.eq Q.add at *
  simp only [ofNat_mul, Int.add_mul]
  have t1 : (a₁.num * Int.ofNat b₁.den) * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            (a₂.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc (a₁.num * Int.ofNat b₁.den) * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) :=
            int_mul_mul_mul_comm _ _ _ _
      _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₂.den * Int.ofNat b₁.den) := by
            rw [ha, Int.mul_comm (Int.ofNat b₁.den)]
      _ = (a₂.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat b₁.den) :=
            int_mul_mul_mul_comm _ _ _ _
  have t2 : (b₁.num * Int.ofNat a₁.den) * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
            (b₂.num * Int.ofNat a₂.den) * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
    calc (b₁.num * Int.ofNat a₁.den) * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (b₁.num * Int.ofNat a₁.den) * (Int.ofNat b₂.den * Int.ofNat a₂.den) := by
            rw [Int.mul_comm (Int.ofNat a₂.den)]
      _ = (b₁.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat a₂.den) :=
            int_mul_mul_mul_comm _ _ _ _
      _ = (b₂.num * Int.ofNat b₁.den) * (Int.ofNat a₂.den * Int.ofNat a₁.den) := by
            rw [hb, Int.mul_comm (Int.ofNat a₁.den)]
      _ = (b₂.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat a₁.den) :=
            int_mul_mul_mul_comm _ _ _ _
      _ = (b₂.num * Int.ofNat a₂.den) * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
            rw [Int.mul_comm (Int.ofNat b₁.den)]
  rw [t1, t2]

theorem Q.mul_congr {a₁ a₂ b₁ b₂ : Q} (ha : Q.eq a₁ a₂) (hb : Q.eq b₁ b₂) :
    Q.eq (Q.mul a₁ b₁) (Q.mul a₂ b₂) := by
  unfold Q.eq Q.mul at *
  simp only [ofNat_mul]
  calc (a₁.num * b₁.num) * (Int.ofNat a₂.den * Int.ofNat b₂.den)
      = (a₁.num * Int.ofNat a₂.den) * (b₁.num * Int.ofNat b₂.den) :=
          int_mul_mul_mul_comm _ _ _ _
    _ = (a₂.num * Int.ofNat a₁.den) * (b₂.num * Int.ofNat b₁.den) := by rw [ha, hb]
    _ = (a₂.num * b₂.num) * (Int.ofNat a₁.den * Int.ofNat b₁.den) :=
          int_mul_mul_mul_comm _ _ _ _

theorem Q.add_comm (a b : Q) : Q.eq (Q.add a b) (Q.add b a) := by
  unfold Q.eq Q.add
  dsimp only
  rw [Int.add_comm (a.num * Int.ofNat b.den), Nat.mul_comm a.den b.den]

theorem Q.add_assoc (a b c : Q) : Q.eq (Q.add (Q.add a b) c) (Q.add a (Q.add b c)) := by
  unfold Q.eq Q.add
  dsimp only
  rw [Nat.mul_assoc a.den b.den c.den]
  congr 1
  simp only [ofNat_mul, Int.add_mul, Int.mul_assoc, Int.add_assoc]
  rw [Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den),
      Int.mul_comm (Int.ofNat a.den) (Int.ofNat b.den)]

theorem Q.zero_add (a : Q) : Q.eq (Q.add Q.zero a) a := by
  unfold Q.eq Q.add Q.zero
  simp

theorem Q.add_zero (a : Q) : Q.eq (Q.add a Q.zero) a := by
  unfold Q.eq Q.add Q.zero
  simp

theorem Q.mul_comm (a b : Q) : Q.eq (Q.mul a b) (Q.mul b a) := by
  unfold Q.eq Q.mul
  dsimp only
  rw [Int.mul_comm a.num b.num, Nat.mul_comm a.den b.den]

theorem Q.mul_assoc (a b c : Q) : Q.eq (Q.mul (Q.mul a b) c) (Q.mul a (Q.mul b c)) := by
  unfold Q.eq Q.mul
  dsimp only
  simp only [Int.mul_assoc, Nat.mul_assoc]

theorem Q.one_mul (a : Q) : Q.eq (Q.mul Q.one a) a := by
  unfold Q.eq Q.mul Q.one
  simp

theorem Q.mul_one (a : Q) : Q.eq (Q.mul a Q.one) a := by
  unfold Q.eq Q.mul Q.one
  simp

theorem Q.zero_mul (a : Q) : Q.eq (Q.mul Q.zero a) Q.zero := by
  unfold Q.eq Q.mul Q.zero
  simp

theorem Q.mul_zero (a : Q) : Q.eq (Q.mul a Q.zero) Q.zero := by
  unfold Q.eq Q.mul Q.zero
  simp

theorem Q.mul_add (a b c : Q) :
    Q.eq (Q.mul a (Q.add b c)) (Q.add (Q.mul a b) (Q.mul a c)) := by
  unfold Q.eq Q.mul Q.add
  dsimp only
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
  have hd1 : c.den * (a.den * b.den * (a.den * c.den)) =
             a.den * c.den * (a.den * (b.den * c.den)) := by
    calc c.den * (a.den * b.den * (a.den * c.den))
        = c.den * ((a.den * c.den) * (a.den * b.den)) := by
            rw [Nat.mul_comm (a.den * b.den) (a.den * c.den)]
      _ = (a.den * c.den) * (c.den * (a.den * b.den)) := by
            rw [Nat.mul_left_comm]
      _ = (a.den * c.den) * ((a.den * b.den) * c.den) := by
            rw [Nat.mul_comm c.den (a.den * b.den)]
      _ = (a.den * c.den) * (a.den * (b.den * c.den)) := by
            rw [Nat.mul_assoc a.den b.den c.den]
  have hd2 : b.den * (a.den * b.den * (a.den * c.den)) =
             a.den * b.den * (a.den * (b.den * c.den)) := by
    calc b.den * (a.den * b.den * (a.den * c.den))
        = (a.den * b.den) * (b.den * (a.den * c.den)) := by
            rw [Nat.mul_left_comm]
      _ = (a.den * b.den) * (a.den * (b.den * c.den)) := by
            rw [Nat.mul_left_comm b.den a.den c.den]
  have h1 : Int.ofNat c.den * Int.ofNat (a.den * b.den * (a.den * c.den)) =
            Int.ofNat (a.den * c.den) * Int.ofNat (a.den * (b.den * c.den)) := by
    rw [← ofNat_mul, ← ofNat_mul, hd1]
  have h2 : Int.ofNat b.den * Int.ofNat (a.den * b.den * (a.den * c.den)) =
            Int.ofNat (a.den * b.den) * Int.ofNat (a.den * (b.den * c.den)) := by
    rw [← ofNat_mul, ← ofNat_mul, hd2]
  rw [h1, h2]

theorem Q.add_mul (a b c : Q) :
    Q.eq (Q.mul (Q.add a b) c) (Q.add (Q.mul a c) (Q.mul b c)) := by
  exact Q.eq_trans (Q.mul_comm _ _)
    (Q.eq_trans (Q.mul_add _ _ _) (Q.add_congr (Q.mul_comm _ _) (Q.mul_comm _ _)))

theorem Q.ofInt_add (m n : Int) :
    Q.eq (Q.add (Q.ofInt m) (Q.ofInt n)) (Q.ofInt (m + n)) := by
  unfold Q.eq Q.add Q.ofInt
  simp

theorem Q.ofInt_mul (m n : Int) :
    Q.eq (Q.mul (Q.ofInt m) (Q.ofInt n)) (Q.ofInt (m * n)) := by
  unfold Q.eq Q.mul Q.ofInt
  simp

theorem Q.ofNat_add (m n : Nat) :
    Q.eq (Q.add (Q.ofNat m) (Q.ofNat n)) (Q.ofNat (m + n)) := by
  unfold Q.ofNat
  rw [XZConjecture.ofNat_add]
  exact Q.ofInt_add _ _

theorem Q.ofNat_mul (m n : Nat) :
    Q.eq (Q.mul (Q.ofNat m) (Q.ofNat n)) (Q.ofNat (m * n)) := by
  unfold Q.ofNat
  rw [XZConjecture.ofNat_mul]
  exact Q.ofInt_mul _ _

theorem Q.mul_ofNat_invNat (d : Nat) (hd : 0 < d) :
    Q.eq (Q.mul (Q.ofNat d) (Q.invNat d hd)) Q.one := by
  unfold Q.eq Q.mul Q.ofNat Q.ofInt Q.invNat Q.one
  simp

theorem Q.one_add_neg_mul_invNat (a b : Nat) :
    Q.eq (Q.add Q.one (Q.mul (Q.neg Q.one) (Q.mul (Q.ofNat (b + 1)) (Q.invNat (a + b + 2) (Nat.succ_pos _)))))
         (Q.mul (Q.ofNat (a + 1)) (Q.invNat (a + b + 2) (Nat.succ_pos _))) := by
  unfold Q.eq Q.add Q.mul Q.neg Q.one Q.ofNat Q.ofInt Q.invNat
  dsimp only
  simp only [Nat.one_mul, Int.one_mul, Int.mul_one, Int.neg_mul]
  congr 1
  have h1 : Int.ofNat 1 = 1 := rfl
  rw [h1, Int.mul_one]
  simp only [Int.ofNat_eq_natCast]
  omega

/-! ### Section 2: Finite Rational Sums -/

def sumQ : Nat → (Nat → Q) → Q
  | 0, _ => Q.zero
  | n + 1, F => Q.add (sumQ n F) (F n)

theorem sumQ_congr (n : Nat) {F G : Nat → Q}
    (h : ∀ i, i < n → Q.eq (F i) (G i)) : Q.eq (sumQ n F) (sumQ n G) := by
  induction n with
  | zero => exact Q.eq_refl _
  | succ k ih =>
      exact Q.add_congr
        (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
        (h k (Nat.lt_succ_self k))

theorem sumQ_eq_zero (n : Nat) {F : Nat → Q}
    (h : ∀ i, i < n → Q.eq (F i) Q.zero) : Q.eq (sumQ n F) Q.zero := by
  induction n with
  | zero => exact Q.eq_refl _
  | succ k ih =>
      exact Q.eq_trans
        (Q.add_congr (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k)))
        (Q.add_zero Q.zero)

theorem sumQ_single (n b₀ : Nat) (hb₀ : b₀ < n) {F : Nat → Q}
    (h : ∀ b, b < n → b ≠ b₀ → Q.eq (F b) Q.zero) :
    Q.eq (sumQ n F) (F b₀) := by
  induction n with
  | zero => omega
  | succ k ih =>
      if hbk : b₀ = k then
        subst hbk
        have hprev : Q.eq (sumQ b₀ F) Q.zero :=
          sumQ_eq_zero b₀ (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
        exact Q.eq_trans (Q.add_congr hprev (Q.eq_refl _)) (Q.zero_add _)
      else
        have hlt : b₀ < k := by omega
        have hih := ih hlt (fun b hb hne => h b (Nat.lt_succ_of_lt hb) hne)
        have hlast : Q.eq (F k) Q.zero :=
          h k (Nat.lt_succ_self k) (fun heq => hbk heq.symm)
        exact Q.eq_trans (Q.add_congr hih hlast) (Q.add_zero _)

theorem sumQ_mul_right (n : Nat) (F : Nat → Q) (c : Q) :
    Q.eq (sumQ n (fun i => Q.mul (F i) c)) (Q.mul (sumQ n F) c) := by
  induction n with
  | zero => exact Q.eq_symm (Q.zero_mul c)
  | succ k ih =>
      exact Q.eq_trans
        (Q.add_congr ih (Q.eq_refl _))
        (Q.eq_symm (Q.add_mul _ _ _))

/-! ### Section 3: Operational Equivalence on Laurent Polynomials -/

def Sim (p q : LPoly) : Prop :=
  ∀ h : LPoly, Q.eq (xzIntegral (lpolyMul h p)) (xzIntegral (lpolyMul h q))

theorem Sim.refl (p : LPoly) : Sim p p := fun _ => Q.eq_refl _

theorem Sim.symm {p q : LPoly} (h : Sim p q) : Sim q p := fun r => Q.eq_symm (h r)

theorem Sim.trans {p q r : LPoly} (h1 : Sim p q) (h2 : Sim q r) : Sim p r :=
  fun s => Q.eq_trans (h1 s) (h2 s)

theorem Q.add_add_swap (a b c d : Q) :
    Q.eq (Q.add (Q.add a b) (Q.add c d)) (Q.add (Q.add a c) (Q.add b d)) :=
  Q.eq_trans (Q.add_assoc a b (Q.add c d))
    (Q.eq_trans
      (Q.add_congr (Q.eq_refl a)
        (Q.eq_trans (Q.eq_symm (Q.add_assoc b c d))
          (Q.eq_trans (Q.add_congr (Q.add_comm b c) (Q.eq_refl d))
            (Q.add_assoc c b d))))
      (Q.eq_symm (Q.add_assoc a c (Q.add b d))))

theorem xzIntegral_append (p q : LPoly) :
    Q.eq (xzIntegral (p ++ q)) (Q.add (xzIntegral p) (xzIntegral q)) := by
  induction p with
  | nil => exact Q.eq_symm (Q.zero_add _)
  | cons t ts ih =>
      simp only [List.cons_append, xzIntegral]
      exact Q.eq_trans (Q.add_congr (Q.eq_refl _) ih) (Q.eq_symm (Q.add_assoc _ _ _))

theorem lpolyScaleTerm_append (t : Nat × Int × Q) (p q : LPoly) :
    lpolyScaleTerm t (p ++ q) = lpolyScaleTerm t p ++ lpolyScaleTerm t q := by
  induction p with
  | nil => rfl
  | cons u us ih =>
      simp only [List.cons_append, lpolyScaleTerm, ih]

theorem lpolyMul_append_left (p q r : LPoly) :
    lpolyMul (p ++ q) r = lpolyMul p r ++ lpolyMul q r := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.cons_append, lpolyMul, ih, List.append_assoc]

theorem xzIntegral_lpolyMul_append_right (h p q : LPoly) :
    Q.eq (xzIntegral (lpolyMul h (p ++ q)))
         (Q.add (xzIntegral (lpolyMul h p)) (xzIntegral (lpolyMul h q))) := by
  induction h with
  | nil => exact Q.eq_symm (Q.add_zero Q.zero)
  | cons t ts ih =>
      simp only [lpolyMul, lpolyScaleTerm_append]
      have h1 := Q.eq_trans
        (xzIntegral_append (lpolyScaleTerm t p ++ lpolyScaleTerm t q) (lpolyMul ts (p ++ q)))
        (Q.add_congr (xzIntegral_append (lpolyScaleTerm t p) (lpolyScaleTerm t q)) ih)
      have h2 := Q.add_add_swap
        (xzIntegral (lpolyScaleTerm t p)) (xzIntegral (lpolyScaleTerm t q))
        (xzIntegral (lpolyMul ts p)) (xzIntegral (lpolyMul ts q))
      have h3 := Q.add_congr
        (Q.eq_symm (xzIntegral_append (lpolyScaleTerm t p) (lpolyMul ts p)))
        (Q.eq_symm (xzIntegral_append (lpolyScaleTerm t q) (lpolyMul ts q)))
      exact Q.eq_trans h1 (Q.eq_trans h2 h3)

theorem termIntegral_termMul_assoc (t₁ t₂ t₃ : Nat × Int × Q) :
    Q.eq (termIntegral (termMul (termMul t₁ t₂) t₃))
         (termIntegral (termMul t₁ (termMul t₂ t₃))) := by
  unfold termIntegral termMul
  have hk : (t₁.2.1 + t₂.2.1) + t₃.2.1 = t₁.2.1 + (t₂.2.1 + t₃.2.1) := Int.add_assoc _ _ _
  have hj : (t₁.1 + t₂.1) + t₃.1 = t₁.1 + (t₂.1 + t₃.1) := Nat.add_assoc _ _ _
  rw [hk]
  split
  · unfold Q.eq Q.mul
    simp only [hj, Int.mul_assoc, Nat.mul_assoc]
  · exact Q.eq_refl _

theorem termIntegral_termMul_assoc_inner (t t₁ t₂ t₃ : Nat × Int × Q) :
    Q.eq (termIntegral (termMul t (termMul (termMul t₁ t₂) t₃)))
         (termIntegral (termMul t (termMul t₁ (termMul t₂ t₃)))) := by
  unfold termIntegral termMul
  have hk : t.2.1 + ((t₁.2.1 + t₂.2.1) + t₃.2.1) = t.2.1 + (t₁.2.1 + (t₂.2.1 + t₃.2.1)) := by
    rw [Int.add_assoc]
  have hj : t.1 + ((t₁.1 + t₂.1) + t₃.1) = t.1 + (t₁.1 + (t₂.1 + t₃.1)) := by
    rw [Nat.add_assoc]
  rw [hk]
  split
  · unfold Q.eq Q.mul
    simp only [hj, Int.mul_assoc, Nat.mul_assoc]
  · exact Q.eq_refl _

theorem termIntegral_termMul_comm_inner (t u v : Nat × Int × Q) :
    Q.eq (termIntegral (termMul t (termMul u v)))
         (termIntegral (termMul t (termMul v u))) := by
  unfold termIntegral termMul
  have hk : t.2.1 + (u.2.1 + v.2.1) = t.2.1 + (v.2.1 + u.2.1) := by
    rw [Int.add_comm u.2.1 v.2.1]
  have hj : t.1 + (u.1 + v.1) = t.1 + (v.1 + u.1) := by
    rw [Nat.add_comm u.1 v.1]
  rw [hk]
  split
  · unfold Q.eq Q.mul
    simp only [hj]
    rw [Int.mul_comm u.2.2.num v.2.2.num, Nat.mul_comm u.2.2.den v.2.2.den]
  · exact Q.eq_refl _

theorem xzIntegral_scaleTerm_assoc (t₁ t₂ : Nat × Int × Q) (r : LPoly) :
    Q.eq (xzIntegral (lpolyScaleTerm (termMul t₁ t₂) r))
         (xzIntegral (lpolyScaleTerm t₁ (lpolyScaleTerm t₂ r))) := by
  induction r with
  | nil => exact Q.eq_refl _
  | cons u us ih =>
      simp only [lpolyScaleTerm, xzIntegral]
      exact Q.add_congr (termIntegral_termMul_assoc t₁ t₂ u) ih

theorem xzIntegral_scaleTerm_assoc_inner (t t₁ t₂ : Nat × Int × Q) (r : LPoly) :
    Q.eq (xzIntegral (lpolyScaleTerm t (lpolyScaleTerm (termMul t₁ t₂) r)))
         (xzIntegral (lpolyScaleTerm t (lpolyScaleTerm t₁ (lpolyScaleTerm t₂ r)))) := by
  induction r with
  | nil => exact Q.eq_refl _
  | cons u us ih =>
      simp only [lpolyScaleTerm, xzIntegral]
      exact Q.add_congr (termIntegral_termMul_assoc_inner t t₁ t₂ u) ih

theorem xzIntegral_scaleTerm_lpolyMul (t : Nat × Int × Q) (q r : LPoly) :
    Q.eq (xzIntegral (lpolyMul (lpolyScaleTerm t q) r))
         (xzIntegral (lpolyScaleTerm t (lpolyMul q r))) := by
  induction q with
  | nil => exact Q.eq_refl _
  | cons u us ih =>
      simp only [lpolyScaleTerm, lpolyMul, lpolyScaleTerm_append]
      exact Q.eq_trans (xzIntegral_append _ _)
        (Q.eq_trans (Q.add_congr (xzIntegral_scaleTerm_assoc t u r) ih)
          (Q.eq_symm (xzIntegral_append _ _)))

theorem xzIntegral_scaleTerm_lpolyMul_inner (t t₁ : Nat × Int × Q) (q r : LPoly) :
    Q.eq (xzIntegral (lpolyScaleTerm t (lpolyMul (lpolyScaleTerm t₁ q) r)))
         (xzIntegral (lpolyScaleTerm t (lpolyScaleTerm t₁ (lpolyMul q r)))) := by
  induction q with
  | nil => exact Q.eq_refl _
  | cons u us ih =>
      simp only [lpolyScaleTerm, lpolyMul, lpolyScaleTerm_append]
      exact Q.eq_trans (xzIntegral_append _ _)
        (Q.eq_trans (Q.add_congr (xzIntegral_scaleTerm_assoc_inner t t₁ u r) ih)
          (Q.eq_symm (xzIntegral_append _ _)))

theorem xzIntegral_lpolyMul_assoc (p q r : LPoly) :
    Q.eq (xzIntegral (lpolyMul (lpolyMul p q) r))
         (xzIntegral (lpolyMul p (lpolyMul q r))) := by
  induction p with
  | nil => exact Q.eq_refl _
  | cons t ts ih =>
      simp only [lpolyMul, lpolyMul_append_left]
      exact Q.eq_trans (xzIntegral_append _ _)
        (Q.eq_trans (Q.add_congr (xzIntegral_scaleTerm_lpolyMul t q r) ih)
          (Q.eq_symm (xzIntegral_append _ _)))

theorem xzIntegral_scaleTerm_lpolyMul_assoc (t : Nat × Int × Q) (p q r : LPoly) :
    Q.eq (xzIntegral (lpolyScaleTerm t (lpolyMul (lpolyMul p q) r)))
         (xzIntegral (lpolyScaleTerm t (lpolyMul p (lpolyMul q r)))) := by
  induction p with
  | nil => exact Q.eq_refl _
  | cons u us ih =>
      simp only [lpolyMul, lpolyMul_append_left, lpolyScaleTerm_append]
      exact Q.eq_trans (xzIntegral_append _ _)
        (Q.eq_trans (Q.add_congr (xzIntegral_scaleTerm_lpolyMul_inner t u q r) ih)
          (Q.eq_symm (xzIntegral_append _ _)))

theorem xzIntegral_lpolyMul_assoc_right (h p q r : LPoly) :
    Q.eq (xzIntegral (lpolyMul h (lpolyMul (lpolyMul p q) r)))
         (xzIntegral (lpolyMul h (lpolyMul p (lpolyMul q r)))) := by
  induction h with
  | nil => exact Q.eq_refl _
  | cons t ts ih =>
      simp only [lpolyMul]
      exact Q.eq_trans (xzIntegral_append _ _)
        (Q.eq_trans (Q.add_congr (xzIntegral_scaleTerm_lpolyMul_assoc t p q r) ih)
          (Q.eq_symm (xzIntegral_append _ _)))

theorem xzIntegral_scaleTerm_scaleTerm_comm (t u : Nat × Int × Q) (q : LPoly) :
    Q.eq (xzIntegral (lpolyScaleTerm t (lpolyScaleTerm u q)))
         (xzIntegral (lpolyScaleTerm t (lpolyMul q [u]))) := by
  induction q with
  | nil => exact Q.eq_refl _
  | cons v vs ih =>
      simp only [lpolyScaleTerm, lpolyMul, List.cons_append, List.nil_append, xzIntegral]
      exact Q.add_congr (termIntegral_termMul_comm_inner t u v) ih

theorem xzIntegral_scaleTerm_lpolyMul_cons_right (t u : Nat × Int × Q) (q us : LPoly) :
    Q.eq (xzIntegral (lpolyScaleTerm t (lpolyMul q (u :: us))))
         (Q.add (xzIntegral (lpolyScaleTerm t (lpolyMul q [u])))
                (xzIntegral (lpolyScaleTerm t (lpolyMul q us)))) := by
  induction q with
  | nil => exact Q.eq_symm (Q.add_zero Q.zero)
  | cons v vs ih =>
      simp only [lpolyMul, lpolyScaleTerm, List.cons_append, List.nil_append,
                 lpolyScaleTerm_append, xzIntegral]
      let a := termIntegral (termMul t (termMul v u))
      let b := xzIntegral (lpolyScaleTerm t (lpolyScaleTerm v us))
      let c := xzIntegral (lpolyScaleTerm t (lpolyMul vs [u]))
      let d := xzIntegral (lpolyScaleTerm t (lpolyMul vs us))
      have ha : Q.eq (Q.add a (xzIntegral (lpolyScaleTerm t (lpolyScaleTerm v us) ++
                                           lpolyScaleTerm t (lpolyMul vs (u :: us)))))
                     (Q.add (Q.add a b) (Q.add c d)) :=
        Q.eq_trans
          (Q.add_congr (Q.eq_refl a)
            (Q.eq_trans (xzIntegral_append _ _) (Q.add_congr (Q.eq_refl b) ih)))
          (Q.eq_symm (Q.add_assoc a b (Q.add c d)))
      have hb := Q.add_add_swap a b c d
      have hc : Q.eq (Q.add (Q.add a c) (Q.add b d))
                     (Q.add (Q.add a c)
                            (xzIntegral (lpolyScaleTerm t (lpolyScaleTerm v us) ++
                                         lpolyScaleTerm t (lpolyMul vs us)))) :=
        Q.add_congr (Q.eq_refl (Q.add a c))
          (Q.eq_symm (xzIntegral_append (lpolyScaleTerm t (lpolyScaleTerm v us))
                                        (lpolyScaleTerm t (lpolyMul vs us))))
      exact Q.eq_trans ha (Q.eq_trans hb hc)

theorem xzIntegral_scaleTerm_lpolyMul_comm (t : Nat × Int × Q) (p q : LPoly) :
    Q.eq (xzIntegral (lpolyScaleTerm t (lpolyMul p q)))
         (xzIntegral (lpolyScaleTerm t (lpolyMul q p))) := by
  induction p with
  | nil =>
      induction q with
      | nil => exact Q.eq_refl _
      | cons v vs ihq =>
          simp only [lpolyMul, lpolyScaleTerm, List.nil_append] at *
          exact ihq
  | cons u us ih =>
      simp only [lpolyMul, lpolyScaleTerm_append]
      have hL := Q.eq_trans (xzIntegral_append _ _)
        (Q.add_congr (xzIntegral_scaleTerm_scaleTerm_comm t u q) ih)
      exact Q.eq_trans hL (Q.eq_symm (xzIntegral_scaleTerm_lpolyMul_cons_right t u q us))

theorem xzIntegral_lpolyMul_comm_right (h p q : LPoly) :
    Q.eq (xzIntegral (lpolyMul h (lpolyMul p q)))
         (xzIntegral (lpolyMul h (lpolyMul q p))) := by
  induction h with
  | nil => exact Q.eq_refl _
  | cons t ts ih =>
      simp only [lpolyMul]
      exact Q.eq_trans (xzIntegral_append _ _)
        (Q.eq_trans (Q.add_congr (xzIntegral_scaleTerm_lpolyMul_comm t p q) ih)
          (Q.eq_symm (xzIntegral_append _ _)))

theorem xzIntegral_one_mul (p : LPoly) :
    Q.eq (xzIntegral (lpolyMul [(0, 0, Q.one)] p)) (xzIntegral p) := by
  simp only [lpolyMul, List.append_nil]
  induction p with
  | nil => exact Q.eq_refl _
  | cons u us ih =>
      simp only [lpolyScaleTerm, xzIntegral]
      have hu : Q.eq (termIntegral (termMul (0, 0, Q.one) u)) (termIntegral u) := by
        unfold termIntegral termMul
        simp only [Nat.zero_add, Int.zero_add]
        split
        · unfold Q.eq Q.mul Q.one
          simp
        · exact Q.eq_refl _
      exact Q.add_congr hu ih

theorem Sim.xzIntegral_eq {p q : LPoly} (h : Sim p q) :
    Q.eq (xzIntegral p) (xzIntegral q) :=
  Q.eq_trans (Q.eq_symm (xzIntegral_one_mul p))
    (Q.eq_trans (h [(0, 0, Q.one)]) (xzIntegral_one_mul q))

theorem Sim.append_congr {p₁ p₂ q₁ q₂ : LPoly} (hp : Sim p₁ p₂) (hq : Sim q₁ q₂) :
    Sim (p₁ ++ q₁) (p₂ ++ q₂) := fun h =>
  Q.eq_trans (xzIntegral_lpolyMul_append_right h p₁ q₁)
    (Q.eq_trans (Q.add_congr (hp h) (hq h))
      (Q.eq_symm (xzIntegral_lpolyMul_append_right h p₂ q₂)))

theorem Sim.append_comm (p q : LPoly) : Sim (p ++ q) (q ++ p) := fun h =>
  Q.eq_trans (xzIntegral_lpolyMul_append_right h p q)
    (Q.eq_trans (Q.add_comm _ _)
      (Q.eq_symm (xzIntegral_lpolyMul_append_right h q p)))

theorem Sim.append_assoc (p q r : LPoly) : Sim ((p ++ q) ++ r) (p ++ (q ++ r)) := by
  rw [List.append_assoc]
  exact Sim.refl _

theorem Sim.mul_comm (p q : LPoly) : Sim (lpolyMul p q) (lpolyMul q p) := fun h =>
  xzIntegral_lpolyMul_comm_right h p q

theorem Sim.mul_assoc (p q r : LPoly) :
    Sim (lpolyMul (lpolyMul p q) r) (lpolyMul p (lpolyMul q r)) := fun h =>
  xzIntegral_lpolyMul_assoc_right h p q r

theorem Sim.mul_congr_right (a : LPoly) {p q : LPoly} (h : Sim p q) :
    Sim (lpolyMul a p) (lpolyMul a q) := fun r =>
  Q.eq_trans (Q.eq_symm (xzIntegral_lpolyMul_assoc r a p))
    (Q.eq_trans (h (lpolyMul r a)) (xzIntegral_lpolyMul_assoc r a q))

theorem Sim.mul_congr_left {p q : LPoly} (h : Sim p q) (a : LPoly) :
    Sim (lpolyMul p a) (lpolyMul q a) :=
  Sim.trans (Sim.mul_comm p a) (Sim.trans (Sim.mul_congr_right a h) (Sim.mul_comm a q))

theorem Sim.mul_congr {p₁ p₂ q₁ q₂ : LPoly} (hp : Sim p₁ p₂) (hq : Sim q₁ q₂) :
    Sim (lpolyMul p₁ q₁) (lpolyMul p₂ q₂) :=
  Sim.trans (Sim.mul_congr_left hp q₁) (Sim.mul_congr_right p₂ hq)

theorem Sim.one_mul (p : LPoly) : Sim (lpolyMul [(0, 0, Q.one)] p) p := by
  intro h
  induction h with
  | nil => exact Q.eq_refl _
  | cons t ts ih =>
      simp only [lpolyMul]
      have ht : Q.eq (xzIntegral (lpolyScaleTerm t (lpolyScaleTerm (0, 0, Q.one) p ++ [])))
                     (xzIntegral (lpolyScaleTerm t p)) := by
        clear ih
        simp only [List.append_nil]
        induction p with
        | nil => exact Q.eq_refl _
        | cons u us ihp =>
            simp only [lpolyScaleTerm, xzIntegral]
            have hu : Q.eq (termIntegral (termMul t (termMul (0, 0, Q.one) u)))
                           (termIntegral (termMul t u)) := by
              unfold termIntegral termMul
              simp only [Nat.zero_add, Int.zero_add]
              split
              · unfold Q.eq Q.mul Q.one
                simp
              · exact Q.eq_refl _
            exact Q.add_congr hu ihp
      exact Q.eq_trans (xzIntegral_append _ _)
        (Q.eq_trans (Q.add_congr ht ih) (Q.eq_symm (xzIntegral_append _ _)))

theorem Sim.mul_one (p : LPoly) : Sim (lpolyMul p [(0, 0, Q.one)]) p :=
  Sim.trans (Sim.mul_comm p [(0, 0, Q.one)]) (Sim.one_mul p)

theorem Sim.mul_append_left (p q r : LPoly) :
    Sim (lpolyMul (p ++ q) r) (lpolyMul p r ++ lpolyMul q r) := by
  rw [lpolyMul_append_left]
  exact Sim.refl _

theorem Sim.mul_append_right (p q r : LPoly) :
    Sim (lpolyMul p (q ++ r)) (lpolyMul p q ++ lpolyMul p r) :=
  Sim.trans (Sim.mul_comm p (q ++ r))
    (Sim.trans (Sim.mul_append_left q r p)
      (Sim.append_congr (Sim.mul_comm q p) (Sim.mul_comm r p)))

theorem Sim.pow_congr {p q : LPoly} (h : Sim p q) (n : Nat) :
    Sim (lpolyPow p n) (lpolyPow q n) := by
  induction n with
  | zero => exact Sim.refl _
  | succ k ih => exact Sim.mul_congr ih h

theorem Sim.pow_one (n : Nat) : Sim (lpolyPow [(0, 0, Q.one)] n) [(0, 0, Q.one)] := by
  induction n with
  | zero => exact Sim.refl _
  | succ k ih =>
      exact Sim.trans (Sim.mul_congr_left ih _) (Sim.one_mul _)

theorem Sim.pow_mul (u v : LPoly) (n : Nat) :
    Sim (lpolyPow (lpolyMul u v) n) (lpolyMul (lpolyPow u n) (lpolyPow v n)) := by
  induction n with
  | zero => exact Sim.symm (Sim.one_mul _)
  | succ k ih =>
      simp only [lpolyPow]
      have h1 := Sim.mul_congr_left ih (lpolyMul u v)
      have h2 := Sim.mul_assoc (lpolyPow u k) (lpolyPow v k) (lpolyMul u v)
      have h3 : Sim (lpolyMul (lpolyPow v k) (lpolyMul u v))
                    (lpolyMul u (lpolyMul (lpolyPow v k) v)) :=
        Sim.trans (Sim.symm (Sim.mul_assoc _ _ _))
          (Sim.trans (Sim.mul_congr_left (Sim.mul_comm _ _) v)
            (Sim.mul_assoc _ _ _))
      have h4 := Sim.mul_congr_right (lpolyPow u k) h3
      have h5 := Sim.symm (Sim.mul_assoc (lpolyPow u k) u (lpolyMul (lpolyPow v k) v))
      exact Sim.trans h1 (Sim.trans h2 (Sim.trans h4 h5))

def constPoly (c : Q) : LPoly := [(0, 0, c)]

theorem termIntegral_mul_const (t : Nat × Int × Q) (a : Q) :
    Q.eq (termIntegral (termMul t (0, 0, a))) (Q.mul (termIntegral t) a) := by
  unfold termIntegral termMul
  simp only [Nat.add_zero, Int.add_zero]
  split
  · unfold Q.eq Q.mul
    dsimp only
    rw [Nat.mul_right_comm t.2.2.den a.den (t.1 + 1)]
  · exact Q.eq_symm (Q.zero_mul a)

theorem Sim.constPoly_congr {a b : Q} (h : Q.eq a b) : Sim (constPoly a) (constPoly b) := by
  intro r
  induction r with
  | nil => exact Q.eq_refl _
  | cons t ts ih =>
      simp only [constPoly, lpolyMul, lpolyScaleTerm, List.cons_append, List.nil_append, xzIntegral]
      have ht : Q.eq (termIntegral (termMul t (0, 0, a)))
                     (termIntegral (termMul t (0, 0, b))) :=
        Q.eq_trans (termIntegral_mul_const t a)
          (Q.eq_trans (Q.mul_congr (Q.eq_refl _) h) (Q.eq_symm (termIntegral_mul_const t b)))
      exact Q.add_congr ht ih

theorem Sim.constPoly_add (a b : Q) :
    Sim (constPoly a ++ constPoly b) (constPoly (Q.add a b)) := by
  intro r
  induction r with
  | nil => exact Q.eq_refl _
  | cons t ts ih =>
      simp only [constPoly, lpolyMul, lpolyScaleTerm, List.cons_append, List.nil_append, xzIntegral]
      have ht : Q.eq (Q.add (termIntegral (termMul t (0, 0, a)))
                            (termIntegral (termMul t (0, 0, b))))
                     (termIntegral (termMul t (0, 0, Q.add a b))) :=
        Q.eq_trans (Q.add_congr (termIntegral_mul_const t a) (termIntegral_mul_const t b))
          (Q.eq_trans (Q.eq_symm (Q.mul_add (termIntegral t) a b))
            (Q.eq_symm (termIntegral_mul_const t (Q.add a b))))
      exact Q.eq_trans (Q.eq_symm (Q.add_assoc _ _ _)) (Q.add_congr ht ih)

theorem Sim.monomial_mul (j₁ j₂ : Nat) (k₁ k₂ : Int) (c₁ c₂ : Q) :
    Sim (lpolyMul [(j₁, k₁, c₁)] [(j₂, k₂, c₂)])
        [(j₁ + j₂, k₁ + k₂, Q.mul c₁ c₂)] := by
  simp only [lpolyMul, lpolyScaleTerm, termMul, List.append_nil]
  exact Sim.refl _

theorem Sim.monomial_congr (j : Nat) (k : Int) {a b : Q} (h : Q.eq a b) :
    Sim [(j, k, a)] [(j, k, b)] := by
  have hfact : ∀ c : Q, Sim [(j, k, c)] (lpolyMul (constPoly c) [(j, k, Q.one)]) := by
    intro c
    simp only [constPoly, lpolyMul, lpolyScaleTerm, termMul, List.append_nil, Nat.zero_add, Int.zero_add]
    intro r
    induction r with
    | nil => exact Q.eq_refl _
    | cons t ts ih =>
        simp only [lpolyMul, lpolyScaleTerm, List.cons_append, List.nil_append, xzIntegral]
        have ht : Q.eq (termIntegral (termMul t (j, k, c)))
                       (termIntegral (termMul t (j, k, Q.mul c Q.one))) := by
          unfold termIntegral termMul
          split
          · unfold Q.eq Q.mul Q.one
            simp
          · exact Q.eq_refl _
        exact Q.add_congr ht ih
  exact Sim.trans (hfact a)
    (Sim.trans (Sim.mul_congr_left (Sim.constPoly_congr h) _) (Sim.symm (hfact b)))

/-! ### Finite Sums of Laurent Polynomials -/

def lpolySum : Nat → (Nat → LPoly) → LPoly
  | 0, _ => []
  | n + 1, F => lpolySum n F ++ F n

theorem xzIntegral_lpolySum (n : Nat) (F : Nat → LPoly) :
    Q.eq (xzIntegral (lpolySum n F)) (sumQ n (fun i => xzIntegral (F i))) := by
  induction n with
  | zero => exact Q.eq_refl _
  | succ k ih =>
      simp only [lpolySum, sumQ]
      exact Q.eq_trans (xzIntegral_append _ _) (Q.add_congr ih (Q.eq_refl _))

theorem Sim.lpolySum_congr (n : Nat) {F G : Nat → LPoly}
    (h : ∀ i, i < n → Sim (F i) (G i)) : Sim (lpolySum n F) (lpolySum n G) := by
  induction n with
  | zero => exact Sim.refl _
  | succ k ih =>
      simp only [lpolySum]
      exact Sim.append_congr
        (ih (fun i hi => h i (Nat.lt_succ_of_lt hi)))
        (h k (Nat.lt_succ_self k))

theorem Sim.lpolySum_append (n : Nat) (F G : Nat → LPoly) :
    Sim (lpolySum n F ++ lpolySum n G) (lpolySum n (fun i => F i ++ G i)) := by
  induction n with
  | zero => exact Sim.refl _
  | succ k ih =>
      simp only [lpolySum]
      let a := lpolySum k F
      let b := F k
      let c := lpolySum k G
      let d := G k
      have hswap : Sim ((a ++ b) ++ (c ++ d)) ((a ++ c) ++ (b ++ d)) :=
        Sim.trans (Sim.append_assoc a b (c ++ d))
          (Sim.trans
            (Sim.append_congr (Sim.refl a)
              (Sim.trans (Sim.symm (Sim.append_assoc b c d))
                (Sim.trans (Sim.append_congr (Sim.append_comm b c) (Sim.refl d))
                  (Sim.append_assoc c b d))))
            (Sim.symm (Sim.append_assoc a c (b ++ d))))
      exact Sim.trans hswap (Sim.append_congr ih (Sim.refl _))

theorem Sim.lpolySum_succ_first (n : Nat) (F : Nat → LPoly) :
    Sim (lpolySum (n + 1) F) (F 0 ++ lpolySum n (fun i => F (i + 1))) := by
  induction n with
  | zero =>
      simp only [lpolySum, List.nil_append, List.append_nil]
      exact Sim.refl _
  | succ k ih =>
      simp only [lpolySum]
      exact Sim.trans (Sim.append_congr ih (Sim.refl _)) (Sim.append_assoc _ _ _)

theorem Sim.mul_lpolySum_left (p : LPoly) (n : Nat) (F : Nat → LPoly) :
    Sim (lpolyMul p (lpolySum n F)) (lpolySum n (fun i => lpolyMul p (F i))) := by
  induction n with
  | zero =>
      simp only [lpolySum]
      exact Sim.mul_comm p []
  | succ k ih =>
      simp only [lpolySum]
      exact Sim.trans (Sim.mul_append_right p _ _) (Sim.append_congr ih (Sim.refl _))

theorem Sim.mul_lpolySum_right (n : Nat) (F : Nat → LPoly) (p : LPoly) :
    Sim (lpolyMul (lpolySum n F) p) (lpolySum n (fun i => lpolyMul (F i) p)) := by
  induction n with
  | zero => exact Sim.refl _
  | succ k ih =>
      simp only [lpolySum]
      exact Sim.trans (Sim.mul_append_left _ _ p) (Sim.append_congr ih (Sim.refl _))

/-! ### Section 4: Binomial Coefficients and Alternating Sums -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => omega
      | succ k' => rfl
  | succ n' ih =>
      cases k with
      | zero => omega
      | succ k' =>
          simp only [choose]
          rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [choose, ih, choose_eq_zero_of_lt (Nat.lt_succ_self k)]

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [choose, choose_zero, ih]
      omega

theorem succ_mul_choose_eq (n k : Nat) :
    (n + 1) * choose n k = (k + 1) * choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => rfl
      | succ k' => simp [choose]
  | succ n' ih =>
      cases k with
      | zero =>
          simp only [Nat.zero_add, choose_zero, choose_one]
          omega
      | succ k' =>
          have h1 := ih k'
          have h2 := ih (k' + 1)
          have hc1 : choose (n' + 1) (k' + 1) = choose n' k' + choose n' (k' + 1) := rfl
          have hc2 : choose (n' + 2) (k' + 2) =
                     choose (n' + 1) (k' + 1) + choose (n' + 1) (k' + 2) := rfl
          rw [hc2]
          calc (n' + 2) * choose (n' + 1) (k' + 1)
              = (n' + 2) * (choose n' k' + choose n' (k' + 1)) := by rw [hc1]
            _ = (n' + 1) * choose n' k' + choose n' k' +
                ((n' + 1) * choose n' (k' + 1) + choose n' (k' + 1)) := by
                  rw [Nat.mul_add, Nat.add_mul (n' + 1) 1, Nat.add_mul (n' + 1) 1,
                      Nat.one_mul, Nat.one_mul]
            _ = (k' + 1) * choose (n' + 1) (k' + 1) + choose n' k' +
                ((k' + 2) * choose (n' + 1) (k' + 2) + choose n' (k' + 1)) := by
                  rw [h1, h2]
            _ = (k' + 1) * choose (n' + 1) (k' + 1) + (choose n' k' + choose n' (k' + 1)) +
                (k' + 2) * choose (n' + 1) (k' + 2) := by omega
            _ = (k' + 1) * choose (n' + 1) (k' + 1) + choose (n' + 1) (k' + 1) +
                (k' + 2) * choose (n' + 1) (k' + 2) := by rw [← hc1]
            _ = (k' + 2) * choose (n' + 1) (k' + 1) +
                (k' + 2) * choose (n' + 1) (k' + 2) := by
                  have hstep : (k' + 1) * choose (n' + 1) (k' + 1) + choose (n' + 1) (k' + 1) =
                               (k' + 2) * choose (n' + 1) (k' + 1) := by
                    rw [Nat.add_mul (k' + 1) 1, Nat.one_mul]
                  rw [hstep]
            _ = (k' + 2) * (choose (n' + 1) (k' + 1) + choose (n' + 1) (k' + 2)) := by
                  rw [← Nat.mul_add]

theorem choose_symm_aux (n : Nat) : ∀ a b : Nat, a + b = n → choose n b = choose n a := by
  induction n with
  | zero =>
      intro a b hab
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; rfl
  | succ n' ih =>
      intro a b hab
      cases a with
      | zero =>
          have hb : b = n' + 1 := by omega
          subst hb
          rw [choose_self, choose_zero]
      | succ a' =>
          cases b with
          | zero =>
              have ha : a' + 1 = n' + 1 := by omega
              rw [ha, choose_zero, choose_self]
          | succ b' =>
              simp only [choose]
              rw [ih (a' + 1) b' (by omega), ih a' (b' + 1) (by omega), Nat.add_comm]

theorem choose_symm (a b : Nat) : choose (a + b) b = choose (a + b) a :=
  choose_symm_aux (a + b) a b rfl

theorem absorb_left (a b : Nat) :
    (a + 1) * choose (a + b + 1) b = (a + b + 1) * choose (a + b) b := by
  have h1 : choose (a + b + 1) b = choose (a + b + 1) (a + 1) := by
    have := choose_symm (a + 1) b
    have heq : a + 1 + b = a + b + 1 := by omega
    rw [heq] at this
    exact this
  have h2 : choose (a + b) b = choose (a + b) a := choose_symm a b
  rw [h1, h2]
  exact (succ_mul_choose_eq (a + b) a).symm

theorem absorb_right (a b : Nat) :
    (b + 1) * choose (a + b + 1) (b + 1) = (a + 1) * choose (a + b + 1) b := by
  rw [absorb_left a b]
  exact (succ_mul_choose_eq (a + b) b).symm

def negOnePow : Nat → Int
  | 0 => 1
  | k + 1 => -negOnePow k

theorem negOnePow_ne_zero (k : Nat) : negOnePow k ≠ 0 := by
  induction k with
  | zero => decide
  | succ m ih =>
      simp only [negOnePow]
      omega

def altBinomSum (n : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => altBinomSum n m + negOnePow m * Int.ofNat (choose n m)

theorem altBinomSum_succ (n' m : Nat) :
    altBinomSum (n' + 1) (m + 1) = negOnePow m * Int.ofNat (choose n' m) := by
  induction m with
  | zero =>
      simp [altBinomSum, negOnePow, choose]
  | succ k ih =>
      change altBinomSum (n' + 1) (k + 1) +
             negOnePow (k + 1) * Int.ofNat (choose (n' + 1) (k + 1)) =
             negOnePow (k + 1) * Int.ofNat (choose n' (k + 1))
      rw [ih]
      have hc : choose (n' + 1) (k + 1) = choose n' k + choose n' (k + 1) := rfl
      rw [hc, ofNat_add]
      simp only [negOnePow, Int.neg_mul, Int.mul_add]
      omega

theorem altBinomSum_full_zero (n' : Nat) :
    altBinomSum (n' + 1) (n' + 2) = 0 := by
  rw [altBinomSum_succ n' (n' + 1), choose_eq_zero_of_lt (Nat.lt_succ_self n')]
  simp

theorem altBinomSum_init (n' : Nat) :
    altBinomSum (n' + 1) (n' + 1) = negOnePow n' := by
  rw [altBinomSum_succ n' n', choose_self n']
  simp

/-! ### Section 5: Binomial Theorem in `LPoly` under `Sim` -/

theorem lpolyPow_add_sim (A B : LPoly) (n : Nat) :
    Sim (lpolyPow (A ++ B) n)
        (lpolySum (n + 1) (fun k =>
          lpolyMul (constPoly (Q.ofNat (choose n k)))
                   (lpolyMul (lpolyPow A (n - k)) (lpolyPow B k)))) := by
  induction n with
  | zero =>
      simp only [lpolyPow, lpolySum, List.nil_append, Nat.sub_zero, choose_zero, constPoly]
      exact Sim.symm (Sim.trans (Sim.mul_congr_right _ (Sim.one_mul _)) (Sim.one_mul _))
  | succ m ih =>
      let T : Nat → LPoly := fun k =>
        lpolyMul (constPoly (Q.ofNat (choose m k)))
                 (lpolyMul (lpolyPow A (m - k)) (lpolyPow B k))
      let S : Nat → LPoly := fun k =>
        lpolyMul (constPoly (Q.ofNat (choose (m + 1) k)))
                 (lpolyMul (lpolyPow A (m + 1 - k)) (lpolyPow B k))
      have hstep : Sim (lpolyPow (A ++ B) (m + 1))
                       (lpolySum (m + 1) (fun k => lpolyMul (T k) A) ++
                        lpolySum (m + 1) (fun k => lpolyMul (T k) B)) :=
        Sim.trans (Sim.mul_congr_left ih (A ++ B))
          (Sim.trans (Sim.mul_append_right _ A B)
            (Sim.append_congr (Sim.mul_lpolySum_right (m + 1) T A)
                              (Sim.mul_lpolySum_right (m + 1) T B)))
      have hA_split : Sim (lpolySum (m + 1) (fun k => lpolyMul (T k) A))
                          (lpolyMul (T 0) A ++ lpolySum m (fun k => lpolyMul (T (k + 1)) A)) :=
        Sim.lpolySum_succ_first m (fun k => lpolyMul (T k) A)
      have hB_split : lpolySum (m + 1) (fun k => lpolyMul (T k) B) =
                      lpolySum m (fun k => lpolyMul (T k) B) ++ lpolyMul (T m) B := rfl
      have hfirst : Sim (lpolyMul (T 0) A) (S 0) := by
        dsimp only [T, S]
        simp only [Nat.sub_zero, choose_zero, lpolyPow]
        have h1 : Sim (lpolyMul (lpolyMul (lpolyPow A m) [(0, 0, Q.one)]) A)
                      (lpolyMul (lpolyMul (lpolyPow A m) A) [(0, 0, Q.one)]) :=
          Sim.trans (Sim.mul_congr_left (Sim.mul_one _) A)
            (Sim.symm (Sim.mul_one _))
        exact Sim.trans (Sim.mul_assoc _ _ A) (Sim.mul_congr_right _ h1)
      have hlast : Sim (lpolyMul (T m) B) (S (m + 1)) := by
        dsimp only [T, S]
        simp only [Nat.sub_self, choose_self, lpolyPow]
        have h1 : Sim (lpolyMul (lpolyMul [(0, 0, Q.one)] (lpolyPow B m)) B)
                      (lpolyMul [(0, 0, Q.one)] (lpolyMul (lpolyPow B m) B)) :=
          Sim.mul_assoc _ _ _
        exact Sim.trans (Sim.mul_assoc _ _ B) (Sim.mul_congr_right _ h1)
      have hmid : Sim (lpolySum m (fun k => lpolyMul (T (k + 1)) A) ++
                       lpolySum m (fun k => lpolyMul (T k) B))
                      (lpolySum m (fun k => S (k + 1))) := by
        refine Sim.trans (Sim.lpolySum_append m _ _) (Sim.lpolySum_congr m ?_)
        intro k hk
        dsimp only [T, S]
        have hsub : m - k = (m - (k + 1)) + 1 := by omega
        have hsub2 : m + 1 - (k + 1) = m - k := by omega
        rw [hsub2]
        have hTA : Sim (lpolyMul (lpolyMul (constPoly (Q.ofNat (choose m (k + 1))))
                                           (lpolyMul (lpolyPow A (m - (k + 1))) (lpolyPow B (k + 1)))) A)
                       (lpolyMul (constPoly (Q.ofNat (choose m (k + 1))))
                                 (lpolyMul (lpolyPow A (m - k)) (lpolyPow B (k + 1)))) := by
          rw [hsub]
          simp only [lpolyPow]
          have hcomm : Sim (lpolyMul (lpolyMul (lpolyPow A (m - (k + 1))) (lpolyPow B (k + 1))) A)
                           (lpolyMul (lpolyMul (lpolyPow A (m - (k + 1))) A) (lpolyPow B (k + 1))) :=
            Sim.trans (Sim.mul_assoc _ _ _)
              (Sim.trans (Sim.mul_congr_right _ (Sim.mul_comm _ A))
                (Sim.symm (Sim.mul_assoc _ _ _)))
          exact Sim.trans (Sim.mul_assoc _ _ A) (Sim.mul_congr_right _ hcomm)
        have hTB : Sim (lpolyMul (lpolyMul (constPoly (Q.ofNat (choose m k)))
                                           (lpolyMul (lpolyPow A (m - k)) (lpolyPow B k))) B)
                       (lpolyMul (constPoly (Q.ofNat (choose m k)))
                                 (lpolyMul (lpolyPow A (m - k)) (lpolyPow B (k + 1)))) := by
          simp only [lpolyPow]
          exact Sim.trans (Sim.mul_assoc _ _ B)
            (Sim.mul_congr_right _ (Sim.mul_assoc _ _ B))
        have hsum := Sim.append_congr hTA hTB
        have hfact := Sim.symm (Sim.mul_append_left
          (constPoly (Q.ofNat (choose m (k + 1))))
          (constPoly (Q.ofNat (choose m k)))
          (lpolyMul (lpolyPow A (m - k)) (lpolyPow B (k + 1))))
        have hcoef : Sim (constPoly (Q.ofNat (choose m (k + 1))) ++ constPoly (Q.ofNat (choose m k)))
                         (constPoly (Q.ofNat (choose (m + 1) (k + 1)))) := by
          refine Sim.trans (Sim.constPoly_add _ _) (Sim.constPoly_congr ?_)
          have hadd := Q.ofNat_add (choose m (k + 1)) (choose m k)
          have hcomm : choose m (k + 1) + choose m k = choose (m + 1) (k + 1) := by
            simp only [choose]
            omega
          rw [hcomm] at hadd
          exact hadd
        exact Sim.trans hsum (Sim.trans hfact (Sim.mul_congr_left hcoef _))
      have hrearr : Sim ((lpolyMul (T 0) A ++ lpolySum m (fun k => lpolyMul (T (k + 1)) A)) ++
                         (lpolySum m (fun k => lpolyMul (T k) B) ++ lpolyMul (T m) B))
                        ((lpolyMul (T 0) A ++
                          (lpolySum m (fun k => lpolyMul (T (k + 1)) A) ++
                           lpolySum m (fun k => lpolyMul (T k) B))) ++ lpolyMul (T m) B) := by
        let p1 := lpolyMul (T 0) A
        let p2 := lpolySum m (fun k => lpolyMul (T (k + 1)) A)
        let p3 := lpolySum m (fun k => lpolyMul (T k) B)
        let p4 := lpolyMul (T m) B
        exact Sim.trans (Sim.append_assoc p1 p2 (p3 ++ p4))
          (Sim.trans (Sim.append_congr (Sim.refl p1) (Sim.symm (Sim.append_assoc p2 p3 p4)))
            (Sim.symm (Sim.append_assoc p1 (p2 ++ p3) p4)))
      have hcomb : Sim ((lpolyMul (T 0) A ++
                          (lpolySum m (fun k => lpolyMul (T (k + 1)) A) ++
                           lpolySum m (fun k => lpolyMul (T k) B))) ++ lpolyMul (T m) B)
                       ((S 0 ++ lpolySum m (fun k => S (k + 1))) ++ S (m + 1)) :=
        Sim.append_congr (Sim.append_congr hfirst hmid) hlast
      have htarget : Sim ((S 0 ++ lpolySum m (fun k => S (k + 1))) ++ S (m + 1))
                         (lpolySum (m + 2) S) :=
        Sim.append_congr (Sim.symm (Sim.lpolySum_succ_first m S)) (Sim.refl _)
      exact Sim.trans hstep
        (Sim.trans (by rw [hB_split]; exact Sim.append_congr hA_split (Sim.refl _))
          (Sim.trans hrearr (Sim.trans hcomb htarget)))

/-! ### Section 6: `z`-Free Polynomials and the Euler Beta Integral Identity -/

def AllZZero : LPoly → Prop
  | [] => True
  | t :: ts => t.2.1 = 0 ∧ AllZZero ts

theorem AllZZero_append {p q : LPoly} (hp : AllZZero p) (hq : AllZZero q) :
    AllZZero (p ++ q) := by
  induction p with
  | nil => exact hq
  | cons t ts ih => exact ⟨hp.1, ih hp.2⟩

theorem AllZZero_scaleTerm {t : Nat × Int × Q} {q : LPoly} (ht : t.2.1 = 0) (hq : AllZZero q) :
    AllZZero (lpolyScaleTerm t q) := by
  induction q with
  | nil => trivial
  | cons u us ih =>
      refine ⟨?_, ih hq.2⟩
      simp only [termMul, ht, hq.1]
      rfl

theorem AllZZero_mul {p q : LPoly} (hp : AllZZero p) (hq : AllZZero q) :
    AllZZero (lpolyMul p q) := by
  induction p with
  | nil => trivial
  | cons t ts ih =>
      exact AllZZero_append (AllZZero_scaleTerm hp.1 hq) (ih hp.2)

theorem AllZZero_pow {p : LPoly} (hp : AllZZero p) (n : Nat) :
    AllZZero (lpolyPow p n) := by
  induction n with
  | zero => exact ⟨rfl, trivial⟩
  | succ k ih => exact AllZZero_mul ih hp

theorem xzIntegral_shiftZ_ne {p : LPoly} (hp : AllZZero p) {k : Int} (hk : k ≠ 0) (c : Q) :
    Q.eq (xzIntegral (lpolyMul [(0, k, c)] p)) Q.zero := by
  simp only [lpolyMul, List.append_nil]
  induction p with
  | nil => exact Q.eq_refl _
  | cons u us ih =>
      simp only [lpolyScaleTerm, xzIntegral]
      have hu : Q.eq (termIntegral (termMul (0, k, c) u)) Q.zero := by
        unfold termIntegral termMul
        have hu0 : u.2.1 = 0 := hp.1
        have hne : k + u.2.1 ≠ 0 := by rw [hu0, Int.add_zero]; exact hk
        simp [hne]
        exact Q.eq_refl _
      exact Q.eq_trans (Q.add_congr hu (ih hp.2)) (Q.add_zero Q.zero)

theorem xzIntegral_shiftZ_zero {p : LPoly} (hp : AllZZero p) (c : Q) :
    Q.eq (xzIntegral (lpolyMul [(0, 0, c)] p)) (Q.mul c (xzIntegral p)) := by
  simp only [lpolyMul, List.append_nil]
  induction p with
  | nil => exact Q.eq_symm (Q.mul_zero c)
  | cons u us ih =>
      simp only [lpolyScaleTerm, xzIntegral]
      have hu : Q.eq (termIntegral (termMul (0, 0, c) u)) (Q.mul c (termIntegral u)) := by
        unfold termIntegral termMul
        have hu0 : u.2.1 = 0 := hp.1
        simp only [hu0, Nat.zero_add, Int.add_zero, ↓reduceIte]
        unfold Q.eq Q.mul
        dsimp only
        rw [Nat.mul_assoc]
      exact Q.eq_trans (Q.add_congr hu (ih hp.2)) (Q.eq_symm (Q.mul_add _ _ _))

def oneMinusX : LPoly := [(0, 0, Q.one), (1, 0, Q.neg Q.one)]

theorem AllZZero_oneMinusX : AllZZero oneMinusX := ⟨rfl, rfl, trivial⟩

def betaPoly (a b : Nat) : LPoly :=
  lpolyMul (lpolyPow oneMinusX a) [(b, 0, Q.one)]

theorem AllZZero_betaPoly (a b : Nat) : AllZZero (betaPoly a b) :=
  AllZZero_mul (AllZZero_pow AllZZero_oneMinusX a) ⟨rfl, trivial⟩

theorem betaPoly_succ_sim (a b : Nat) :
    Sim (betaPoly (a + 1) b)
        (betaPoly a b ++ lpolyMul (constPoly (Q.neg Q.one)) (betaPoly a (b + 1))) := by
  unfold betaPoly
  simp only [lpolyPow]
  have h1 : Sim (lpolyMul (lpolyMul (lpolyPow oneMinusX a) oneMinusX) [(b, 0, Q.one)])
                (lpolyMul (lpolyPow oneMinusX a) (lpolyMul oneMinusX [(b, 0, Q.one)])) :=
    Sim.mul_assoc _ _ _
  have h2 : Sim (lpolyMul oneMinusX [(b, 0, Q.one)])
                ([(b, 0, Q.one)] ++ lpolyMul (constPoly (Q.neg Q.one)) [(b + 1, 0, Q.one)]) := by
    have hmul : lpolyMul oneMinusX [(b, 0, Q.one)] =
                [(0 + b, 0 + 0, Q.mul Q.one Q.one), (1 + b, 0 + 0, Q.mul (Q.neg Q.one) Q.one)] := rfl
    have hrhs : [(b, 0, Q.one)] ++ lpolyMul (constPoly (Q.neg Q.one)) [(b + 1, 0, Q.one)] =
                [(b, 0, Q.one), (0 + (b + 1), 0 + 0, Q.mul (Q.neg Q.one) Q.one)] := rfl
    rw [hmul, hrhs]
    have ht1 : Sim [(0 + b, 0 + 0, Q.mul Q.one Q.one)] [(b, 0, Q.one)] := by
      simp only [Nat.zero_add, Int.add_zero]
      exact Sim.monomial_congr b 0 (Q.one_mul Q.one)
    have ht2 : Sim [(1 + b, 0 + 0, Q.mul (Q.neg Q.one) Q.one)]
                   [(0 + (b + 1), 0 + 0, Q.mul (Q.neg Q.one) Q.one)] := by
      have heq : 1 + b = 0 + (b + 1) := by omega
      rw [heq]
      exact Sim.refl _
    exact Sim.append_congr ht1 ht2
  have h3 := Sim.trans h1 (Sim.mul_congr_right _ h2)
  have h4 := Sim.trans h3 (Sim.mul_append_right _ _ _)
  have h5 : Sim (lpolyMul (lpolyPow oneMinusX a) (lpolyMul (constPoly (Q.neg Q.one)) [(b + 1, 0, Q.one)]))
                (lpolyMul (constPoly (Q.neg Q.one)) (lpolyMul (lpolyPow oneMinusX a) [(b + 1, 0, Q.one)])) :=
    Sim.trans (Sim.symm (Sim.mul_assoc _ _ _))
      (Sim.trans (Sim.mul_congr_left (Sim.mul_comm _ _) _)
        (Sim.mul_assoc _ _ _))
  exact Sim.trans h4 (Sim.append_congr (Sim.refl _) h5)

theorem betaIntegral (a b : Nat) :
    Q.eq (Q.mul (Q.ofNat (choose (a + b) b)) (xzIntegral (betaPoly a b)))
         (Q.invNat (a + b + 1) (Nat.succ_pos _)) := by
  induction a generalizing b with
  | zero =>
      simp only [Nat.zero_add, choose_self, betaPoly, lpolyPow, lpolyMul, lpolyScaleTerm,
                 termMul, List.append_nil, xzIntegral, termIntegral, Int.add_zero, ↓reduceIte]
      unfold Q.eq Q.mul Q.add Q.ofNat Q.ofInt Q.invNat Q.one Q.zero
      simp
  | succ a' ih =>
      have hrec : Q.eq (xzIntegral (betaPoly (a' + 1) b))
                       (Q.add (xzIntegral (betaPoly a' b))
                              (Q.mul (Q.neg Q.one) (xzIntegral (betaPoly a' (b + 1))))) :=
        Q.eq_trans (Sim.xzIntegral_eq (betaPoly_succ_sim a' b))
          (Q.eq_trans (xzIntegral_append _ _)
            (Q.add_congr (Q.eq_refl _)
              (xzIntegral_shiftZ_zero (AllZZero_betaPoly a' (b + 1)) (Q.neg Q.one))))
      have hcoef : Q.eq (Q.mul (Q.ofNat (a' + 1))
                               (Q.mul (Q.ofNat (choose (a' + 1 + b) b))
                                      (xzIntegral (betaPoly (a' + 1) b))))
                        (Q.mul (Q.ofNat (a' + 1))
                               (Q.invNat (a' + 1 + b + 1) (Nat.succ_pos _))) := by
        let R := Q.add (xzIntegral (betaPoly a' b))
                       (Q.mul (Q.neg Q.one) (xzIntegral (betaPoly a' (b + 1))))
        have hmul_rec := Q.mul_congr (Q.eq_refl (Q.ofNat (a' + 1)))
          (Q.mul_congr (Q.eq_refl (Q.ofNat (choose (a' + 1 + b) b))) hrec)
        have hdist : Q.eq (Q.mul (Q.ofNat (a' + 1)) (Q.mul (Q.ofNat (choose (a' + 1 + b) b)) R))
                          (Q.add (Q.mul (Q.mul (Q.ofNat (a' + 1)) (Q.ofNat (choose (a' + 1 + b) b)))
                                        (xzIntegral (betaPoly a' b)))
                                 (Q.mul (Q.neg Q.one)
                                        (Q.mul (Q.mul (Q.ofNat (a' + 1)) (Q.ofNat (choose (a' + 1 + b) b)))
                                               (xzIntegral (betaPoly a' (b + 1)))))) := by
          have s1 := Q.eq_symm (Q.mul_assoc (Q.ofNat (a' + 1)) (Q.ofNat (choose (a' + 1 + b) b)) R)
          have s2 := Q.mul_add (Q.mul (Q.ofNat (a' + 1)) (Q.ofNat (choose (a' + 1 + b) b)))
                               (xzIntegral (betaPoly a' b))
                               (Q.mul (Q.neg Q.one) (xzIntegral (betaPoly a' (b + 1))))
          have s3 : Q.eq (Q.mul (Q.mul (Q.ofNat (a' + 1)) (Q.ofNat (choose (a' + 1 + b) b)))
                                (Q.mul (Q.neg Q.one) (xzIntegral (betaPoly a' (b + 1)))))
                         (Q.mul (Q.neg Q.one)
                                (Q.mul (Q.mul (Q.ofNat (a' + 1)) (Q.ofNat (choose (a' + 1 + b) b)))
                                       (xzIntegral (betaPoly a' (b + 1))))) :=
            Q.eq_trans (Q.eq_symm (Q.mul_assoc _ _ _))
              (Q.eq_trans (Q.mul_congr (Q.mul_comm _ _) (Q.eq_refl _))
                (Q.mul_assoc _ _ _))
          exact Q.eq_trans s1 (Q.eq_trans s2 (Q.add_congr (Q.eq_refl _) s3))
        have hidx : a' + 1 + b = a' + b + 1 := by omega
        have hterm1 : Q.eq (Q.mul (Q.mul (Q.ofNat (a' + 1)) (Q.ofNat (choose (a' + 1 + b) b)))
                                  (xzIntegral (betaPoly a' b)))
                           Q.one := by
          have habs : Q.eq (Q.mul (Q.ofNat (a' + 1)) (Q.ofNat (choose (a' + 1 + b) b)))
                           (Q.mul (Q.ofNat (a' + b + 1)) (Q.ofNat (choose (a' + b) b))) := by
            refine Q.eq_trans (Q.ofNat_mul _ _) ?_
            rw [hidx, absorb_left a' b]
            exact Q.eq_symm (Q.ofNat_mul _ _)
          exact Q.eq_trans (Q.mul_congr habs (Q.eq_refl _))
            (Q.eq_trans (Q.mul_assoc _ _ _)
              (Q.eq_trans (Q.mul_congr (Q.eq_refl _) (ih b))
                (Q.mul_ofNat_invNat (a' + b + 1) (Nat.succ_pos _))))
        have hterm2 : Q.eq (Q.mul (Q.mul (Q.ofNat (a' + 1)) (Q.ofNat (choose (a' + 1 + b) b)))
                                  (xzIntegral (betaPoly a' (b + 1))))
                           (Q.mul (Q.ofNat (b + 1)) (Q.invNat (a' + b + 2) (Nat.succ_pos _))) := by
          have habs : Q.eq (Q.mul (Q.ofNat (a' + 1)) (Q.ofNat (choose (a' + 1 + b) b)))
                           (Q.mul (Q.ofNat (b + 1)) (Q.ofNat (choose (a' + (b + 1)) (b + 1)))) := by
            refine Q.eq_trans (Q.ofNat_mul _ _) ?_
            have hidx2 : a' + (b + 1) = a' + b + 1 := by omega
            rw [hidx, ← absorb_right a' b, ← hidx2]
            exact Q.eq_symm (Q.ofNat_mul _ _)
          have hih2 := ih (b + 1)
          have hinv_eq : Q.eq (Q.invNat (a' + (b + 1) + 1) (Nat.succ_pos _))
                              (Q.invNat (a' + b + 2) (Nat.succ_pos _)) := by
            unfold Q.eq Q.invNat
            dsimp only
            simp only [Int.one_mul, Int.ofNat_eq_natCast]
            omega
          exact Q.eq_trans (Q.mul_congr habs (Q.eq_refl _))
            (Q.eq_trans (Q.mul_assoc _ _ _)
              (Q.mul_congr (Q.eq_refl _) (Q.eq_trans hih2 hinv_eq)))
        have hfinal := Q.one_add_neg_mul_invNat a' b
        have hinv_eq2 : Q.eq (Q.invNat (a' + b + 2) (Nat.succ_pos _))
                             (Q.invNat (a' + 1 + b + 1) (Nat.succ_pos _)) := by
          unfold Q.eq Q.invNat
          dsimp only
          simp only [Int.one_mul, Int.ofNat_eq_natCast]
          omega
        exact Q.eq_trans hmul_rec
          (Q.eq_trans hdist
            (Q.eq_trans (Q.add_congr hterm1 (Q.mul_congr (Q.eq_refl _) hterm2))
              (Q.eq_trans hfinal (Q.mul_congr (Q.eq_refl _) hinv_eq2))))
      exact Q.eq_of_mul_left_cancel (Nat.succ_pos a') hcoef

/-! ### Section 7: The Counterexample and Disproof of the `xz`-Conjecture -/

def witnessU : LPoly := [(0, 0, Q.one), (0, -1, Q.neg Q.one)]

def witnessV : LPoly := oneMinusX ++ [(1, 1, Q.one)]

def witnessF : LPoly := lpolyMul witnessU witnessV

def witnessG : LPoly := [(0, -1, Q.one)]

theorem pow_neg_z_inv_sim (a : Nat) :
    Sim (lpolyPow [(0, -1, Q.neg Q.one)] a)
        [(0, -Int.ofNat a, Q.ofInt (negOnePow a))] := by
  induction a with
  | zero => exact Sim.refl _
  | succ k ih =>
      simp only [lpolyPow]
      refine Sim.trans (Sim.mul_congr_left ih _) ?_
      refine Sim.trans (Sim.monomial_mul 0 0 (-Int.ofNat k) (-1) _ _) ?_
      have hk : (-Int.ofNat k) + (-1) = -Int.ofNat (k + 1) := by
        simp only [Int.ofNat_eq_natCast]
        omega
      rw [Nat.zero_add, hk]
      refine Sim.monomial_congr 0 (-Int.ofNat (k + 1)) ?_
      unfold Q.eq Q.mul Q.ofInt Q.neg Q.one
      simp [negOnePow]

theorem pow_x_z_sim (b : Nat) :
    Sim (lpolyPow [(1, 1, Q.one)] b)
        [(b, Int.ofNat b, Q.one)] := by
  induction b with
  | zero => exact Sim.refl _
  | succ k ih =>
      simp only [lpolyPow]
      refine Sim.trans (Sim.mul_congr_left ih _) ?_
      refine Sim.trans (Sim.monomial_mul k 1 (Int.ofNat k) 1 Q.one Q.one) ?_
      have hk : Int.ofNat k + 1 = Int.ofNat (k + 1) := by
        simp only [Int.ofNat_eq_natCast]
        omega
      rw [hk]
      exact Sim.monomial_congr (k + 1) (Int.ofNat (k + 1)) (Q.one_mul Q.one)

theorem witnessU_pow_sim (n : Nat) :
    Sim (lpolyPow witnessU n)
        (lpolySum (n + 1) (fun a =>
          [(0, -Int.ofNat a, Q.ofInt (negOnePow a * Int.ofNat (choose n a)))])) := by
  have hu : witnessU = [(0, 0, Q.one)] ++ [(0, -1, Q.neg Q.one)] := rfl
  rw [hu]
  refine Sim.trans (lpolyPow_add_sim [(0, 0, Q.one)] [(0, -1, Q.neg Q.one)] n)
                   (Sim.lpolySum_congr (n + 1) ?_)
  intro a _
  have h1 := Sim.mul_congr (Sim.pow_one (n - a)) (pow_neg_z_inv_sim a)
  have h2 := Sim.trans h1 (Sim.one_mul _)
  have h3 := Sim.mul_congr_right (constPoly (Q.ofNat (choose n a))) h2
  have h4 := Sim.trans h3 (Sim.monomial_mul 0 0 0 (-Int.ofNat a) _ _)
  simp only [Nat.zero_add, Int.zero_add] at h4
  refine Sim.trans h4 (Sim.monomial_congr 0 (-Int.ofNat a) ?_)
  unfold Q.eq Q.mul Q.ofNat Q.ofInt
  simp [Int.mul_comm]

theorem witnessV_pow_sim (n : Nat) :
    Sim (lpolyPow witnessV n)
        (lpolySum (n + 1) (fun b =>
          lpolyMul [(0, Int.ofNat b, Q.ofNat (choose n b))] (betaPoly (n - b) b))) := by
  unfold witnessV
  refine Sim.trans (lpolyPow_add_sim oneMinusX [(1, 1, Q.one)] n)
                   (Sim.lpolySum_congr (n + 1) ?_)
  intro b _
  have h1 := Sim.mul_congr_right (lpolyPow oneMinusX (n - b)) (pow_x_z_sim b)
  have hsplit : Sim [(b, Int.ofNat b, Q.one)]
                    (lpolyMul [(0, Int.ofNat b, Q.one)] [(b, 0, Q.one)]) := by
    refine Sim.symm (Sim.trans (Sim.monomial_mul 0 b (Int.ofNat b) 0 Q.one Q.one) ?_)
    simp only [Nat.zero_add, Int.add_zero]
    exact Sim.monomial_congr b (Int.ofNat b) (Q.one_mul Q.one)
  have h2 := Sim.trans h1 (Sim.mul_congr_right _ hsplit)
  have h3 : Sim (lpolyMul (lpolyPow oneMinusX (n - b))
                          (lpolyMul [(0, Int.ofNat b, Q.one)] [(b, 0, Q.one)]))
                (lpolyMul [(0, Int.ofNat b, Q.one)] (betaPoly (n - b) b)) :=
    Sim.trans (Sim.symm (Sim.mul_assoc _ _ _))
      (Sim.trans (Sim.mul_congr_left (Sim.mul_comm _ _) _)
        (Sim.mul_assoc _ _ _))
  have h4 := Sim.mul_congr_right (constPoly (Q.ofNat (choose n b))) (Sim.trans h2 h3)
  have h5 := Sim.trans h4 (Sim.symm (Sim.mul_assoc _ _ _))
  have h6 : Sim (lpolyMul (constPoly (Q.ofNat (choose n b))) [(0, Int.ofNat b, Q.one)])
                [(0, Int.ofNat b, Q.ofNat (choose n b))] := by
    refine Sim.trans (Sim.monomial_mul 0 0 0 (Int.ofNat b) _ _) ?_
    simp only [Nat.zero_add, Int.zero_add]
    exact Sim.monomial_congr 0 (Int.ofNat b) (Q.mul_one _)
  exact Sim.trans h5 (Sim.mul_congr_left h6 _)

theorem shift_mul_witnessF_pow_integral (s : Int) (n : Nat) :
    Q.eq (xzIntegral (lpolyMul [(0, s, Q.one)] (lpolyPow witnessF n)))
         (sumQ (n + 1) (fun a =>
           sumQ (n + 1) (fun b =>
             xzIntegral (lpolyMul
               [(0, s + (-Int.ofNat a) + Int.ofNat b,
                 Q.mul (Q.ofInt (negOnePow a * Int.ofNat (choose n a)))
                       (Q.ofNat (choose n b)))]
               (betaPoly (n - b) b))))) := by
  let FU : Nat → LPoly := fun a =>
    [(0, -Int.ofNat a, Q.ofInt (negOnePow a * Int.ofNat (choose n a)))]
  let FV : Nat → LPoly := fun b =>
    lpolyMul [(0, Int.ofNat b, Q.ofNat (choose n b))] (betaPoly (n - b) b)
  have hF : Sim (lpolyPow witnessF n) (lpolyMul (lpolyPow witnessU n) (lpolyPow witnessV n)) :=
    Sim.pow_mul witnessU witnessV n
  have h1 : Sim (lpolyMul [(0, s, Q.one)] (lpolyPow witnessF n))
                (lpolyMul [(0, s, Q.one)] (lpolyMul (lpolySum (n + 1) FU) (lpolySum (n + 1) FV))) :=
    Sim.mul_congr_right _ (Sim.trans hF (Sim.mul_congr (witnessU_pow_sim n) (witnessV_pow_sim n)))
  have h2 : Sim (lpolyMul [(0, s, Q.one)] (lpolyMul (lpolySum (n + 1) FU) (lpolySum (n + 1) FV)))
                (lpolySum (n + 1) (fun a =>
                  lpolySum (n + 1) (fun b =>
                    lpolyMul [(0, s + (-Int.ofNat a) + Int.ofNat b,
                              Q.mul (Q.ofInt (negOnePow a * Int.ofNat (choose n a)))
                                    (Q.ofNat (choose n b)))]
                             (betaPoly (n - b) b)))) := by
    have s1 := Sim.mul_congr_right [(0, s, Q.one)]
      (Sim.mul_lpolySum_right (n + 1) FU (lpolySum (n + 1) FV))
    have s2 := Sim.trans s1 (Sim.mul_lpolySum_left [(0, s, Q.one)] (n + 1)
      (fun a => lpolyMul (FU a) (lpolySum (n + 1) FV)))
    refine Sim.trans s2 (Sim.lpolySum_congr (n + 1) ?_)
    intro a _
    have s3 := Sim.mul_congr_right [(0, s, Q.one)]
      (Sim.mul_lpolySum_left (FU a) (n + 1) FV)
    have s4 := Sim.trans s3 (Sim.mul_lpolySum_left [(0, s, Q.one)] (n + 1)
      (fun b => lpolyMul (FU a) (FV b)))
    refine Sim.trans s4 (Sim.lpolySum_congr (n + 1) ?_)
    intro b _
    dsimp only [FU, FV]
    have m1 : Sim (lpolyMul [(0, s, Q.one)]
                    (lpolyMul [(0, -Int.ofNat a, Q.ofInt (negOnePow a * Int.ofNat (choose n a)))]
                              (lpolyMul [(0, Int.ofNat b, Q.ofNat (choose n b))] (betaPoly (n - b) b))))
                  (lpolyMul (lpolyMul (lpolyMul [(0, s, Q.one)]
                                                [(0, -Int.ofNat a, Q.ofInt (negOnePow a * Int.ofNat (choose n a)))])
                                      [(0, Int.ofNat b, Q.ofNat (choose n b))])
                            (betaPoly (n - b) b)) :=
      Sim.trans (Sim.symm (Sim.mul_assoc _ _ _)) (Sim.symm (Sim.mul_assoc _ _ _))
    have m2 : Sim (lpolyMul [(0, s, Q.one)]
                            [(0, -Int.ofNat a, Q.ofInt (negOnePow a * Int.ofNat (choose n a)))])
                  [(0, s + (-Int.ofNat a), Q.ofInt (negOnePow a * Int.ofNat (choose n a)))] := by
      refine Sim.trans (Sim.monomial_mul 0 0 s (-Int.ofNat a) _ _) ?_
      exact Sim.monomial_congr 0 (s + (-Int.ofNat a)) (Q.one_mul _)
    have m3 : Sim (lpolyMul (lpolyMul [(0, s, Q.one)]
                                      [(0, -Int.ofNat a, Q.ofInt (negOnePow a * Int.ofNat (choose n a)))])
                            [(0, Int.ofNat b, Q.ofNat (choose n b))])
                  [(0, s + (-Int.ofNat a) + Int.ofNat b,
                    Q.mul (Q.ofInt (negOnePow a * Int.ofNat (choose n a)))
                          (Q.ofNat (choose n b)))] :=
      Sim.trans (Sim.mul_congr_left m2 _) (Sim.monomial_mul 0 0 _ _ _ _)
    exact Sim.trans m1 (Sim.mul_congr_left m3 _)
  have hI := Sim.xzIntegral_eq (Sim.trans h1 h2)
  refine Q.eq_trans hI (Q.eq_trans (xzIntegral_lpolySum (n + 1) _) (sumQ_congr (n + 1) ?_))
  intro a _
  exact xzIntegral_lpolySum (n + 1) _

theorem sumQ_altBinom (n m : Nat) :
    Q.eq (sumQ m (fun a => Q.ofInt (negOnePow a * Int.ofNat (choose n a))))
         (Q.ofInt (altBinomSum n m)) := by
  induction m with
  | zero => exact Q.eq_refl _
  | succ k ih =>
      simp only [sumQ, altBinomSum]
      exact Q.eq_trans (Q.add_congr ih (Q.eq_refl _)) (Q.ofInt_add _ _)

theorem witnessF_pow_integral_zero (n : Nat) (hn : 1 ≤ n) :
    Q.eq (xzIntegral (lpolyPow witnessF n)) Q.zero := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have h0 := Q.eq_trans (Q.eq_symm (xzIntegral_one_mul _))
                        (shift_mul_witnessF_pow_integral 0 (n' + 1))
  have hcollapse : Q.eq
      (sumQ (n' + 2) (fun a =>
        sumQ (n' + 2) (fun b =>
          xzIntegral (lpolyMul
            [(0, 0 + (-Int.ofNat a) + Int.ofNat b,
              Q.mul (Q.ofInt (negOnePow a * Int.ofNat (choose (n' + 1) a)))
                    (Q.ofNat (choose (n' + 1) b)))]
            (betaPoly (n' + 1 - b) b)))))
      (sumQ (n' + 2) (fun a =>
        Q.mul (Q.ofInt (negOnePow a * Int.ofNat (choose (n' + 1) a)))
              (Q.invNat (n' + 2) (Nat.succ_pos _)))) := by
    refine sumQ_congr (n' + 2) ?_
    intro a ha
    have hinner := sumQ_single (n' + 2) a ha (F := fun b =>
      xzIntegral (lpolyMul
        [(0, 0 + (-Int.ofNat a) + Int.ofNat b,
          Q.mul (Q.ofInt (negOnePow a * Int.ofNat (choose (n' + 1) a)))
                (Q.ofNat (choose (n' + 1) b)))]
        (betaPoly (n' + 1 - b) b))) (by
          intro b _ hne
          exact xzIntegral_shiftZ_ne (AllZZero_betaPoly (n' + 1 - b) b) (by
            simp only [Int.ofNat_eq_natCast]; omega) _)
    have hzero_exp : (0 : Int) + (-Int.ofNat a) + Int.ofNat a = 0 := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hzero_exp] at hinner
    have heval := Q.eq_trans hinner (xzIntegral_shiftZ_zero (AllZZero_betaPoly (n' + 1 - a) a) _)
    have hbeta := betaIntegral (n' + 1 - a) a
    have hsum_eq : (n' + 1 - a) + a = n' + 1 := by omega
    rw [hsum_eq] at hbeta
    exact Q.eq_trans heval
      (Q.eq_trans (Q.mul_assoc _ _ _) (Q.mul_congr (Q.eq_refl _) hbeta))
  have hfact := sumQ_mul_right (n' + 2)
    (fun a => Q.ofInt (negOnePow a * Int.ofNat (choose (n' + 1) a)))
    (Q.invNat (n' + 2) (Nat.succ_pos _))
  have halt : Q.eq (sumQ (n' + 2) (fun a => Q.ofInt (negOnePow a * Int.ofNat (choose (n' + 1) a))))
                   Q.zero := by
    have h1 := sumQ_altBinom (n' + 1) (n' + 2)
    rw [altBinomSum_full_zero n'] at h1
    exact h1
  exact Q.eq_trans h0
    (Q.eq_trans hcollapse
      (Q.eq_trans hfact
        (Q.eq_trans (Q.mul_congr halt (Q.eq_refl _)) (Q.zero_mul _))))

theorem witnessG_mul_pow_integral_eq (n' : Nat) :
    Q.eq (xzIntegral (lpolyMul witnessG (lpolyPow witnessF (n' + 1))))
         (Q.mul (Q.ofInt (negOnePow n')) (Q.invNat (n' + 2) (Nat.succ_pos _))) := by
  have h0 := shift_mul_witnessF_pow_integral (-1) (n' + 1)
  have hlast_zero : Q.eq
      (sumQ (n' + 2) (fun b =>
        xzIntegral (lpolyMul
          [(0, (-1) + (-Int.ofNat (n' + 1)) + Int.ofNat b,
            Q.mul (Q.ofInt (negOnePow (n' + 1) * Int.ofNat (choose (n' + 1) (n' + 1))))
                  (Q.ofNat (choose (n' + 1) b)))]
          (betaPoly (n' + 1 - b) b))))
      Q.zero := by
    refine sumQ_eq_zero (n' + 2) ?_
    intro b hb
    exact xzIntegral_shiftZ_ne (AllZZero_betaPoly (n' + 1 - b) b) (by
      simp only [Int.ofNat_eq_natCast]; omega) _
  have hdrop : Q.eq
      (sumQ (n' + 2) (fun a =>
        sumQ (n' + 2) (fun b =>
          xzIntegral (lpolyMul
            [(0, (-1) + (-Int.ofNat a) + Int.ofNat b,
              Q.mul (Q.ofInt (negOnePow a * Int.ofNat (choose (n' + 1) a)))
                    (Q.ofNat (choose (n' + 1) b)))]
            (betaPoly (n' + 1 - b) b)))))
      (sumQ (n' + 1) (fun a =>
        sumQ (n' + 2) (fun b =>
          xzIntegral (lpolyMul
            [(0, (-1) + (-Int.ofNat a) + Int.ofNat b,
              Q.mul (Q.ofInt (negOnePow a * Int.ofNat (choose (n' + 1) a)))
                    (Q.ofNat (choose (n' + 1) b)))]
            (betaPoly (n' + 1 - b) b))))) :=
    Q.eq_trans (Q.add_congr (Q.eq_refl _) hlast_zero) (Q.add_zero _)
  have hcollapse : Q.eq
      (sumQ (n' + 1) (fun a =>
        sumQ (n' + 2) (fun b =>
          xzIntegral (lpolyMul
            [(0, (-1) + (-Int.ofNat a) + Int.ofNat b,
              Q.mul (Q.ofInt (negOnePow a * Int.ofNat (choose (n' + 1) a)))
                    (Q.ofNat (choose (n' + 1) b)))]
            (betaPoly (n' + 1 - b) b)))))
      (sumQ (n' + 1) (fun a =>
        Q.mul (Q.ofInt (negOnePow a * Int.ofNat (choose (n' + 1) a)))
              (Q.invNat (n' + 2) (Nat.succ_pos _)))) := by
    refine sumQ_congr (n' + 1) ?_
    intro a ha
    have ha1 : a + 1 < n' + 2 := by omega
    have hinner := sumQ_single (n' + 2) (a + 1) ha1 (F := fun b =>
      xzIntegral (lpolyMul
        [(0, (-1) + (-Int.ofNat a) + Int.ofNat b,
          Q.mul (Q.ofInt (negOnePow a * Int.ofNat (choose (n' + 1) a)))
                (Q.ofNat (choose (n' + 1) b)))]
        (betaPoly (n' + 1 - b) b))) (by
          intro b _ hne
          exact xzIntegral_shiftZ_ne (AllZZero_betaPoly (n' + 1 - b) b) (by
            simp only [Int.ofNat_eq_natCast]; omega) _)
    have hzero_exp : (-1 : Int) + (-Int.ofNat a) + Int.ofNat (a + 1) = 0 := by
      simp only [Int.ofNat_eq_natCast]; omega
    rw [hzero_exp] at hinner
    have heval := Q.eq_trans hinner (xzIntegral_shiftZ_zero (AllZZero_betaPoly (n' + 1 - (a + 1)) (a + 1)) _)
    have hbeta := betaIntegral (n' + 1 - (a + 1)) (a + 1)
    have hsum_eq : (n' + 1 - (a + 1)) + (a + 1) = n' + 1 := by omega
    rw [hsum_eq] at hbeta
    exact Q.eq_trans heval
      (Q.eq_trans (Q.mul_assoc _ _ _) (Q.mul_congr (Q.eq_refl _) hbeta))
  have hfact := sumQ_mul_right (n' + 1)
    (fun a => Q.ofInt (negOnePow a * Int.ofNat (choose (n' + 1) a)))
    (Q.invNat (n' + 2) (Nat.succ_pos _))
  have halt : Q.eq (sumQ (n' + 1) (fun a => Q.ofInt (negOnePow a * Int.ofNat (choose (n' + 1) a))))
                   (Q.ofInt (negOnePow n')) := by
    have h1 := sumQ_altBinom (n' + 1) (n' + 1)
    rw [altBinomSum_init n'] at h1
    exact h1
  exact Q.eq_trans h0
    (Q.eq_trans hdrop
      (Q.eq_trans hcollapse
        (Q.eq_trans hfact (Q.mul_congr halt (Q.eq_refl _)))))

theorem witnessG_mul_pow_integral_ne_zero (n' : Nat) :
    ¬ Q.eq (xzIntegral (lpolyMul witnessG (lpolyPow witnessF (n' + 1)))) Q.zero := by
  intro hZero
  have hEq := Q.eq_trans (Q.eq_symm (witnessG_mul_pow_integral_eq n')) hZero
  unfold Q.eq Q.mul Q.ofInt Q.invNat Q.zero at hEq
  dsimp only at hEq
  have h1 : Int.ofNat 1 = 1 := rfl
  rw [h1, Int.mul_one, Int.mul_one, Int.zero_mul] at hEq
  exact negOnePow_ne_zero n' hEq

/-- Disproof of the `xz`-conjecture (Christopher D. Long, `arXiv:2607.19012`). -/
public theorem xz_conjecture_disproof : ¬ IsMathieuSubspaceKer := by
  intro hMZ
  obtain ⟨N, hN⟩ := hMZ witnessF witnessG witnessF_pow_integral_zero
  exact witnessG_mul_pow_integral_ne_zero N (hN (N + 1) (Nat.le_succ N))

end XZConjecture
