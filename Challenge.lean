/-
Copyright (c) 2026. All rights reserved.
Released under the MIT license.
-/
module

public import Init

/-!
# Disproof of the `xz`-Conjecture

This module states the disproof of the `xz`-conjecture for Laurent polynomials in
`ℚ[x, z, z⁻¹]`.

The `xz`-conjecture (arising in the study of Mathieu–Zhao subspaces and the Mathieu
conjecture for `SU(2)`) asks whether the kernel of the integration functional
`I : ℚ[x, z, z⁻¹] → ℚ`, defined by
```
I(∑ c_{j,k} x^j z^k) = ∫_0^1 (1/(2π) ∫_0^{2π} ∑ c_{j,k} x^j e^{ikθ} dθ) dx
                     = ∑_{k = 0} c_{j,0} / (j + 1),
```
is a Mathieu–Zhao subspace of `ℚ[x, z, z⁻¹]`.

Christopher D. Long (*Counterexamples to the xz-Conjecture and the Mathieu Conjecture
for SU(2)*, `arXiv:2607.19012`, July 2026) disproved the `xz`-conjecture using the
explicit polynomials `f = (1 - z⁻¹)((1 - x) + x z)` and `g = z⁻¹`, for which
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

/-- Disproof of the `xz`-conjecture (Christopher D. Long, `arXiv:2607.19012`). -/
public theorem xz_conjecture_disproof : ¬ IsMathieuSubspaceKer := by
  sorry

end XZConjecture
