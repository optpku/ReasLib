/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra
public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Coefficient formulas for adjoining a graded variable

This file provides the reusable data layer behind adjoining one variable to a strictly
graded-commutative nonnegative algebra.  The homogeneous pieces use a degree-bounded shifted
direct sum, so no spurious degree-zero summand appears when a natural-number subtraction would
underflow.

The odd and even namespaces then expose the parity-level coefficient models and the divided-power
formulas.  They deliberately do not manufacture a `NonnegGradedAlgebra` owner: that construction
also needs the full Koszul-signed heterogeneous multiplication on the shifted pieces.  Once that
construction is available, the definitions here are the concrete coefficient data its even and
positive-even parts must realize.

The Stacks snapshot `a04446e57ec1`, Tag 09PI, omits the composition coefficient both in
`gamma_n(T ^ (i))` and in each exponent-distribution factor.  We use
`Nat.uniformBell n i = (n * i)! / ((i!) ^ n * n!)` for `i > 0`, as required by Tag 09PG (7) and the
calculation in Tag 07H5.  In particular `gamma_n(T) = T ^ (n)`, whereas
`gamma_2(T ^ (2)) = 3 • T ^ (4)`.
-/

@[expose] public section

open scoped BigOperators DirectSum

noncomputable section

universe u v w

namespace NonnegGradedAlgebra

variable {R : Type u} [CommRing R]

namespace Adjoin

/-- The degree-`m` direct sum of copies of `A`, shifted by the weights `weight i`.
Only indices whose weight is at most `m` occur, avoiding truncated-subtraction artifacts. -/
abbrev ShiftSum (A : NonnegGradedAlgebra.{u, v} R) {ι : Type w}
    (weight : ι → ℕ) (m : ℕ) : Type (max v w) :=
  Π₀ i : {i : ι // weight i ≤ m}, A.piece (m - weight i)

namespace Odd

variable (A : NonnegGradedAlgebra.{u, v} R)

/-- The homogeneous pieces of the coefficient model `A ⊕ A T` for one variable of degree `d`.
The exponent type `Fin 2` enforces `T ^ 2 = 0`. -/
@[stacks 09PH]
abbrev Piece (d m : ℕ) : Type v :=
  ShiftSum A (fun i : Fin 2 => (i : ℕ) * d) m

/-- Coefficients of the even part of an odd-variable extension, written `x + yT`. -/
abbrev Coeffs : Type v :=
  A.evenPart × A.oddPart

/-- Coefficients of the positive-even part of an odd-variable extension. -/
abbrev PositiveCoeffs : Type v :=
  A.evenPositivePart × A.oddPart

/-- The coefficient-level inclusion of the even part of `A`. -/
def ofEven (x : A.evenPart) : Coeffs A :=
  (x, 0)

/-- The coefficient-level inclusion of the positive-even part of `A`. -/
def ofPositive (x : A.evenPositivePart) : PositiveCoeffs A :=
  (x, 0)

end Odd

namespace Even

variable (A : NonnegGradedAlgebra.{u, v} R)

/-- The homogeneous pieces of the coefficient model with divided monomials `T ^ (i)` for a
variable of degree `d`. -/
@[stacks 09PI]
abbrev Piece (d m : ℕ) : Type v :=
  ShiftSum A (fun i : ℕ => i * d) m

/-- Finitely supported coefficients of the divided monomials `T ^ (i)`. -/
abbrev Coeffs : Type v :=
  ℕ →₀ A.evenPart

/-- Positive-even coefficients, with the constant coefficient stored in `A.evenPositivePart`
and all positive divided-monomial coefficients stored without a witness choice.  The product model
inherits its additive and `R`-module structures componentwise. -/
abbrev PositiveCoeffs : Type v :=
  A.evenPositivePart × (ℕ+ →₀ A.evenPart)

namespace PositiveCoeffs

/-- The positive-even constant coefficient. -/
def constant (x : PositiveCoeffs A) : A.evenPositivePart :=
  x.1

/-- The coefficients at positive divided-monomial exponents. -/
def tail (x : PositiveCoeffs A) : ℕ+ →₀ A.evenPart :=
  x.2

end PositiveCoeffs

/-- The canonical embedding of positive natural numbers into natural numbers. -/
def posEmbedding : ℕ+ ↪ ℕ :=
  ⟨fun i => i, Subtype.val_injective⟩

/-- A single divided monomial with the specified coefficient. -/
def monomial (i : ℕ) (x : A.evenPart) : Coeffs A :=
  Finsupp.single i x

/-- The coefficient-level unit. -/
def one : Coeffs A :=
  monomial A 0 A.oneEven

/-- The inclusion of the positive-even part of `A` as the constant coefficient. -/
def ofPositive (x : A.evenPositivePart) : PositiveCoeffs A where
  fst := x
  snd := 0

/-- The positive divided monomial `T ^ (i)`. -/
def tPower (i : ℕ+) : PositiveCoeffs A where
  fst := 0
  snd := Finsupp.single i A.oneEven

/-- Forgetting positivity gives the full finitely supported coefficient family. -/
def PositiveCoeffs.toCoeffs (x : PositiveCoeffs A) : Coeffs A :=
  monomial A 0 (A.evenPositiveToEven x.constant) +
    Finsupp.embDomain posEmbedding x.tail

/-- Forgetting positivity preserves addition. -/
theorem PositiveCoeffs.toCoeffs_add (x y : PositiveCoeffs A) :
    (x + y).toCoeffs A = x.toCoeffs A + y.toCoeffs A := by
  simp [PositiveCoeffs.toCoeffs, PositiveCoeffs.constant, PositiveCoeffs.tail,
    monomial, Finsupp.single_add, Finsupp.embDomain_add, add_add_add_comm]

/-- Forgetting positivity preserves the `R`-module action. -/
theorem PositiveCoeffs.toCoeffs_smul (r : R) (x : PositiveCoeffs A) :
    (r • x).toCoeffs A = r • x.toCoeffs A := by
  have htail : Finsupp.embDomain posEmbedding (r • x.2) =
      r • Finsupp.embDomain posEmbedding x.2 :=
    Finsupp.embDomain_mapRange posEmbedding (fun a : A.evenPart ↦ r • a) x.2 (smul_zero r)
  simp [PositiveCoeffs.toCoeffs, PositiveCoeffs.constant, PositiveCoeffs.tail,
    monomial, Finsupp.single_smul, smul_add, htail]

end Even

end Adjoin

end NonnegGradedAlgebra
