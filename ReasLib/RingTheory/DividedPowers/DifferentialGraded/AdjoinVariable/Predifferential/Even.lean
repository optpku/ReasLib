/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Predifferential
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.NonnegativeModel
public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.AdjoinVariable.DividedPowers

/-!
# The predifferential for adjoining an even divided-power variable

This file constructs the even adjoining-variable differential directly on homogeneous
divided-monomial coefficients.  For a positive even degree `d`, a family of base differentials
`D`, an attaching element `f` in degree `d - 1`, and a monomial `x T^[i]`, its two terms are

`D(x) T^[i]` and `(-1) ^ deg(x) (x * f) T^[i - 1]`.

In particular, the attaching term has no factor `i`: the basis consists of divided monomials,
not ordinary powers.  The finite-support sum, exponent lowering, degree casts, and Koszul sign
are explicit.  The second half assembles the divided-power-compatible chain algebra, its
canonical cell, and its universal lift in every positive even degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory ChainGradedAlgebra
open scoped DirectSum

universe u v

namespace NonnegGradedAlgebra.Adjoin.Even.CoefficientDifferential

variable {R : Type u} [CommRing R]

/-- Reuse an admissible exponent in the output coefficient piece. -/
def sameIndex (d m : ℕ) (i : {i : ℕ // i * d ≤ m + 1}) (h : (i : ℕ) * d ≤ m) :
    {i : ℕ // i * d ≤ m} :=
  ⟨i, h⟩

/-- The `D(x) T^[i]` summand of the differential of one divided monomial. -/
def differentialTerm (A : NonnegGradedAlgebra.{u, v} R) (d : ℕ+)
    (D : ∀ n : ℕ+, A.piece n →ₗ[R] A.piece ((n : ℕ) - 1))
    (m : ℕ) (i : {i : ℕ // i * (d : ℕ) ≤ m + 1})
    (x : A.piece ((m + 1) - (i : ℕ) * (d : ℕ)))
    (h : (i : ℕ) * (d : ℕ) ≤ m) : Piece A d m :=
  DFinsupp.single (sameIndex (d : ℕ) m i h) <|
    A.pieceCast
      ((congrArg (fun q : ℕ ↦ q - 1) (Nat.succ_sub h)).trans <|
        Nat.add_one_sub_one (m - (i : ℕ) * (d : ℕ))) <|
      D ⟨(m + 1) - (i : ℕ) * (d : ℕ), tsub_pos_of_lt (Nat.lt_succ_of_le h)⟩ x

end NonnegGradedAlgebra.Adjoin.Even.CoefficientDifferential

namespace DividedPowerChainAlgebra.Adjoin.Even

variable {R : Type u} [CommRing R]

end DividedPowerChainAlgebra.Adjoin.Even
