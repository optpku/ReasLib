/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Filtration.HomologicalComplex
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.NatRestriction
public import ReasLib.CategoryTheory.Filtration.Complex.Convergence
public import ReasLib.CategoryTheory.Filtration.GradedPiece.Comparison
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Predifferential.Even

/-!
# The exponent filtration on an even divided-power cell

An even cell has homogeneous coefficient pieces
`A_m T^[0] ⊕ A_{m-d} T^[1] ⊕ ⋯`.  This file filters those pieces by an upper bound
on the divided-monomial exponent.  Since `FilteredObject` uses decreasing integer filtrations,
the stage indexed by `p : ℤ` consists of the terms with exponent `i ≤ -p`.

The construction is made on the natural-degree restriction of the actual chain DGA and is then
extended along `ComplexShape.embeddingDownNat` to a filtered cochain complex.  Thus it is a
genuine input to the project's spectral-sequence and convergence APIs, rather than a separately
postulated spectral sequence.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace DividedPowerChainAlgebra.Adjoin.Even.Extension.ExponentFiltration

variable {R : Type u} [CommRing R]
variable  {d : ℕ+}

/-- The coefficient index of the `i`-th divided monomial in total degree `k + i * d`. -/
def coeffIndex (d k i : ℕ) : {j : ℕ // j * d ≤ k + i * d} :=
  ⟨i, Nat.le_add_left (i * d) k⟩

/-- Insert a homogeneous coefficient as the `i`-th divided monomial. -/
def coeffMonomial (A : NonnegGradedAlgebra.{u, v} R) (d k i : ℕ) :
    A.piece k →ₗ[R] NonnegGradedAlgebra.Adjoin.Even.Piece A d (k + i * d) :=
  (DFinsupp.lsingle (coeffIndex d k i)).comp
    (A.pieceCast (Nat.add_sub_cancel_right k (i * d)).symm)

/-- Extract the coefficient of the `i`-th divided monomial in total degree `k + i * d`. -/
def coeffProjection (A : NonnegGradedAlgebra.{u, v} R) (d k i : ℕ) :
    NonnegGradedAlgebra.Adjoin.Even.Piece A d (k + i * d) →ₗ[R] A.piece k :=
  (A.pieceCast (Nat.add_sub_cancel_right k (i * d))).comp
    (DFinsupp.lapply (coeffIndex d k i))

/-- A coefficient vector is supported at exponents at most `-p`. -/
def SupportedUpTo (A : NonnegGradedAlgebra.{u, v} R) (d m : ℕ) (p : ℤ)
    (x : NonnegGradedAlgebra.Adjoin.Even.Piece A d m) : Prop :=
  ∀ i : {i : ℕ // i * d ≤ m}, -p < (i : ℤ) → x i = 0

/-! ## The associated graded piece at one exponent -/

/-! ## Coefficient formulas for the differential -/

/-- The source degree of a same-exponent differential calculation is positive. -/
def sameSourceDegree (d : ℕ+) (k i : ℕ) : ℕ+ :=
  ⟨(k + 1) + i * (d : ℕ), Nat.add_pos_left (Nat.zero_lt_succ k) (i * (d : ℕ))⟩

/-- The source degree of an exponent-lowering differential calculation is positive. -/
def lowerSourceDegree (d : ℕ+) (k i : ℕ) : ℕ+ :=
  ⟨k + (i + 1) * (d : ℕ),
    Nat.add_pos_right k (Nat.mul_pos (Nat.zero_lt_succ i) d.property)⟩

end DividedPowerChainAlgebra.Adjoin.Even.Extension.ExponentFiltration
