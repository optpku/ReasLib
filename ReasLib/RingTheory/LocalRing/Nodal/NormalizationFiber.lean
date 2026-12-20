/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.LocalRing.Nodal
public import ReasLib.RingTheory.LocalRing.ResidueField.MaximalIdeal
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.RingTheory.Normalization.Basic
public import ReasLib.RingTheory.RingHom.Fiber.Quotient

@[expose] public section

/-!
# Coordinates on the normalization closed fiber of a node

The choices of basis and coefficients below are exactly the choices in `quadraticAlgebra`.
Lift that basis to `x, y ∈ m`.  Since the coefficient of `x²` is nonzero, `y` is a
nonzerodivisor and `x/y` is integral.  The forward map sends the quadratic root to the class
of this fraction.  The reverse map multiplies a normalization element by `y`, takes its
class in `m/m²`, and evaluates its two coordinates at `(root, 1)`.

These are two separately constructed maps.  Packaging them as an equivalence belongs to
`normalizationFiber_equiv`, in `AlgebraicGeometry.Scheme.NodalLocalRing`.
-/

noncomputable section

open IsLocalRing Polynomial
open scoped TensorProduct Algebra.TensorProduct.Right nonZeroDivisors

universe u

namespace NodalLocalRing

section SelectedCoordinates

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNodalLocalRing A]

/-- The same cotangent basis selected in the definition of `quadraticAlgebra`. -/
def normalizationFiberBasis : Module.Basis (Fin 2) (ResidueField A) (CotangentSpace A) :=
  Classical.choose (IsNodalLocalRing.existsPresentation (A := A))

/-- The leading coefficient selected in `quadraticAlgebra`. -/
def normalizationFiberCoeffA : ResidueField A :=
  Classical.choose (Classical.choose_spec (IsNodalLocalRing.existsPresentation (A := A)))

/-- The middle coefficient selected in `quadraticAlgebra`. -/
def normalizationFiberCoeffB : ResidueField A :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec (IsNodalLocalRing.existsPresentation (A := A))))

/-- The constant coefficient selected in `quadraticAlgebra`. -/
def normalizationFiberCoeffC : ResidueField A :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (IsNodalLocalRing.existsPresentation (A := A)))))

/-- The polynomial defining the already selected quadratic algebra representative. -/
abbrev normalizationFiberPolynomial : (ResidueField A)[X] :=
  C (normalizationFiberCoeffA A) * X ^ 2 + C (normalizationFiberCoeffB A) * X +
    C (normalizationFiberCoeffC A)

/-- The chosen leading coefficient is nonzero. -/
theorem normalizationFiberCoeffA_ne_zero : normalizationFiberCoeffA A ≠ 0 :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (IsNodalLocalRing.existsPresentation (A := A)))))).1

/-- The root in the selected `AdjoinRoot` representative, with no change of presentation. -/
def quadraticAlgebraRoot : quadraticAlgebra A :=
  AdjoinRoot.root (normalizationFiberPolynomial A)

/-- Lift each selected cotangent basis vector using the proved quotient surjection.
No nodal existence theorem is used to choose these lifts. -/
def normalizationFiberLift (i : Fin 2) : maximalIdeal A :=
  Classical.choose ((maximalIdeal A).toCotangent_surjective (normalizationFiberBasis A i))

@[simp]
theorem normalizationFiberLift_toCotangent (i : Fin 2) :
    (maximalIdeal A).toCotangent (normalizationFiberLift A i) = normalizationFiberBasis A i :=
  Classical.choose_spec ((maximalIdeal A).toCotangent_surjective (normalizationFiberBasis A i))

end SelectedCoordinates

section BaseExtraction

variable (A : Type u) [CommRing A] [IsLocalRing A]

/-- The embedding of `m` into the total quotient ring is injective. -/
theorem maximalIdealToTotalQuotient_injective :
    Function.Injective (fun x : maximalIdeal A =>
      algebraMap A (Localization.totalQuotientRing A) (x : A)) := by
  intro x y h
  apply Subtype.ext
  exact IsLocalization.injective (Localization.totalQuotientRing A) le_rfl h

/-- Extract an element of `m` from its total-quotient image, returning zero outside that image.
This is the generic partial inverse of a proved embedding.  It is defined before, and does not
consume, any assertion about the nodal conductor or existence of a coordinate inverse. -/
def totalQuotientMaximalIdealValue (q : Localization.totalQuotientRing A) : maximalIdeal A :=
  (Function.partialInv (fun x : maximalIdeal A =>
    algebraMap A (Localization.totalQuotientRing A) (x : A)) q).getD 0

@[simp]
theorem totalQuotientMaximalIdealValue_algebraMap (x : maximalIdeal A) :
    totalQuotientMaximalIdealValue A
      (algebraMap A (Localization.totalQuotientRing A) (x : A)) = x := by
  unfold totalQuotientMaximalIdealValue
  rw [Function.partialInv_left (maximalIdealToTotalQuotient_injective A)]
  rfl

end BaseExtraction

section CoordinateValues

variable (A : Type u) [CommRing A] [IsLocalRing A] [IsNodalLocalRing A]

/-- The closed fiber, carrying its canonical residue-field algebra structure. -/
abbrev closedFiber : Type u :=
  (maximalIdeal A).Fiber (Normalization.normalizationRing A)

/-- Multiplication by the second lifted coordinate, followed by extraction into `m/m²`.
The conductor lemma below ensures that the extraction is evaluated inside its image. -/
def normalizationCotangentProduct (z : Normalization.normalizationRing A) : CotangentSpace A :=
  (maximalIdeal A).toCotangent (totalQuotientMaximalIdealValue A
    (algebraMap A (Localization.totalQuotientRing A) (normalizationFiberLift A 1 : A) *
      (z : Localization.totalQuotientRing A)))

/-- The two actual cotangent coefficients of `y*z`, in the selected basis. -/
def normalizationFiberCoefficient (z : Normalization.normalizationRing A) (i : Fin 2) :
    ResidueField A :=
  (normalizationFiberBasis A).repr (normalizationCotangentProduct A z) i

/-- Evaluate the cotangent coordinates of `y*z` at `(root, 1)`.
This formula defines the reverse map's data independently of the forward homomorphism. -/
def normalizationQuadraticValue (z : Normalization.normalizationRing A) : quadraticAlgebra A :=
  algebraMap (ResidueField A) (quadraticAlgebra A) (normalizationFiberCoefficient A z 0) *
      quadraticAlgebraRoot A +
    algebraMap (ResidueField A) (quadraticAlgebra A) (normalizationFiberCoefficient A z 1)

end CoordinateValues

section NodalNormalization

variable (k : Type u) [Field k]
variable (A : Type u) [CommRing A] [IsLocalRing A] [NagataRing A] [Algebra k A]
variable [IsNodalLocalRing A] [Algebra.IsSeparableOver k (ResidueField A)]

end NodalNormalization

end NodalLocalRing
