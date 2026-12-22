/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import ReasLib.Algebra.Homology.ComplexShapeSigns.Nat
public import ReasLib.Algebra.Homology.Embedding.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.DeRham
public import ReasLib.RingTheory.Kaehler.DeRham.Wedge
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal
public import ReasLib.AlgebraicGeometry.RingedSpace.DeRham.Map
public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Algebra
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal
public import ReasLib.CategoryTheory.Limits.ChangeOfIndex
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.Coefficients
public import Mathlib.Algebra.Homology.ConcreteCategory
public import ReasLib.CategoryTheory.Functor.ShiftRepresented
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DifferentialGraded.Module
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful
public import ReasLib.Algebra.Homology.CochainDGAlgebra.HomologyZero
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Functor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat.TermwiseFlat
public import ReasLib.CategoryTheory.Functor.Derived.TensorComparison
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal.Cochain
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback.Monoidal
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Monoidal

/-!
# Iteration of degree-two actions

`evenDegree` computes the accumulated degree after repeated steps of size two.
In a category with integer shifts, `iterateDegreeTwo` starts with the identity
and repeatedly composes with a given degree-two shifted endomorphism.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open RingedSite.Hom
-- Local instance justification (defeq pin): the unit and tensor-wedge maps use the canonical derived category of the coefficient sheaf presentation.

noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.DeRham.CanonicalAction
variable {X S : Scheme.{u}} (p : X ⟶ S)

-- Local instance justification (defeq pin): select the canonical pointwise-derived global-sections construction to form its shift comparison.

-- Local instance justification (defeq pin): the regular DG-module action uses this specified derived-global-sections shift, never a caller-supplied choice.

-- Local instance justification (defeq pin): every tensor occurrence uses the coefficient-sheaf total-left-derived bifunctor constructed in CanonicalTensor.

-- Local instance justification (defeq pin): only the counit with the K-flat coefficient unit is inverted.

-- Local instance justification (defeq pin): direct images use the specified coefficient morphism's total-derived construction and shift, not a new ambient tensor or adjunction choice.

variable {Y T : Scheme.{u}} {f : X ⟶ Y} {q : Y ⟶ T} {h : S ⟶ T}
variable (sq : CommSq f p q h)

/-- The integer degree accumulated by iterating a degree-two action. -/
def evenDegree : ℕ → ℤ
  | 0 => 0
  | degree + 1 => 2 + evenDegree degree

/-- Explicit recursive iteration of a degree-two shifted endomorphism. -/
def iterateDegreeTwo {C : Type*} [Category C] [HasShift C ℤ]
    {object : C} (action : ShiftedHom object object (2 : ℤ)) :
    (degree : ℕ) → ShiftedHom object object (evenDegree degree)
  | 0 => ShiftedHom.mk₀ 0 rfl (𝟙 object)
  | degree + 1 => (iterateDegreeTwo action degree).comp action rfl

end AlgebraicGeometry.Scheme.DeRham.CanonicalAction
