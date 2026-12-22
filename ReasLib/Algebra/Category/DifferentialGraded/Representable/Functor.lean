/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.Functor
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import ReasLib.Algebra.Category.DifferentialGraded.Representable
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful

/-!
# Enriched representable functors

For an object `x` of an `R`-linear differential graded category, homogeneous
postcomposition makes `y ↦ Hom(x, y)` a DG functor valued in right modules over
`End(x)`.  This is the reusable internal-Hom owner used by tensor-Hom adjunctions.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory

namespace DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {C : Type v} [D : DifferentialGradedCategory.{u, v, w} R C]

open scoped DifferentialGradedCategory

/-- Homogeneous postcomposition applied to a representable homogeneous morphism. -/
def representableGradedMapValue (x : C) {y z : C} {j : ℤ}
    (g : y ⟶[j] z) (p : ℤ) (f : homComponent x y p) :
    homComponent x z (p + j) :=
  D.comp g f

end DifferentialGradedCategory
