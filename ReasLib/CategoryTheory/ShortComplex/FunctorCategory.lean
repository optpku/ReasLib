/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pointwise exactness for short complexes

This neutral owner evaluates a short complex in a functor category at an arbitrary object of its
index category.  The exactness API is independent of whether the index is a filtered order,
`ℕᵒᵖ`, or another diagram shape.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe vJ uJ vC uC

namespace CategoryTheory.ShortComplex.FunctorCategory

variable {J : Type uJ} [Category.{vJ} J]
variable {C : Type uC} [Category.{vC} C]

/- The stagewise short complex is the canonical evaluation of a functor-category object. -/
/-- Evaluate a short complex of `J`-diagrams at an object of `J`. -/
abbrev app [HasZeroMorphisms C] (S : ShortComplex (J ⥤ C)) (j : J) : ShortComplex C :=
  S.map ((evaluation J C).obj j)

/-- A chosen splitting after every evaluation of a functor-category short complex.  No
naturality of the chosen splittings is asserted. -/
@[stacks 0192 "pointwise splitting of a functor-category short complex"]
abbrev PointwiseSplitting [Preadditive C] (S : ShortComplex (J ⥤ C)) :=
  ∀ j : J, (app S j).Splitting

section Abelian

variable [Abelian C]

/- Exactness in a functor category is detected pointwise. -/

namespace ShortExact

end ShortExact

end Abelian

namespace PointwiseSplitting

end PointwiseSplitting

end CategoryTheory.ShortComplex.FunctorCategory
