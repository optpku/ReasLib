/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful
public import ReasLib.CategoryTheory.Monoidal.Bimod.ChangeOfScalars
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction of module objects along an isomorphism

Restriction of scalars along a monoid isomorphism is an equivalence of module categories.  Both
directions keep the ambient carrier unchanged.  This is the canonical normalization tool when two
presentations of the same coefficient monoid are isomorphic but not definitionally equal.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace CategoryTheory.Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {A B : Mon C}

/-- Restriction along the inverse of a monoid isomorphism, viewed as transport of right modules
in the forward direction. -/
@[stacks 0FSA "right module transport along a monoid isomorphism"]
def restrictRightIso (e : A ≅ B) : RightModule A ⥤ RightModule B :=
  restrictRight (Mon.trivial C) e.inv

/-- Restriction along the forward map of a monoid isomorphism, inverse to
`restrictRightIso e`. -/
@[stacks 0FSA "inverse right module transport along a monoid isomorphism"]
def restrictRightIsoInverse (e : A ≅ B) : RightModule B ⥤ RightModule A :=
  restrictRight (Mon.trivial C) e.hom

end CategoryTheory.Bimod

end
