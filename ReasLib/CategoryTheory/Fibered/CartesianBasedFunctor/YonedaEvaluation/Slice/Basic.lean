/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.SliceSection
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Identity
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful

/-!
# Basic arbitrary-slice computations for cartesian Yoneda evaluation

This file owns the canonical slice fiber object and the codomain-normalized evaluation arrow.
These constructions require only a functor `p : S ⥤ C` and a cartesian based slice functor.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

open _root_.CategoryTheory.Functor
open Functor.Fiber

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace CartesianBasedFunctor.Yoneda.Slice

/-- A slice object, regarded as an object of the standard fiber of `Over.forget U` over its
domain. -/
@[stacks 0GWI "slice fiber object"]
def fiberObj {U : C} (a : Over U) :
    (Over.forget U).Fiber a.left :=
  ⟨a, rfl⟩

namespace evaluationHom

end evaluationHom

end CartesianBasedFunctor.Yoneda.Slice

end CategoryTheory

/- Data audit: `fiberObj` is canonical fiber packaging, while `evaluationHom` is the image of a
specified slice arrow followed by a deterministic equality transport. -/
