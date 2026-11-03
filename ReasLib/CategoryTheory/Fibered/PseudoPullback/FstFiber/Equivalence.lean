/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.FstFiber.FromFiber
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Iso
public import ReasLib.CategoryTheory.Functor.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalence for the structured-arrow model of a pseudo-pullback fibre

This leaf assembles the explicit unit, counit, quasi-inverse data, equivalence instances, and
the canonical equivalence for the structured-arrow description of a fixed first fibre.
Projection-level and packaged-equivalence formulas are collected in `FstFiber.Computations`.
-/

@[expose] public section

universe uC vC uX vX uY vY

namespace CategoryTheory

open BasedCategory
open BasedFunctor
open Functor
open Functor.Fiber
open CategoryTheory.Limits
open Functor.IsHomLift

variable {C : Type uC} [Category.{vC} C]
variable {X : Type uX} [Category.{vX} X]
variable {Y : Type uY} [Category.{vY} Y]
variable {pX : X ⥤ C} {pY : Y ⥤ C}

namespace BasedCategory.PseudoPullback
namespace FstFiber

variable {U : C}
variable (G : BasedCategory.ofFunctor (Over.forget U) ⥤ᵇ BasedCategory.ofFunctor pY)
variable (F : BasedCategory.ofFunctor pX ⥤ᵇ BasedCategory.ofFunctor pY)

section UnitImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

end Implementation

end UnitImplementation

section CounitImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

end Implementation

end CounitImplementation

end FstFiber
end BasedCategory.PseudoPullback

end CategoryTheory
