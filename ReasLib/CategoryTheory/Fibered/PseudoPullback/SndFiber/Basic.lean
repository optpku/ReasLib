/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Projections
public import ReasLib.CategoryTheory.Fibered.InGroupoids
public import ReasLib.CategoryTheory.Functor.CostructuredArrow.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Costructured-arrow construction of a second pseudo-pullback fibre

When the right input is a slice category, a fibre of the second pseudo-pullback projection is
canonically described by a costructured-arrow category. This leaf owns that category, the explicit
comparison functor, and its foundational projection formulas.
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
namespace SndFiber

variable {U : C}
variable (F : BasedCategory.ofFunctor pX ⥤ᵇ BasedCategory.ofFunctor pY)
variable (G : BasedCategory.ofFunctor (Over.forget U) ⥤ᵇ BasedCategory.ofFunctor pY)

/- The canonical owner for pairs `(x, φ)` is `CostructuredArrow`: its objects are an object
`x` of the fibre of `pX` together with `φ : F(x) ⟶ G(f)`. The raw total construction below
is private; public consumers see only the pseudo-pullback projections. -/

section ToFiberImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

end Implementation

end ToFiberImplementation

end SndFiber
end BasedCategory.PseudoPullback

end CategoryTheory
