/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Projections
public import ReasLib.CategoryTheory.Fibered.InGroupoids
public import ReasLib.CategoryTheory.Functor.StructuredArrow.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Structured-arrow construction of a pseudo-pullback fibre

When the left input is a slice category, a fibre of the first pseudo-pullback projection is
canonically described by a structured-arrow category. This leaf provides the structured-arrow
owner, the explicit comparison functor, and its foundational projection formulas. The inverse
comparison, equivalence data, and packaged computation formulas live in later leaves.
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

/- The canonical owner for pairs `(x, φ)` is `StructuredArrow`: its objects are
exactly an object `x` of the fiber of `pX` together with `φ : G(f) ⟶ F(x)`.  Keeping that owner
visible also makes the morphism equation available through `StructuredArrow.w`, instead of
introducing a second bespoke pair category.

The raw total object, total map, functor-law, and constant-projection declarations are private
assembly for `comparison`. Public computation is expressed only through the canonical
`PseudoPullback` projections below, so consumers need not unfold either the outer
`Functor.Fiber` packaging or the implementation carrier.

The public imports expose `Over U`, `StructuredArrow`, the pseudo-pullback owner, and
`Functor.IsFibered.InGroupoids`, all of which occur in public declaration types. Any dependencies
needed only to discharge the deferred equivalence proof should remain plain imports. -/

section ToFiberImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

end Implementation

end ToFiberImplementation

end FstFiber
end BasedCategory.PseudoPullback

end CategoryTheory
