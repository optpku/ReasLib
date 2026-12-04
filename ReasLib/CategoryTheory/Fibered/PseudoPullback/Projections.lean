/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projections of based pseudo-pullbacks

This module re-exports the basic pseudo-pullback construction for categories over a fixed base
and the API for natural isomorphisms between based functors. A pseudo-pullback object consists
of one object from each leg of the cospan, together with a vertical isomorphism between their
images in the common target. The projections retain the two objects respectively, and the
vertical isomorphisms compare the composites into the common target.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open BasedFunctor
open BasedNatIso
open Functor.IsHomLift
open Functor.Fiber
open CategoricalPullback
open scoped CategoricalPullback
open scoped Bicategory BasedFunctor

universe u v w vB uX vX uY vY uS vS

namespace CategoryTheory

open Bicategory

namespace BasedCategory

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}
variable (F : X ⥤ᵇ S) (G : Y ⥤ᵇ S)

namespace PseudoPullback

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

end Implementation

noncomputable section

end

end PseudoPullback
end BasedCategory
end CategoryTheory
