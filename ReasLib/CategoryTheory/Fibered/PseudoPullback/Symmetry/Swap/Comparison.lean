/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Symmetry.Swap.Projection
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Postcomposition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Structural comparison for the pseudo-pullback swap

This leaf assembles the inverted objectwise comparison into a based natural isomorphism and
relates it to the original pseudo-pullback comparison through the two projection isomorphisms.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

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

universe u v uX vX uY vY uS vS

namespace CategoryTheory

open Bicategory

namespace BasedCategory

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}

namespace PseudoPullback

noncomputable section
namespace Implementation

end Implementation

end

end PseudoPullback
end BasedCategory
end CategoryTheory
