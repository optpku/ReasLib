/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Projections
import Mathlib.Tactic.CrossRefAttribute

/-!
# The swap functor for explicit pseudo-pullbacks

This leaf constructs the based functor which exchanges the two legs of an explicit
pseudo-pullback and inverts its stored comparison. Computation, projection, structural
comparison, and involutivity APIs live in focused downstream leaves.
-/

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open BasedFunctor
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

/- Proof strategy: unfold `swapObj`; take the inverse orientation of `comm F G φ`. The two
boundary maps are exchanged, so the inverse comparison square is exactly the required square. -/

-- Proof strategy: reuse the lift property of the source second component.

-- Proof strategy: reuse the lift property of the source first component.

/- Proof strategy: apply `hom_ext`; the exchanged first and second components are identity maps. -/

/- Proof strategy: apply `hom_ext`; both exchanged components preserve composition componentwise. -/

/- Proof strategy: use `Functor.ext`; swapping leaves `baseObj` and `baseMap` unchanged. -/

end Implementation

end

end PseudoPullback
end BasedCategory
end CategoryTheory
