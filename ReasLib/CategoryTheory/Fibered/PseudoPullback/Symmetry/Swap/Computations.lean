/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Symmetry.Swap.Construction

/-!
# Computations for the explicit pseudo-pullback swap

This leaf exposes the object, morphism, and strict projection formulas of the canonical
`PseudoPullback.swap` functor.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open BasedFunctor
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

/- Proof strategy: unfold the public `swap` owner through its private object constructor and read
the public `baseObj` projection. -/

/- Proof strategy: read the first object projection of the privately assembled swapped
`PseudoPullback.mk`. -/

/- Proof strategy: read the second object projection of the privately assembled swapped
`PseudoPullback.mk`. -/

/- Proof strategy: expose the public comparison projection of the swapped object and identify
the inverse stored in the fibre model through the canonical `comparisonIsoApp` owner. -/

/- Proof strategy: unfold the public `swap` owner and read the common base-map projection of its
private `homMk` assembly. -/

/- Proof strategy: read the first map projection of the privately assembled swapped
`PseudoPullback.Hom.mk`. -/

/- Proof strategy: read the second map projection of the privately assembled swapped
`PseudoPullback.Hom.mk`. -/

/- Proof strategy: ext on underlying functors; the first component of `swapObj` and `swapMap` is
definitionally the original second component. -/

/- Proof strategy: symmetric to `swap.fst`; the swapped second component is the original first. -/

end

end PseudoPullback
end BasedCategory
end CategoryTheory
