/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.InGroupoids.PseudoPullback.Slice
public import ReasLib.CategoryTheory.Fibered.InSets.Slice
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Slice base changes of categories fibred in groupoids

This file owns the concrete base change of a morphism of groupoid fibrations along a morphism from
a canonical slice fibration. Property layers such as relative representability, fiber-class
presheaves, and stack conditions import this construction without depending on one another.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open BasedCategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

variable {X Y : Groupoids.{u, v, max u v, v} C}

/- Proof strategy: unfold `TwoFibreProduct.fst` and `toFunctor`, then apply
`BasedCategory.PseudoPullback.Fst.inGroupoids`. -/

/- Proof strategy: unfold `baseChange`, `TwoFibreProduct.apex`, and both total-category
projections. -/

/- Proof strategy: unfold `baseChange` and `TwoFibreProduct.fst`, then use
`BasedCategory.PseudoPullback.fstGroupoids.p`. -/

end FiberedCategoryOver.Groupoids

end CategoryTheory

/- Axiom audit: `baseChange` has the explicit pseudo-pullback carrier and first projection. Any
`sorryAx` is confined to the Prop-valued groupoid-fibredness and functor-law fields inherited from
those canonical owners. -/
