/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.BaseChange
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-fibre-product criteria for relative representability

Absolute reformulations of slice base change and transport of representability under changes of
the two cospan legs.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open CategoryTheory.Limits
open scoped CategoryTheory.TwoFibreProduct

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

/- Proof strategy: apply `absolutize_isRepresentable_iff` to `baseChange F G` and transport its
absolute projection across the canonical equivalence with the two-fibre-product apex. -/

/- Proof strategy: unfold `relativelyRepresentable` and rewrite each defining base-change clause
    with `baseChange.isRepresentable_iff_apex`. -/

/- Proof strategy: choose an equivalence from `Y` to a canonical slice, transport `F` across
that equivalence, apply `relativelyRepresentable.iff_forall_twoFibreProduct` to the identity
slice test, and use the graph equivalence to identify the resulting two-fibre product with `X`. -/

/- Proof strategy: choose a slice presentation of `Q`, identify `j` with a slice map, and use the
ordinary pullback of the two representing arrows. -/

/- Proof strategy: `relativelyRepresentable.homProperty.twoFibreProduct_fst F G hG` makes the first
projection relatively representable; apply
`relativelyRepresentable.domain_isRepresentable` with codomain `A`. -/

/- Proof strategy: use `relativelyRepresentable.homProperty.twoFibreProduct_snd F G hF`, then apply
`relativelyRepresentable.domain_isRepresentable` with codomain `B`. -/

end FiberedCategoryOver.Groupoids

end CategoryTheory
