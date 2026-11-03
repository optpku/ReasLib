/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

-- The lifted layer supplies both canonical slice models. This leaf owns only the genuine
-- heterogeneous boundary where source and target may have different total-category universes.
public import ReasLib.CategoryTheory.Fibered.Representable.Lifted
import Mathlib.Tactic.CrossRefAttribute

/-!
# Representable fibred groupoids over a common base

Heterogeneous representability and bridges between fixed-owner and over-base presentations.
-/

@[expose] public section

universe u v w vS wX vX wY vY

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

/- Proof strategy: rewrite `slice.p` and `sliceLift.p`, then reassociate the explicit composite
defining `sliceLift.projection`. -/

/- Proof strategy: unfold `sliceLiftToSlice` and `BasedFunctor.ofFunctor`. -/

/- Proof strategy: use `Cat.TwoULift.up (Over U)` as inverse and lift the unit and counit of
`Cat.TwoULift.equiv (Over U)` to vertical based natural isomorphisms. -/

/- Proof strategy: unfold `IsRepresentable.OverBase`. -/

namespace IsRepresentable

/- Proof strategy: convert between bicategorical equivalences and quasi-invertible based
functors using `BasedFunctor.isEquivalence_iff_exists_equivalence`. -/

/- Proof strategy: compare both properties through `IsRepresentable.OverBase`. -/

end IsRepresentable

namespace IsRepresentable.Lifted

/- Proof strategy: convert a bicategorical equivalence to its based forward morphism and compose
with `sliceLiftToSlice`. Conversely, compose a heterogeneous slice presentation with a
quasi-inverse of `sliceLiftToSlice` and package the resulting same-owner data as a bicategorical
equivalence. -/

end IsRepresentable.Lifted

namespace IsRepresentable.OverBase

/- Proof strategy: compose a chosen slice presentation with a based quasi-inverse of `e` in one
direction and with `e` in the other, using closure of `BasedFunctor.IsEquivalence` under
composition. -/

end IsRepresentable.OverBase

end FiberedCategoryOver.Groupoids

end CategoryTheory
