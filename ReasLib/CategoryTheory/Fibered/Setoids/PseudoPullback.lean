/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Closure
public import ReasLib.CategoryTheory.Fibered.Setoids.Bicategory
import ReasLib.CategoryTheory.Limits.CategoricalPullback.Faithful

/-!
# Pseudo-pullbacks of categories fibred in setoids

Faithfulness of the explicit based pseudo-pullback projection is inherited from its two source
projections. Together with groupoid-valued closure, this gives closure of categories fibred in
setoids under the common two-fibre-product construction. The raw statements allow independent
universes and distinguish cartesian-leg closure from its target-in-groupoids and full-property
specializations.
-/

@[expose] public section

universe u v w vB uX vX uY vY uS vS

namespace CategoryTheory

open Bicategory ObjectProperty

variable {C : Type u} [Category.{v} C]

namespace BasedCategory.PseudoPullback

variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}

/- Proof strategy: equality after projection identifies both component maps by faithfulness of
`X.p` and `Y.p`; conclude with `PseudoPullback.hom_ext`. -/

/- Proof strategy: combine `projectionIsFibered F G` with
`Projection.faithful F.toBasedFunctor G.toBasedFunctor`, then apply
`Functor.IsFibered.InSetoids.iff_inGroupoids_faithful`. -/

/- Proof strategy: combine `Projection.inGroupoids` with `Projection.faithful`, then apply
`IsFibered.InSetoids.iff_inGroupoids_faithful`. -/

end BasedCategory.PseudoPullback

namespace BasedCategory

namespace isFiberedInSetoids

/- Proof strategy: install `hX` and `hY` as setoid-fibration instances and apply
`PseudoPullback.Projection.InSetoids.ofCartesian F G`. -/

/- Proof strategy: install `hX`, `hY`, and `hS`, then apply
`PseudoPullback.Projection.InSetoids.ofGroupoidTarget F G`. -/

/- Proof strategy: map `hS` along
`BasedCategory.isFiberedInSetoids.le_isFiberedInGroupoids`, then apply
`PseudoPullback.ofGroupoidTarget`. -/

/- Proof strategy: specialize `pseudoPullback` to the stable universe chosen by
`BasedCategory.PseudoPullback.ObjectProperty.IsClosedUnder`. -/

end isFiberedInSetoids

end BasedCategory

end CategoryTheory
