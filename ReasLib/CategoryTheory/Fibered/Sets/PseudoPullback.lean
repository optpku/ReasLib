/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Basic
public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Cartesian
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Closure

/-!
# Pseudo-pullbacks of categories fibred in sets

The explicit based pseudo-pullback of discrete fibrations is again a discrete fibration. The raw
closure statements allow independent universes and separate the stronger cartesian-leg theorem
from its convenient full-property specialization. The final instance supplies the universe-stable
owner used by the common property-selected two-fibre-product API.
-/

@[expose] public section

universe u v w vB uX vX uY vY uS vS

namespace CategoryTheory

open ObjectProperty

variable {C : Type u} [Category.{v} C]

namespace BasedCategory.PseudoPullback

variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}

/- Proof strategy: use `BasedCategory.PseudoPullback.projectionIsFibered F G` for existence of
cartesian lifts. Every vertical morphism in a fibre of the pseudo-pullback is determined by its
two projected components; discreteness of the source fibres makes both components identities,
and `PseudoPullback.hom_ext` gives uniqueness. -/

/- Proof strategy: construct lifts componentwise using discreteness of `X.p` and `Y.p`; uniqueness
in `S` identifies their images, and `PseudoPullback.hom_ext` proves uniqueness of the resulting
lift. -/

end BasedCategory.PseudoPullback

namespace BasedCategory

namespace isFiberedInSets

/- Proof strategy: install `hX` and `hY` as discrete-fibration instances and apply
`PseudoPullback.Projection.InSets.ofCartesian F G`. -/

/- Proof strategy: install `hX`, `hY`, and `hS`; every based functor into a discrete fibration
preserves strongly cartesian arrows, so bundle `F` and `G` as cartesian based functors and apply
`PseudoPullback.ofCartesian`. -/

/- Proof strategy: specialize `pseudoPullback` to the stable universe chosen by
`BasedCategory.PseudoPullback.ObjectProperty.IsClosedUnder`. -/

end isFiberedInSets

end BasedCategory

end CategoryTheory
