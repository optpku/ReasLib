/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Variance
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Target maps on internal-hom pullbacks

For a fixed span of simplicial sets, postcomposition in the target induces the canonical map
between the corresponding objectwise pullbacks.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe vC uC uS

namespace CategoryTheory.SimplicialObject.internalHom.pushout.pullback

variable {C : Type uC} [Category.{vC} C]
variable {U V W : SSet.{uS}} (a : U ⟶ V) (b : U ⟶ W)
variable [HasCopowers U C] [HasCopowers V C] [HasCopowers W C]

section Map

variable {T T' : SimplicialObject C} (p : T ⟶ T')
variable [HasInternalHom U T] [HasInternalHom V T] [HasInternalHom W T]
variable [HasInternalHom U T'] [HasInternalHom V T'] [HasInternalHom W T']
variable [HasPullback (precomp a T) (precomp b T)]
variable [HasPullback (precomp a T') (precomp b T')]

end Map

section Identity

variable (X : SimplicialObject C)
variable [HasInternalHom U X] [HasInternalHom V X] [HasInternalHom W X]
variable [HasPullback (precomp a X) (precomp b X)]

end Identity

section Composition

variable {X Y Z : SimplicialObject C} (p : X ⟶ Y) (q : Y ⟶ Z)
variable [HasInternalHom U X] [HasInternalHom V X] [HasInternalHom W X]
variable [HasInternalHom U Y] [HasInternalHom V Y] [HasInternalHom W Y]
variable [HasInternalHom U Z] [HasInternalHom V Z] [HasInternalHom W Z]
variable [HasPullback (precomp a X) (precomp b X)]
variable [HasPullback (precomp a Y) (precomp b Y)]
variable [HasPullback (precomp a Z) (precomp b Z)]

end Composition

end CategoryTheory.SimplicialObject.internalHom.pushout.pullback
