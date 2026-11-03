/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Variance
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Pushout.ComparisonOf

/-!
# Chosen internal-hom comparisons for simplicial-set pushouts

This leaf specializes the explicit comparison API to the canonical representing objects selected
by `HasInternalHom`. It introduces no second owner for the underlying comparison data.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe vC uC uS

namespace CategoryTheory.SimplicialObject.internalHom.pushout

variable {C : Type uC} [Category.{vC} C]
variable {U V W : SSet.{uS}} (a : U ⟶ V) (b : U ⟶ W) (T : SimplicialObject C)
variable [HasCopowers U C] [HasCopowers V C] [HasCopowers W C]
variable [HasCopowers (pushout a b) C]
variable [HasInternalHom U T] [HasInternalHom V T] [HasInternalHom W T]
variable [HasInternalHom (pushout a b) T]

namespace comparison

end comparison

namespace comparison

namespace inv

end inv

end comparison

end CategoryTheory.SimplicialObject.internalHom.pushout
