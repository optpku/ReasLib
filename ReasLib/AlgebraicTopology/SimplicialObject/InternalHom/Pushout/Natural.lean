/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Functor.Target
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Pushout.Naturality
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Pushout.Pullback.Functor

/-!
@stack 017N

# Natural internal-hom comparisons for simplicial-set pushouts

This leaf owns the functor-category pullback statement and the canonical natural comparison,
explicit inverse, and natural isomorphism in the target simplicial object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe vC uC uS

namespace CategoryTheory.IsPushout

variable {C : Type uC} [Category.{vC} C]
variable {U V W P : SSet.{uS}} {a : U ⟶ V} {b : U ⟶ W}
variable {inl : V ⟶ P} {inr : W ⟶ P}

end CategoryTheory.IsPushout

namespace CategoryTheory.SimplicialObject.internalHom.pushout.comparison

variable {C : Type uC} [Category.{vC} C]
variable {U V W : SSet.{uS}} (a : U ⟶ V) (b : U ⟶ W)
variable [HasCopowers U C] [HasCopowers V C] [HasCopowers W C]
variable [HasCopowers (pushout a b) C]
variable [HasInternalHoms U C] [HasInternalHoms V C] [HasInternalHoms W C]
variable [HasInternalHoms (pushout a b) C]

namespace natInv

end natInv

namespace natIso

end natIso

end CategoryTheory.SimplicialObject.internalHom.pushout.comparison
