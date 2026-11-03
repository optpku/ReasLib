/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Functor.Target
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Variance
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Pushout.IsPullback
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Pushout.Pullback.Map
public import ReasLib.CategoryTheory.Limits.FunctorCategory.Pointwise.Pullback

/-!
# The target functor of internal-hom pullbacks

The pullback square supplied by `IsPushout.internalHom` gives the canonical pointwise pullback
instances. The generic functor-category construction then assembles the pullback functor and its
evaluation comparisons without any additional objectwise pullback hypothesis.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe vC uC uS

namespace CategoryTheory.SimplicialObject.internalHom.pushout.pullback

variable {C : Type uC} [Category.{vC} C]
variable {U V W : SSet.{uS}} (a : U ⟶ V) (b : U ⟶ W)
variable [HasCopowers U C] [HasCopowers V C] [HasCopowers W C]
variable [HasCopowers (CategoryTheory.Limits.pushout a b) C]
variable [HasInternalHoms U C] [HasInternalHoms V C] [HasInternalHoms W C]
variable [HasInternalHoms (CategoryTheory.Limits.pushout a b) C]

end CategoryTheory.SimplicialObject.internalHom.pushout.pullback
