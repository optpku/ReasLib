/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.RepresentableBy.Variance

/-!
# Variance of chosen simplicial internal homs

This file specializes the choice-free variance API to the canonical representing objects
provided by `internalHom.representableBy`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe vC uC uS

namespace CategoryTheory.SimplicialObject

variable {C : Type uC} [Category.{vC} C]

section Precomp

variable {U V : SSet.{uS}} (a : U ⟶ V) (T : SimplicialObject C)
variable [HasCopowers U C] [HasCopowers V C]
variable [HasInternalHom U T] [HasInternalHom V T]

/-- Precomposition by a simplicial-set morphism induces the corresponding morphism of
internal simplicial mapping objects. -/
@[stacks 017I "internal hom precomposition"]
abbrev internalHom.precomp : internalHom V T ⟶ internalHom U T :=
  internalHom.precompOf a (internalHom.representableBy U T)
    (internalHom.representableBy V T)

end Precomp

section PrecompIdentity

variable (U : SSet.{uS}) (T : SimplicialObject C)
variable [HasCopowers U C] [HasInternalHom U T]

end PrecompIdentity

section PrecompComposition

variable {U V W : SSet.{uS}} (a : U ⟶ V) (b : V ⟶ W) (T : SimplicialObject C)
variable [HasCopowers U C] [HasCopowers V C] [HasCopowers W C]
variable [HasInternalHom U T] [HasInternalHom V T] [HasInternalHom W T]

end PrecompComposition

section Postcomp

variable (U : SSet.{uS}) {T T' : SimplicialObject C} (p : T ⟶ T')
variable [HasCopowers U C]
variable [HasInternalHom U T] [HasInternalHom U T']

/-- Postcomposition by a target morphism induces the corresponding morphism of internal
simplicial mapping objects. -/
@[stacks 017I "internal hom postcomposition"]
def internalHom.postcomp : internalHom U T ⟶ internalHom U T' :=
  internalHom.postcompOf p (internalHom.representableBy U T)
    (internalHom.representableBy U T')

end Postcomp

section PostcompIdentity

variable (U : SSet.{uS}) (T : SimplicialObject C)
variable [HasCopowers U C] [HasInternalHom U T]

end PostcompIdentity

section PostcompComposition

variable (U : SSet.{uS}) {T T' T'' : SimplicialObject C} (p : T ⟶ T') (q : T' ⟶ T'')
variable [HasCopowers U C]
variable [HasInternalHom U T] [HasInternalHom U T'] [HasInternalHom U T'']

end PostcompComposition

section Interchange

variable {U V : SSet.{uS}} (a : U ⟶ V) {T T' : SimplicialObject C} (p : T ⟶ T')
variable [HasCopowers U C] [HasCopowers V C]
variable [HasInternalHom U T] [HasInternalHom V T]
variable [HasInternalHom U T'] [HasInternalHom V T']

end Interchange

end CategoryTheory.SimplicialObject
