/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Representability
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Functor.Index

/-!
# Variance of the simplicial internal-hom presheaf

This file owns the two variance actions on the presheaf represented by a simplicial internal
hom, before any representing object is chosen. Precomposition changes the indexing simplicial
set contravariantly, while postcomposition changes the target simplicial object covariantly.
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

/-- Precomposition by an indexing map, before choosing representing objects. It sends a map
out of the `V`-indexed copower to its composite with the `U`-to-`V` reindexing morphism. -/
@[stacks 017I "precomposition on internal-hom presheaves"]
def internalHom.presheaf.precomp :
    internalHom.presheaf V T ⟶ internalHom.presheaf U T :=
  Functor.whiskerRight
    (NatTrans.op (copower.indexHom.natTrans (C := C) a)) (yoneda.obj T)

end Precomp

section Postcomp

variable (U : SSet.{uS}) {T T' : SimplicialObject C} (p : T ⟶ T')
variable [HasCopowers U C]

/-- Postcomposition by a morphism of target simplicial objects, before choosing representing
objects. -/
@[stacks 017I "postcomposition on internal-hom presheaves"]
def internalHom.presheaf.postcomp :
    internalHom.presheaf U T ⟶ internalHom.presheaf U T' :=
  Functor.whiskerLeft (copower.functor U).op (yoneda.map p)

end Postcomp

section Interchange

variable {U V : SSet.{uS}} (a : U ⟶ V) {T T' : SimplicialObject C} (p : T ⟶ T')
variable [HasCopowers U C] [HasCopowers V C]

end Interchange

end CategoryTheory.SimplicialObject
