/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SmallEtaleComparison
public import ReasLib.CategoryTheory.Sites.Topos.Continuous

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.GroupoidsOver
open scoped Bicategory MorphismOfTopoiIn

universe u

variable {S : Scheme.{u}} (F : AlgebraicSpace S) (X : GroupoidsOver S)

variable [HasSheafify (AlgebraicSpace.smallEtaleTopology F) (Type u)]

variable [(AlgebraicSpace.smallEtaleTopology F).HasSheafCompose
    (forget RingCat.{u} : RingCat.{u} ⥤ Type u)]
variable [X.etaleTopology.HasSheafCompose (forget RingCat.{u} : RingCat.{u} ⥤ Type u)]

variable [HasWeakSheafify X.etaleTopology (Type u)]

/- 96.10.2.1 If an algebraic stack X over S is represented by an algebraic space F,
with equivalence j : F.toGroupoids ≌ X inducing the continuous cocontinuous functor
u = smallEtaleFunctor F X j : smallEtaleSite F ⥤ X.total, then restriction of an
étale sheaf ℱ is ℱ|_{F_étale} = i_F⁻¹ ℱ = π_{F,*} ℱ. -/

variable (ℱ : Sheaf X.etaleTopology (Type u)) (U : AlgebraicSpace.smallEtaleSite F)

