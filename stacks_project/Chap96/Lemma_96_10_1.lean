/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SmallEtaleComparison

/-!
# Lemma 96.10.1

If a category fibred in groupoids `X` over `(Sch/S)_fppf` is represented by an
algebraic space `F`, a chosen equivalence `e : F.toGroupoids ≌ X` induces a
continuous and cocontinuous functor `u : F_étale ⥤ X`, hence a morphism of
ringed sites `π_F` and a morphism of ringed topoi `i_F` with `π_F ∘ i_F = id`
and `π_{F,*} = i_F⁻¹`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.GroupoidsOver
open scoped Bicategory MorphismOfTopoiIn

universe u

variable {S : Scheme.{u}}
variable (F : AlgebraicSpace S) (X : GroupoidsOver S) 

/- Lemma 96.10.1: a representing equivalence induces a continuous and
cocontinuous functor from the small étale site to the associated étale site. -/

/- Lemma 96.10.1 (2): `u` induces a morphism of ringed sites
`π_F : (X_étale, O_X) ⟶ (F_étale, O_F)`. -/

variable [HasSheafify (AlgebraicSpace.smallEtaleTopology F) (Type u)]

variable [(AlgebraicSpace.smallEtaleTopology F).HasSheafCompose (forget RingCat.{u})]
variable [X.etaleTopology.HasSheafCompose (forget RingCat.{u})]

/- Lemma 96.10.1 (3): `u` induces a morphism of ringed topoi
`i_F : (Sh(F_étale), O_F) ⟶ (Sh(X_étale), O_X)`. -/

variable [HasWeakSheafify X.etaleTopology (Type u)]

/- Lemma 96.10.1 (4): the composite `π_F ∘ i_F` admits an invertible comparison
with the identity, compatible with the structure sheaf. -/

/- Lemma 96.10.1 (5): `π_{F,*} = i_F⁻¹`. -/

