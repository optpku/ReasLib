/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Sites.Continuous
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ConstantPullback

/-!
# Abelian étale pullback along an endomorphism acting trivially on the site

A specified natural isomorphism from the identity on the small étale site
to pullback along a scheme endomorphism induces a natural isomorphism from
abelian sheaf pullback to the identity. The construction uses uniqueness
of left adjoints and provides the component map from the pullback of a
coefficient sheaf to the original sheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Identification of abelian-sheaf pullback with the identity induced by a natural
isomorphism `𝟭 X.Etale ≅ smallEtalePullback g`. -/
noncomputable def etaleAbelianSheafPullbackIso {X : Scheme.{u}} {g : X ⟶ X}
    (η : 𝟭 X.Etale ≅ smallEtalePullback g) :
    etaleAbelianSheafPullback g ≅ 𝟭 (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  Adjunction.leftAdjointUniq
    ((smallEtalePullback g).sheafAdjunctionContinuous AddCommGrpCat.{u}
      X.smallEtaleTopology X.smallEtaleTopology)
    (Adjunction.id.ofNatIsoRight
      (Functor.sheafPushforwardContinuousId' η.symm
        AddCommGrpCat.{u} X.smallEtaleTopology).symm)

/-- The component of the coefficient identification at an abelian sheaf is a morphism
`(etaleAbelianSheafPullback g).obj F ⟶ F`. -/
noncomputable def etaleAbelianSheafPullbackIso_hom_app {X : Scheme.{u}} {g : X ⟶ X}
    (η : 𝟭 X.Etale ≅ smallEtalePullback g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (etaleAbelianSheafPullback g).obj F ⟶ F :=
  (etaleAbelianSheafPullbackIso η).hom.app F

end AlgebraicGeometry.Scheme.Hom
