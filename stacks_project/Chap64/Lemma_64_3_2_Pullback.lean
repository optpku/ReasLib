/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.PullbackIso

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/- Pullback on small-étale cohomology of an arbitrary abelian sheaf. -/

/- Pullback sends zero to zero. -/

/- The natural isomorphism identifies coefficient pullback with the identity. -/
#check (AlgebraicGeometry.Scheme.Hom.etaleAbelianSheafPullbackIso :
  ∀ {X : Scheme.{u}} {g : X ⟶ X} (η : 𝟭 X.Etale ≅ smallEtalePullback g),
    etaleAbelianSheafPullback g ≅ 𝟭 (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))

/- The coefficient identification has a component at every abelian sheaf. -/
#check (AlgebraicGeometry.Scheme.Hom.etaleAbelianSheafPullbackIso_hom_app :
  ∀ {X : Scheme.{u}} {g : X ⟶ X}
    (η : 𝟭 X.Etale ≅ smallEtalePullback g)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}),
    (etaleAbelianSheafPullback g).obj F ⟶ F)

/- Pullback and coefficient identification induce a cohomology endomorphism. -/

/- The cohomology endomorphism is the composite defining it. -/

/- Each component commutes with the structure morphism to the base. -/

end AlgebraicGeometry.Scheme.Hom
