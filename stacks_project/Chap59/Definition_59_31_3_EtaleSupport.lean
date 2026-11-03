/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Etale

#check (geometricStalk :
  ∀ {S : Scheme.{u}} (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (sbar : Scheme.GeometricPoint S), AddCommGrpCat.{u})

#check (abelianSheafSupport :
  ∀ {S : Scheme.{u}} (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}), Set S)

#check (largestVanishingOpen :
  ∀ {S : Scheme.{u}} (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)), U.left.Opens)

#check (abelianSheafSectionSupport :
  ∀ {S : Scheme.{u}} (F : Sheaf S.smallEtaleTopology AddCommGrpCat.{u}) (U : S.Etale)
    (σ : F.1.obj (op U)), TopologicalSpace.Closeds U.left)

end AlgebraicGeometry.Scheme.Etale
