/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.MayerVietoris

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace EtaleMayerVietoris

variable {X : Scheme.{u}}
variable [HasWeakSheafify X.smallEtaleTopology (Type u)]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})]
variable (U V : X.Opens) (hUV : U ⊔ V = ⊤)

variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

#check (mapAt (X := X) (𝟙 F) 0 (Scheme.Etale.mk (𝟙 X)) :
    F.H' 0 (Scheme.Etale.mk (𝟙 X)) ⟶ F.H' 0 (Scheme.Etale.mk (𝟙 X)))

end EtaleMayerVietoris
