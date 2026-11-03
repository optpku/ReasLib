/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.DerivedBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Presentation

/-!
# Represented-site derived étale base change
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape
open AlgebraicGeometry.GroupoidsOver
open CategoryTheory.Functor
open CategoryTheory.Sheaf.InternalModule
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

variable {X Y Y' : GroupoidsOver S} (f : X ⟶ Y) (g : Y' ⟶ Y)

variable {F' G' : AlgebraicSpace S}

variable [HasSheafify X.etaleTopology AddCommGrpCat.{u}]
variable [HasSheafify Y.etaleTopology AddCommGrpCat.{u}]
variable [HasSheafify Y'.etaleTopology AddCommGrpCat.{u}]

variable [HasSheafify (AlgebraicSpace.smallEtaleTopology F') AddCommGrpCat.{u}]
variable [HasSheafify (AlgebraicSpace.smallEtaleTopology G') AddCommGrpCat.{u}]

variable [HasSheafify (AlgebraicSpace.smallEtaleTopology F') (Type u)]
variable [HasSheafify (AlgebraicSpace.smallEtaleTopology G') (Type u)]

variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf X.etaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf Y.etaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf Y'.etaleTopology AddCommGrpCat.{u})]

variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf (AlgebraicSpace.smallEtaleTopology F') AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf (AlgebraicSpace.smallEtaleTopology G') AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf X.etaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf Y.etaleTopology AddCommGrpCat.{u})]
variable [HasDerivedCategory (Sheaf Y'.etaleTopology AddCommGrpCat.{u})]

variable [HasDerivedCategory
    (Sheaf (AlgebraicSpace.smallEtaleTopology F') AddCommGrpCat.{u})]
variable [HasDerivedCategory
    (Sheaf (AlgebraicSpace.smallEtaleTopology G') AddCommGrpCat.{u})]

variable [X.etaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [Y.etaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [Y'.etaleTopology.WEqualsLocallyBijective AddCommGrpCat.{u}]

variable [(AlgebraicSpace.smallEtaleTopology F').WEqualsLocallyBijective
    AddCommGrpCat.{u}]
variable [(AlgebraicSpace.smallEtaleTopology G').WEqualsLocallyBijective
    AddCommGrpCat.{u}]

end AlgebraicGeometry.GroupoidsOver
