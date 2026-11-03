/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SheafPseudofunctor
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SheafComparison
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.InverseImage

/-!
# Functoriality of the small-étale inverse-image comparison

The small-étale comparison morphism `c_φ` is functorial in `φ`, an isomorphism
when `φ` lies over an étale scheme morphism, and compatible with inverse image
along a 1-morphism of categories fibred in groupoids.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open FiberedCategoryOver.Groupoids
open AlgebraicGeometry.Scheme
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}

section ComparisonComp

variable {x y z : X.total} (φ : x ⟶ y) (ψ : y ⟶ z)
variable (F : Sheaf X.etaleTopology (Type (u + 1)))
variable [HasWeakSheafify (X.p.obj x).left.smallEtaleTopology (Type (u + 1))]
variable [HasWeakSheafify (X.p.obj y).left.smallEtaleTopology (Type (u + 1))]
variable [∀ P : (X.p.obj y).left.Etaleᵒᵖ ⥤ Type (u + 1),
    (smallEtalePullback (X.p.map φ).left).op.HasLeftKanExtension P]
variable [∀ P : (X.p.obj z).left.Etaleᵒᵖ ⥤ Type (u + 1),
    (smallEtalePullback (X.p.map ψ).left).op.HasLeftKanExtension P]
variable [∀ P : (X.p.obj z).left.Etaleᵒᵖ ⥤ Type (u + 1),
    (smallEtalePullback (X.p.map (φ ≫ ψ)).left).op.HasLeftKanExtension P]
variable [∀ P : (X.p.obj z).left.Etaleᵒᵖ ⥤ Type (u + 1),
    (smallEtalePullback ((X.p.map φ).left ≫ (X.p.map ψ).left)).op.HasLeftKanExtension P]

end ComparisonComp

section ComparisonInverseImage

variable {Y : GroupoidsOver S} (f : Y ⟶ X)
variable {y' y : Y.total} (ψY : y' ⟶ y)
variable (F : Sheaf X.etaleTopology (Type (u + 1)))
variable [HasSheafify Y.etaleTopology (Type (u + 1))]
variable [HasWeakSheafify Y.etaleTopology (Type (u + 1))]
variable [HasWeakSheafify X.etaleTopology (Type (u + 1))]

variable [HasWeakSheafify (Y.p.obj y').left.smallEtaleTopology (Type (u + 1))]
variable [∀ P : (Y.p.obj y).left.Etaleᵒᵖ ⥤ Type (u + 1),
    (smallEtalePullback (Y.p.map ψY).left).op.HasLeftKanExtension P]
variable [HasWeakSheafify (X.p.obj ((toFunctor f).obj y')).left.smallEtaleTopology
    (Type (u + 1))]
variable [∀ P : (X.p.obj ((toFunctor f).obj y)).left.Etaleᵒᵖ ⥤ Type (u + 1),
    (smallEtalePullback (X.p.map ((toFunctor f).map ψY)).left).op.HasLeftKanExtension P]

end ComparisonInverseImage

end AlgebraicGeometry.GroupoidsOver
