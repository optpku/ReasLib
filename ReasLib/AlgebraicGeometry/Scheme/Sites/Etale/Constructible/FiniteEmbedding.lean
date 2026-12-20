/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.Topology.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ConstantDirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible

/-!
# Morphisms finite étale over an open of their image

`CategoryTheory.Sheaf.mapsOntoClosedFiniteEtaleOverOpen` describes a morphism from
a reduced irreducible scheme that factors through a reduced irreducible closed
subscheme of the target. The induced map onto that subscheme is surjective and
becomes finite étale after base change to a nonempty open of the subscheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u w

namespace CategoryTheory.Sheaf

variable {X : Scheme.{u}}

/-- A morphism maps onto a closed irreducible reduced subscheme and is finite étale over a
nonempty open of that subscheme. -/
def mapsOntoClosedFiniteEtaleOverOpen {Y : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  IrreducibleSpace Y ∧ IsReduced Y ∧
    ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (g : Y ⟶ Z),
      IsClosedImmersion i ∧ f = g ≫ i ∧ IrreducibleSpace Z ∧ IsReduced Z ∧
        Function.Surjective g.base ∧
          ∃ (U : Z.Opens), Nonempty U ∧
            Etale (pullback.fst (U.ι) g) ∧ IsFinite (pullback.fst (U.ι) g)

section Noetherian

variable [IsNoetherian X]

section SetValued

variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ (Y : Scheme.{u}), HasWeakSheafify Y.smallEtaleTopology (Type (u + 1))]
variable [HasProducts.{0} (Sheaf X.smallEtaleTopology (Type (u + 1)))]

end SetValued

section AbelianGroups

variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [∀ (Y : Scheme.{u}), HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasCoproducts.{0} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})]

end AbelianGroups

section Modules

variable {Λ : Type w} [CommRing Λ] [IsNoetherianRing Λ]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ (Y : Scheme.{u}), HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ (Y : Scheme.{u}) (U : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [∀ (Y Z : Scheme.{u}) (f : Y ⟶ Z)
  (P : Z.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ),
  (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
variable [HasCoproducts.{0} (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]

end Modules

end Noetherian

section QuasiCompactQuasiSeparated

variable [CompactSpace X] [QuasiSeparatedSpace X]

section SetValued

variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ (Y : Scheme.{u}), HasWeakSheafify Y.smallEtaleTopology (Type (u + 1))]
variable [HasProducts.{0} (Sheaf X.smallEtaleTopology (Type (u + 1)))]

end SetValued

section AbelianGroups

variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [∀ (Y : Scheme.{u}), HasWeakSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable [HasCoproducts.{0} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})]

end AbelianGroups

section Modules

variable {Λ : Type w} [CommRing Λ] [IsNoetherianRing Λ]
variable [HasWeakSheafify X.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ (Y : Scheme.{u}), HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{w} Λ)]
variable [∀ (Y : Scheme.{u}) (U : Y.Etale),
  HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{w} Λ)]
variable [∀ (Y Z : Scheme.{u}) (f : Y ⟶ Z)
  (P : Z.Etaleᵒᵖ ⥤ ModuleCat.{w} Λ),
  (Scheme.smallEtalePullback f).op.HasLeftKanExtension P]
variable [HasCoproducts.{0} (Sheaf X.smallEtaleTopology (ModuleCat.{w} Λ))]

end Modules

end QuasiCompactQuasiSeparated

end CategoryTheory.Sheaf
