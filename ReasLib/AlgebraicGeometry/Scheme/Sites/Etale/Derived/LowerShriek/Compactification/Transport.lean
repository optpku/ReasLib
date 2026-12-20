/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.InverseImage.Isomorphism
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Module
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.ExtensionByZero

/-!
# Transport between isomorphic compactifications

An isomorphism between two ambient schemes can identify both the open
immersions from the interior and the structure maps to the base. The
triangle lemmas give the corresponding identities for the inverse
isomorphism. The rest of the module records the small étale sheafification,
derived category and Kan extension hypotheses for the two factorizations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme
noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.Etale
namespace CompactificationTransport

-- Local instance justification: use the specified strong sheafification projection before
-- searching unrelated over-site families; this adds no mathematical hypothesis.
-- Local instance justification (search instability): Use the given strong sheafification projection before generic over-site search in this diagram context.
attribute [local instance 10000] HasSheafify.isRightAdjoint

/-- Cancel the actual ambient isomorphism in the interior triangle. -/
theorem inverseInteriorTriangle {X T T' : Scheme.{u}}
    (j : X ⟶ T) (j' : X ⟶ T') (e : T' ≅ T) (hj : j' ≫ e.hom = j) :
    j ≫ e.inv = j' := by
  rw [← hj, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- Cancel the actual ambient isomorphism in the structure triangle. -/
theorem inverseStructureTriangle {Y T T' : Scheme.{u}}
    (p : T ⟶ Y) (p' : T' ⟶ Y) (e : T' ≅ T) (hp : e.hom ≫ p = p') :
    e.inv ≫ p' = p := by
  rw [← hp, ← Category.assoc, e.inv_hom_id, Category.id_comp]

variable {X Y T T' : Scheme.{u}} (j : X ⟶ T) (p : T ⟶ Y)
  (j' : X ⟶ T') (p' : T' ⟶ Y) (e : T' ≅ T)
  (hj : j' ≫ e.hom = j) (hp : e.hom ≫ p = p')
  [sourceOpenImmersion : IsOpenImmersion j] [targetOpenImmersion : IsOpenImmersion j'] (Λ : Type u) [CommRing Λ]
  [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
  [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
  [X.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
  [X.smallEtaleTopology.PreservesSheafification
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
  [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
  [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
  [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u}]
  [Y.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
  [Y.smallEtaleTopology.PreservesSheafification
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
  [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
  [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasSheafify T.smallEtaleTopology (ModuleCat.{u} Λ)]
  [HasSheafify T.smallEtaleTopology AddCommGrpCat.{u}]
  [T.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
  [T.smallEtaleTopology.PreservesSheafification
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
  [∀ U : T.Etale, HasWeakSheafify (T.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
  [HasDerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u} Λ))]
  [HasSheafify T'.smallEtaleTopology (ModuleCat.{u} Λ)]
  [HasSheafify T'.smallEtaleTopology AddCommGrpCat.{u}]
  [T'.smallEtaleTopology.HasSheafCompose (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
  [T'.smallEtaleTopology.PreservesSheafification
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})]
  [∀ U : T'.Etale, HasWeakSheafify (T'.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
  [HasDerivedCategory (Sheaf T'.smallEtaleTopology (ModuleCat.{u} Λ))]
  [∀ F : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ, (etaleRestriction j).op.HasLeftKanExtension F]
  [∀ F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, (etaleRestriction j).op.HasLeftKanExtension F]
  [(forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions (etaleRestriction j).op]

  [targetRestrictionKanModule : ∀ F : X.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ, (etaleRestriction j').op.HasLeftKanExtension F]
  [targetRestrictionKanAdd : ∀ F : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}, (etaleRestriction j').op.HasLeftKanExtension F]
  [targetRestrictionPreservesKan : (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u}).PreservesLeftKanExtensions (etaleRestriction j').op]

  [∀ F : T.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ, (smallEtalePullback j).op.HasLeftKanExtension F]
  [targetInverseImageKan : ∀ F : T'.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ, (smallEtalePullback j').op.HasLeftKanExtension F]
  [∀ F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ, (smallEtalePullback p).op.HasLeftKanExtension F]
  [targetPushforwardKan : ∀ F : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ, (smallEtalePullback p').op.HasLeftKanExtension F]

end CompactificationTransport
end AlgebraicGeometry.Scheme.Etale
end
