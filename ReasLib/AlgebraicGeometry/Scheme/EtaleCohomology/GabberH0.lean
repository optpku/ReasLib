/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.Henselian
public import Mathlib.Topology.QuasiSeparated
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SectionsPullback

/-!
# Global sections and pullback on the small étale site

Global sections of a sheaf of sets on the small Zariski site are its values at the
whole scheme. The pullback constructions identify the terminal objects of the
small Zariski and small étale sites after base change. On the small étale site
this gives a canonical map from global sections of a sheaf to global sections
of its inverse image along a scheme morphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

/-- Global sections of a small Zariski sheaf of sets at the terminal open. -/
abbrev zariskiGlobalSections {X : Scheme.{u}}
    (G : Sheaf X.smallZariskiTopology (Type (u + 1))) : Type (u + 1) :=
  G.obj.obj (op ((smallZariskiOpenFunctor X).obj ⊤))

/-- The pullback of the identity morphism along a scheme morphism is its source. -/
private def pullback_snd_idIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    pullback (𝟙 Y) f ≅ X where
  hom := pullback.snd (𝟙 Y) f
  inv := pullback.lift f (𝟙 X) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      simpa only [Category.comp_id] using
        (pullback.condition (f := 𝟙 Y) (g := f)).symm
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  inv_hom_id := pullback.lift_snd _ _ _

/-- Pullback of the identity étale object is the identity étale object of the source. -/
private def smallEtalePullback_obj_id {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (smallEtalePullback f).obj (MorphismProperty.Over.mk _ (𝟙 Y) inferInstance) ≅
      MorphismProperty.Over.mk _ (𝟙 X) inferInstance :=
  MorphismProperty.Over.isoMk (pullback_snd_idIso f) (by
    change (pullback_snd_idIso f).hom ≫ 𝟙 X = pullback.snd (𝟙 Y) f
    simp [pullback_snd_idIso])

/-- Pullback of the terminal Zariski open is the terminal open of the source. -/
private def smallZariskiPullback_obj_top {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (smallZariskiPullback f).obj ((smallZariskiOpenFunctor Y).obj ⊤) ≅
      (smallZariskiOpenFunctor X).obj ⊤ :=
  MorphismProperty.Over.isoMk
      (pullbackSymmetry (⊤ : Y.Opens).ι f ≪≫ pullbackRestrictIsoRestrict f ⊤) (by
        change (pullbackSymmetry (⊤ : Y.Opens).ι f).hom ≫
          (pullbackRestrictIsoRestrict f ⊤).hom ≫ (f ⁻¹ᵁ (⊤ : Y.Opens)).ι =
            pullback.snd (⊤ : Y.Opens).ι f
        rw [pullbackRestrictIsoRestrict_hom_ι, pullbackSymmetry_hom_comp_fst]) ≪≫
    (smallZariskiOpenFunctor X).mapIso (eqToIso (Opens.map_top f.base))

/-- Canonical restriction of étale global sections along a scheme morphism. -/
@[no_expose]
def etaleGlobalSectionsPullback {X Z : Scheme.{u}} (i : Z ⟶ X)
    [HasWeakSheafify X.smallEtaleTopology (Type u)]
    [HasWeakSheafify Z.smallEtaleTopology (Type u)]
    [∀ P : X.Etaleᵒᵖ ⥤ Type u, (smallEtalePullback i).op.HasLeftKanExtension P]
    (F : Sheaf X.smallEtaleTopology (Type u)) :
    etaleGlobalSections F →
      etaleGlobalSections ((Sheaf.smallEtaleInverseImage i (Type u)).obj F) :=
  fun s ↦
    ((Sheaf.smallEtaleInverseImage i (Type u)).obj F).obj.map
      (op (smallEtalePullback_obj_id i).inv) (etaleSectionsPullback i F s)

end AlgebraicGeometry.Scheme

end
