/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.Tactic.CrossRefAttribute

/-!
# Localization of commutative-ring presheaves

This file extends the localization API for presheaves on topological spaces to presheaves on an
arbitrary category.  A compatible family of submonoids determines an explicit objectwise
localization functor, its canonical map, and the maps supplied by the localization universal
property.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C]

/-- A compatible family of submonoids in a commutative-ring-valued presheaf. -/
@[stacks 0EMB "compatible submonoid family"]
abbrev SubmonoidPresheaf (O : Cᵒᵖ ⥤ CommRingCat.{w}) :=
  { family : ∀ U : Cᵒᵖ, Submonoid (O.obj U) //
      ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), family U ≤ (family V).comap (O.map f).hom }

namespace SubmonoidPresheaf

variable {O : Cᵒᵖ ⥤ CommRingCat.{w}} (S : SubmonoidPresheaf O)

/-- The submonoid of sections at an object. -/
abbrev obj (U : Cᵒᵖ) : Submonoid (O.obj U) := S.1 U

/-- Restriction maps preserve the chosen submonoids. -/
abbrev map {U V : Cᵒᵖ} (f : U ⟶ V) : S.obj U ≤ (S.obj V).comap (O.map f).hom := S.2 f

/-- Construct a compatible family from its objectwise submonoids and restriction proof. -/
def mk (family : ∀ U : Cᵒᵖ, Submonoid (O.obj U))
    (compatibility : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V), family U ≤ (family V).comap (O.map f).hom) :
    SubmonoidPresheaf O := ⟨family, compatibility⟩

/-- The localization of the ring of sections at one object. -/
noncomputable abbrev localizationObj (U : Cᵒᵖ) : CommRingCat.{w} :=
  CommRingCat.of (Localization (S.obj U))

/-- Restriction on objectwise localizations, induced by restriction on the original presheaf. -/
noncomputable def localizationMap {U V : Cᵒᵖ} (f : U ⟶ V) :
    S.localizationObj U ⟶ S.localizationObj V :=
  CommRingCat.ofHom (IsLocalization.map _ (O.map f).hom (S.map f))

/-- Objectwise localization respects identity restriction maps. -/
theorem localizationMap_id (U : Cᵒᵖ) :
    S.localizationMap (𝟙 U) = 𝟙 (S.localizationObj U) := by
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (S.obj U)
  change (IsLocalization.map _ (O.map (𝟙 U)).hom (S.map (𝟙 U))).comp
      (algebraMap _ _) = (RingHom.id _).comp (algebraMap _ _)
  rw [IsLocalization.map_comp]
  simp

/-- Objectwise localization respects composition of restriction maps. -/
theorem localizationMap_comp {U V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) :
    S.localizationMap (f ≫ g) = S.localizationMap f ≫ S.localizationMap g := by
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (S.obj U)
  change (IsLocalization.map _ (O.map (f ≫ g)).hom (S.map (f ≫ g))).comp
      (algebraMap _ _) =
    ((IsLocalization.map _ (O.map g).hom (S.map g)).comp
      (IsLocalization.map _ (O.map f).hom (S.map f))).comp (algebraMap _ _)
  rw [IsLocalization.map_comp]
  rw [RingHom.comp_assoc]
  rw [IsLocalization.map_comp]
  rw [← RingHom.comp_assoc]
  rw [IsLocalization.map_comp]
  simp only [Functor.map_comp, CommRingCat.hom_comp]
  rw [RingHom.comp_assoc]

/-- The objectwise localization presheaf associated to a compatible family of submonoids. -/
@[stacks 0EMB "localization presheaf"]
protected noncomputable def localizationPresheaf : Cᵒᵖ ⥤ CommRingCat.{w} where
  obj := S.localizationObj
  map := S.localizationMap
  map_id := S.localizationMap_id
  map_comp := S.localizationMap_comp

/-- Each value of the localization presheaf carries its canonical algebra structure over the
original ring of sections. -/
noncomputable instance localizationAlgebra (U : Cᵒᵖ) :
    Algebra (O.obj U) (S.localizationPresheaf.obj U) :=
  inferInstanceAs (Algebra (O.obj U) (Localization (S.obj U)))

/-- Each value of the localization presheaf satisfies the canonical `IsLocalization`
property. -/
noncomputable instance localizationIsLocalization (U : Cᵒᵖ) :
    IsLocalization (S.obj U) (S.localizationPresheaf.obj U) :=
  inferInstanceAs (IsLocalization (S.obj U) (Localization (S.obj U)))

/-- The component of the canonical map from a presheaf to its objectwise localization. -/
noncomputable def toLocalizationPresheafApp (U : Cᵒᵖ) :
    O.obj U ⟶ S.localizationPresheaf.obj U :=
  CommRingCat.ofHom (algebraMap (O.obj U) (Localization (S.obj U)))

/-- The components of the canonical localization map commute with restriction. -/
theorem toLocalizationPresheafApp_naturality {U V : Cᵒᵖ} (f : U ⟶ V) :
    O.map f ≫ S.toLocalizationPresheafApp V =
      S.toLocalizationPresheafApp U ≫ S.localizationPresheaf.map f := by
  apply CommRingCat.hom_ext
  change (algebraMap (O.obj V) (Localization (S.obj V))).comp (O.map f).hom =
    (IsLocalization.map (Localization (S.obj V)) (O.map f).hom (S.map f)).comp
      (algebraMap (O.obj U) (Localization (S.obj U)))
  rw [IsLocalization.map_comp]

/-- The canonical morphism from a presheaf of rings to its objectwise localization. -/
@[stacks 0EMB "map to localization presheaf"]
noncomputable def toLocalizationPresheaf : O ⟶ S.localizationPresheaf where
  app := S.toLocalizationPresheafApp
  naturality _ _ f := S.toLocalizationPresheafApp_naturality f

/-- A morphism out of the original presheaf maps the distinguished sections to units. -/
@[stacks 01D0 "maps distinguished sections to units",
  stacks 0EMB "maps distinguished sections to units"]
def MapsToUnits {A : Cᵒᵖ ⥤ CommRingCat.{w}} (f : O ⟶ A) : Prop :=
  ∀ ⦃U : Cᵒᵖ⦄ (s : S.obj U), IsUnit ((f.app U).hom s.1)

namespace Universal

/-- The component of the lift through a localization presheaf. -/
noncomputable def liftApp {A : Cᵒᵖ ⥤ CommRingCat.{w}}
    (f : O ⟶ A) (hf : S.MapsToUnits f) (U : Cᵒᵖ) :
    S.localizationPresheaf.obj U ⟶ A.obj U :=
  CommRingCat.ofHom (IsLocalization.lift (fun s ↦ hf s))

end Universal

end SubmonoidPresheaf

end CategoryTheory.Presheaf
