/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Object
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Covering
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Small
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Module sheaves and crystals on crystalline categories

A `CrystallineModuleSheaf.ModuleSheaf` assigns a sheaf of modules to each
thickening. A morphism of thickenings gives a comparison from the pulled-back
target sheaf to the source sheaf, with identity and composition laws given by
the canonical pullback isomorphisms. Local quasi-coherence means that each
assigned sheaf is quasi-coherent. The crystal condition requires all comparison
morphisms to be isomorphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace CrystallineModuleSheaf

/-- A module-sheaf assignment on a chosen crystalline category, including the
comparison maps induced by its thickening morphisms. -/
structure ModuleSheaf.{u, v} (C : Type v) [Category C]
    (thickening : C → Scheme.{u})
    (thickeningMap : ∀ {A B : C}, (A ⟶ B) → (thickening A ⟶ thickening B)) where
  /-- The module sheaf assigned to each object. -/
  obj : ∀ A : C, (thickening A).Modules
  /-- The comparison morphism assigned to each category morphism. -/
  comparison : ∀ {A B : C} (f : A ⟶ B),
    (Scheme.Modules.pullback (thickeningMap f)).obj (obj B) ⟶ obj A

  /-- The thickening map preserves identity morphisms. -/
  map_id : ∀ A : C, thickeningMap (𝟙 A) = 𝟙 (thickening A)
  /-- The thickening map preserves composition. -/
  map_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
    thickeningMap (f ≫ g) = thickeningMap f ≫ thickeningMap g
  /-- Identity comparisons agree with canonical pullback along the identity. -/
  comparison_id : ∀ A : C,
    comparison (𝟙 A) =
      (Scheme.Modules.pullbackCongr (map_id A)).hom.app (obj A) ≫
        (Scheme.Modules.pullbackId (thickening A)).hom.app (obj A)
  /-- Comparison maps respect composition and the canonical pullback compositor. -/
  comparison_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
    comparison (f ≫ g) =
      (Scheme.Modules.pullbackCongr (map_comp f g)).hom.app (obj D) ≫
        (Scheme.Modules.pullbackComp (thickeningMap f) (thickeningMap g)).inv.app (obj D) ≫
        (Scheme.Modules.pullback (thickeningMap f)).map (comparison g) ≫ comparison f

universe u v

/-- Construct module-sheaf data from its objectwise assignments and comparison maps. -/
def ModuleSheaf.of
    {C : Type v} [Category C]
    (thickening : C → Scheme.{u})
    (thickeningMap : ∀ {A B : C}, (A ⟶ B) → (thickening A ⟶ thickening B))
    (obj : ∀ A : C, (thickening A).Modules)
    (comparison : ∀ {A B : C} (f : A ⟶ B),
      (Scheme.Modules.pullback (thickeningMap f)).obj (obj B) ⟶ obj A)
    (map_id : ∀ A : C, thickeningMap (𝟙 A) = 𝟙 (thickening A))
    (map_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
      thickeningMap (f ≫ g) = thickeningMap f ≫ thickeningMap g)
    (comparison_id : ∀ A : C, comparison (𝟙 A) =
      (Scheme.Modules.pullbackCongr (map_id A)).hom.app (obj A) ≫
        (Scheme.Modules.pullbackId (thickening A)).hom.app (obj A))
    (comparison_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
      comparison (f ≫ g) =
        (Scheme.Modules.pullbackCongr (map_comp f g)).hom.app (obj D) ≫
          (Scheme.Modules.pullbackComp (thickeningMap f) (thickeningMap g)).inv.app (obj D) ≫
          (Scheme.Modules.pullback (thickeningMap f)).map (comparison g) ≫ comparison f)
 :
    ModuleSheaf C thickening thickeningMap :=
  { obj, comparison, map_id, map_comp, comparison_id, comparison_comp }

/-- The objectwise field of `ModuleSheaf.of`. -/
theorem ModuleSheaf.of_obj
    {C : Type v} [Category C]
    (thickening : C → Scheme.{u})
    (thickeningMap : ∀ {A B : C}, (A ⟶ B) → (thickening A ⟶ thickening B))
    (obj : ∀ A : C, (thickening A).Modules)
    (comparison : ∀ {A B : C} (f : A ⟶ B),
      (Scheme.Modules.pullback (thickeningMap f)).obj (obj B) ⟶ obj A)
    (map_id : ∀ A : C, thickeningMap (𝟙 A) = 𝟙 (thickening A))
    (map_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
      thickeningMap (f ≫ g) = thickeningMap f ≫ thickeningMap g)
    (comparison_id : ∀ A : C, comparison (𝟙 A) =
      (Scheme.Modules.pullbackCongr (map_id A)).hom.app (obj A) ≫
        (Scheme.Modules.pullbackId (thickening A)).hom.app (obj A))
    (comparison_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
      comparison (f ≫ g) =
        (Scheme.Modules.pullbackCongr (map_comp f g)).hom.app (obj D) ≫
          (Scheme.Modules.pullbackComp (thickeningMap f) (thickeningMap g)).inv.app (obj D) ≫
          (Scheme.Modules.pullback (thickeningMap f)).map (comparison g) ≫ comparison f)
 :
    ∀ A : C, (ModuleSheaf.of thickening thickeningMap obj comparison map_id map_comp comparison_id comparison_comp).obj A = obj A := fun _ => rfl

/-- The comparison field of `ModuleSheaf.of`. -/
theorem ModuleSheaf.of_comparison
    {C : Type v} [Category C]
    (thickening : C → Scheme.{u})
    (thickeningMap : ∀ {A B : C}, (A ⟶ B) → (thickening A ⟶ thickening B))
    (obj : ∀ A : C, (thickening A).Modules)
    (comparison : ∀ {A B : C} (f : A ⟶ B),
      (Scheme.Modules.pullback (thickeningMap f)).obj (obj B) ⟶ obj A)
    (map_id : ∀ A : C, thickeningMap (𝟙 A) = 𝟙 (thickening A))
    (map_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
      thickeningMap (f ≫ g) = thickeningMap f ≫ thickeningMap g)
    (comparison_id : ∀ A : C, comparison (𝟙 A) =
      (Scheme.Modules.pullbackCongr (map_id A)).hom.app (obj A) ≫
        (Scheme.Modules.pullbackId (thickening A)).hom.app (obj A))
    (comparison_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
      comparison (f ≫ g) =
        (Scheme.Modules.pullbackCongr (map_comp f g)).hom.app (obj D) ≫
          (Scheme.Modules.pullbackComp (thickeningMap f) (thickeningMap g)).inv.app (obj D) ≫
          (Scheme.Modules.pullback (thickeningMap f)).map (comparison g) ≫ comparison f)

    {A B : C} (f : A ⟶ B) :
    (ModuleSheaf.of thickening thickeningMap obj comparison map_id map_comp comparison_id comparison_comp).comparison f = comparison f := rfl

/-- The thickening maps and coefficient comparisons preserve identities and composition. -/
theorem ModuleSheaf.spec
    {C : Type v} [Category C]
    {thickening : C → Scheme.{u}}
    {thickeningMap : ∀ {A B : C}, (A ⟶ B) → (thickening A ⟶ thickening B)}
    (F : ModuleSheaf C thickening thickeningMap) :
    (∀ A : C, thickeningMap (𝟙 A) = 𝟙 (thickening A)) ∧
    (∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
      thickeningMap (f ≫ g) = thickeningMap f ≫ thickeningMap g) ∧
    (∀ A : C, F.comparison (𝟙 A) =
      (Scheme.Modules.pullbackCongr (F.map_id A)).hom.app (F.obj A) ≫
        (Scheme.Modules.pullbackId (thickening A)).hom.app (F.obj A)) ∧
    (∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D), F.comparison (f ≫ g) =
      (Scheme.Modules.pullbackCongr (F.map_comp f g)).hom.app (F.obj D) ≫
        (Scheme.Modules.pullbackComp (thickeningMap f) (thickeningMap g)).inv.app (F.obj D) ≫
        (Scheme.Modules.pullback (thickeningMap f)).map (F.comparison g) ≫ F.comparison f) :=
  ⟨F.map_id, F.map_comp, F.comparison_id, F.comparison_comp⟩

/-- A coefficient family is locally quasi-coherent when every assigned module is quasi-coherent. -/
abbrev ModuleSheaf.IsLocallyQuasiCoherent
    {C : Type v} [Category C] {thickening : C → Scheme.{u}}
    {thickeningMap : ∀ {A B : C}, (A ⟶ B) → (thickening A ⟶ thickening B)}
    (F : ModuleSheaf C thickening thickeningMap) : Prop :=
  ∀ A : C, (F.obj A).IsQuasicoherent

/-- Local quasi-coherence is equivalent to objectwise quasi-coherence. -/
theorem ModuleSheaf.isLocallyQuasiCoherent_iff
    {C : Type v} [Category C] {thickening : C → Scheme.{u}}
    {thickeningMap : ∀ {A B : C}, (A ⟶ B) → (thickening A ⟶ thickening B)}
    (F : ModuleSheaf C thickening thickeningMap) :
    F.IsLocallyQuasiCoherent ↔ ∀ A : C, (F.obj A).IsQuasicoherent := Iff.rfl

/-- A coefficient family is a crystal when all of its comparison morphisms are invertible. -/
abbrev ModuleSheaf.IsCrystal
    {C : Type v} [Category C] {thickening : C → Scheme.{u}}
    {thickeningMap : ∀ {A B : C}, (A ⟶ B) → (thickening A ⟶ thickening B)}
    (F : ModuleSheaf C thickening thickeningMap) : Prop :=
  ∀ {A B : C} (f : A ⟶ B), IsIso (F.comparison f)

/-- Every comparison morphism of a crystal is invertible. -/
theorem ModuleSheaf.IsCrystal.comparison_isIso
    {C : Type v} [Category C] {thickening : C → Scheme.{u}}
    {thickeningMap : ∀ {A B : C}, (A ⟶ B) → (thickening A ⟶ thickening B)}
    {F : ModuleSheaf C thickening thickeningMap} [hF : ModuleSheaf.IsCrystal F]
    {A B : C} (f : A ⟶ B) : IsIso (F.comparison f) :=
  hF f

/-- The crystal condition is equivalent to invertibility of each comparison. -/
theorem ModuleSheaf.isCrystal_iff
    {C : Type v} [Category C] {thickening : C → Scheme.{u}}
    {thickeningMap : ∀ {A B : C}, (A ⟶ B) → (thickening A ⟶ thickening B)}
    (F : ModuleSheaf C thickening thickeningMap) :
    F.IsCrystal ↔ ∀ {A B : C} (f : A ⟶ B), IsIso (F.comparison f) := Iff.rfl

end CrystallineModuleSheaf

open CrystallineModuleSheaf

variable {S : Scheme.{u}} {I : S.IdealSheafData}
  {γ : ∀ V : S.affineOpens, DividedPowers (I.ideal V)}
  {h_compatible :
    ∀ (V : S.affineOpens) (f : Γ(S, V)),
      (γ V).IsDPMorphism (γ (S.affineBasicOpen f))
        (S.presheaf.map (homOfLE (S.basicOpen_le f)).op).hom}
  {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}

namespace CrystallineModuleSheaf

namespace CrisModuleSheaf

end CrisModuleSheaf

end CrystallineModuleSheaf

end
