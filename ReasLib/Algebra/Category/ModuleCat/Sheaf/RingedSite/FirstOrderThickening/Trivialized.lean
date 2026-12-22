/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EpiMono
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TrivSqZeroExt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FirstOrderThickening
public import Mathlib.CategoryTheory.Category.Factorisation
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Trivialized first-order thickenings of a ringed topos

After identifying underlying topoi, a first-order thickening `π : O' ⟶ O` is trivial when it
admits a section. The canonical objects are trivial square-zero extensions `O ⊕ I`, and
section-compatible algebra maps over `O` correspond to maps of `O`-modules.
-/

@[expose] public section

open CategoryTheory Opposite
open SheafOfModules.RingedSite
open SheafOfModules.RingedSite.TrivSqZeroExt

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.FirstOrderThickening

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{max u v} RingCat.{max u v})]

/-- A morphism of trivialized first-order thickenings of `O` is an algebra map over `O`
that intertwines the chosen sections. -/
structure SplitHom {O'₁ O'₂ O : Sheaf J CommRingCat.{max u v}}
    (π₁ : O'₁ ⟶ O) (π₂ : O'₂ ⟶ O) (σ₁ : O ⟶ O'₁) (σ₂ : O ⟶ O'₂) where
  /-- The morphism of thickened ring sheaves `O'₁ ⟶ O'₂`. -/
  hom : O'₁ ⟶ O'₂
  /-- The morphism lies over `O`. -/
  comm : hom ≫ π₂ = π₁
  /-- The morphism intertwines the chosen trivializations. -/
  section_comm : σ₁ ≫ hom = σ₂

/-- A `SplitHom` is an algebra map over `O` compatible with the chosen sections. -/
theorem SplitHom.spec {O'₁ O'₂ O : Sheaf J CommRingCat.{max u v}}
    {π₁ : O'₁ ⟶ O} {π₂ : O'₂ ⟶ O} {σ₁ : O ⟶ O'₁} {σ₂ : O ⟶ O'₂}
    (h : SplitHom π₁ π₂ σ₁ σ₂) : h.hom ≫ π₂ = π₁ ∧ σ₁ ≫ h.hom = σ₂ :=
  ⟨h.comm, h.section_comm⟩

/-- The identity map preserves a projection and its chosen section. -/
def SplitHom.id {O' O : Sheaf J CommRingCat.{max u v}}
    (π : O' ⟶ O) (σ : O ⟶ O') : SplitHom π π σ σ where
  hom := 𝟙 O'
  comm := Category.id_comp π
  section_comm := Category.comp_id σ

/-- Composition of maps preserving projections and chosen sections. -/
def SplitHom.comp {O₁ O₂ O₃ O : Sheaf J CommRingCat.{max u v}}
    {π₁ : O₁ ⟶ O} {π₂ : O₂ ⟶ O} {π₃ : O₃ ⟶ O}
    {σ₁ : O ⟶ O₁} {σ₂ : O ⟶ O₂} {σ₃ : O ⟶ O₃}
    (f : SplitHom π₁ π₂ σ₁ σ₂) (g : SplitHom π₂ π₃ σ₂ σ₃) :
    SplitHom π₁ π₃ σ₁ σ₃ where
  hom := f.hom ≫ g.hom
  comm := by rw [Category.assoc, g.comm, f.comm]
  section_comm := by rw [← Category.assoc, f.section_comm, g.section_comm]

/-- Trivialized first-order thickenings are factorizations of the identity whose projection
is locally surjective with square-zero kernel. Morphisms are covariant maps of ring sheaves
preserving both the section and the projection. Geometric morphisms reverse these ring maps. -/
abbrev Trivialized (O : Sheaf J CommRingCat.{max u v}) :=
  ObjectProperty.FullSubcategory
    ((fun d : Factorisation (𝟙 O) => IsFirstOrderThickening d.π) : ObjectProperty _)

variable {O : Sheaf J CommRingCat.{max u v}}

/-- A morphism of trivialized objects gives its explicit section-preserving ring map. -/
def Trivialized.toSplitHom {T S : Trivialized O} (f : T ⟶ S) :
    SplitHom T.obj.π S.obj.π T.obj.ι S.obj.ι where
  hom := f.hom.h
  comm := f.hom.h_π
  section_comm := f.hom.ι_h

/-- A section-preserving ring map defines a morphism of trivialized objects. -/
def Trivialized.ofSplitHom {T S : Trivialized O}
    (f : SplitHom T.obj.π S.obj.π T.obj.ι S.obj.ι) : T ⟶ S :=
  ObjectProperty.homMk { h := f.hom, ι_h := f.section_comm, h_π := f.comm }

end SheafOfModules.RingedSite.FirstOrderThickening
