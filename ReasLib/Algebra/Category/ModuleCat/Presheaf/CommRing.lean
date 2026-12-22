/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import ReasLib.Algebra.Category.Ring.Sheaf
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Modules over commutative-ring-valued presheaves

This leaf supplies the compatibility-level scalar-ring views used by module
presheaves. The underlying conversion itself is owned by
`CategoryTheory.Presheaf.ringPresheafOfComm`.
-/

@[expose] public section

open CategoryTheory

universe u v w z

/-- The underlying `RingCat`-valued presheaf of a commutative-ring-valued presheaf.

This is the concise module-presheaf spelling of
`CategoryTheory.Presheaf.ringPresheafOfComm`. -/
@[stacks 03CU "underlying ring presheaf"]
abbrev ringPresheaf {C : Type u} [Category.{v} C]
    (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}) : Cᵒᵖ ⥤ RingCat.{w} :=
  CategoryTheory.Presheaf.ringPresheafOfComm 𝒪

namespace PresheafOfModules

/-- The morphism of underlying ring presheaves induced by a morphism of commutative-ring
presheaves. -/
@[stacks 03CU "underlying ring-presheaf map"]
abbrev presheafStructureMap {C : Type u} [Category.{v} C]
    {𝒪 𝒪' : Cᵒᵖ ⥤ CommRingCat.{w}} (α : 𝒪 ⟶ 𝒪') :
    ringPresheaf 𝒪 ⟶ ringPresheaf 𝒪' :=
  CategoryTheory.Presheaf.ringPresheafOfCommMap α

/-- Restrict module presheaves along a morphism of commutative-ring presheaves. -/
@[stacks 0FKM "restriction along a morphism of commutative-ring presheaves"]
noncomputable abbrev restrictAlongCommRing {C : Type u} [Category.{v} C]
    {R S : Cᵒᵖ ⥤ CommRingCat.{w}} (φ : R ⟶ S) :=
  PresheafOfModules.restrictScalars (presheafStructureMap φ)

section Sections

variable {C : Type u} [Category.{v} C] (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})

/-- Sections of a module presheaf over the commutative ring of sections at an object. -/
noncomputable abbrev sectionObj (F : PresheafOfModules.{z} (ringPresheaf 𝒪)) (U : Cᵒᵖ) :
    ModuleCat (𝒪.obj U) :=
  F.obj U

/-- Restriction of sections, with the target viewed over the source ring. -/
noncomputable abbrev sectionRestriction (F : PresheafOfModules.{z} (ringPresheaf 𝒪))
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    sectionObj 𝒪 F U ⟶
      (ModuleCat.restrictScalars (𝒪.map i).hom).obj (sectionObj 𝒪 F V) :=
  F.map i

end Sections

end PresheafOfModules


