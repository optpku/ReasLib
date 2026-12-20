/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.CategoryTheory.Monoidal.Flat

/-!
# Flat presheaves of modules

This file specializes monoidal flatness to module presheaves and owns flat morphisms of
commutative-ring-valued presheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C]

/-- Flatness of a module presheaf, specialized from the monoidal-category owner.  Exactness of
`tensorRight ℱ` is the canonical field `CategoryTheory.MonoidalCategory.IsFlat.exact_tensor`. -/
@[stacks 03ER "presheaf modules"]
abbrev IsFlat {𝒪 : Cᵒᵖ ⥤ CommRingCat.{max u v}}
    (ℱ : PresheafOfModules (ringPresheaf 𝒪)) : Prop :=
  CategoryTheory.MonoidalCategory.IsFlat ℱ

/-- A morphism of commutative-ring-valued presheaves is flat when its target, restricted to a
module over the source, is flat. -/
def IsFlatHom {𝒪 𝒪' : Cᵒᵖ ⥤ CommRingCat.{max u v}} (α : 𝒪 ⟶ 𝒪') : Prop :=
  IsFlat ((PresheafOfModules.restrictScalars (presheafStructureMap α)).obj
    (PresheafOfModules.unit (ringPresheaf 𝒪')))

/-- Presheaf flatness of a ring morphism is flatness of the restricted target unit module. -/
theorem isFlatHom_iff {𝒪 𝒪' : Cᵒᵖ ⥤ CommRingCat.{max u v}} (α : 𝒪 ⟶ 𝒪') :
    IsFlatHom α ↔
      IsFlat ((PresheafOfModules.restrictScalars (presheafStructureMap α)).obj
        (PresheafOfModules.unit (ringPresheaf 𝒪'))) := Iff.rfl

end PresheafOfModules
