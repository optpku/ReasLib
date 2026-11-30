/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SameSiteTensorExtension
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

/-!
# Tensor comparison for sectionwise extension of scalars

The comparison on every section is the usual base-change tensor isomorphism.
Both directions use Mathlib's explicit scalar-extension maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe c v w

namespace PresheafOfModules.SameSiteTensorExtension

variable {C : Type c} [Category.{v} C]
variable {R S : Cᵒᵖ ⥤ CommRingCat.{w}} (α : R ⟶ S)

local instance sourceMonoidal :
    MonoidalCategory (PresheafOfModules.{w} (R ⋙ forget₂ CommRingCat RingCat)) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := R)

local instance targetMonoidal :
    MonoidalCategory (PresheafOfModules.{w} (S ⋙ forget₂ CommRingCat RingCat)) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := S)

end PresheafOfModules.SameSiteTensorExtension
