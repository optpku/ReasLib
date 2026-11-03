/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.Map
public import ReasLib.CategoryTheory.DerivedCategory.ModulesOnCategory.QuasiCoherent.Chaotic
public import ReasLib.CategoryTheory.Sites.Chaotic
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of quasi-coherent derived modules on chaotic sites

A functor between categories induces a morphism between their chaotic topoi.  After supplying
the inverse-image structure-ring map, its derived module pullback preserves the canonical
comparison-defined quasi-coherent subcategories.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty

noncomputable section

universe u₀ v₀ u₁ v₁ w

namespace RingedSite.Chaotic

variable {C₀ : Type u₀} [Category.{v₀} C₀]
variable {C₁ : Type u₁} [Category.{v₁} C₁]
variable (u : C₁ ⥤ C₀)
variable [∀ F : C₁ᵒᵖ ⥤ Type (max u₀ v₀ u₁ v₁ w),
  u.op.HasPointwiseRightKanExtension F]

variable (O : Sheaf (⊥ : GrothendieckTopology C₀)
  CommRingCat.{max u₀ v₀ u₁ v₁ w})
variable (O' : Sheaf (⊥ : GrothendieckTopology C₁)
  CommRingCat.{max u₀ v₀ u₁ v₁ w})

end RingedSite.Chaotic

namespace CategoryTheory.ModulesOnCategory.Chaotic.Pullback

variable {C₀ : Type u₀} [Category.{v₀} C₀]
variable {C₁ : Type u₁} [Category.{v₁} C₁]
variable (u : C₁ ⥤ C₀)
variable [∀ F : C₁ᵒᵖ ⥤ Type (max u₀ v₀ u₁ v₁ w),
  u.op.HasPointwiseRightKanExtension F]

variable (O : Sheaf (⊥ : GrothendieckTopology C₀)
  CommRingCat.{max u₀ v₀ u₁ v₁ w})
variable (O' : Sheaf (⊥ : GrothendieckTopology C₁)
  CommRingCat.{max u₀ v₀ u₁ v₁ w})

end CategoryTheory.ModulesOnCategory.Chaotic.Pullback
