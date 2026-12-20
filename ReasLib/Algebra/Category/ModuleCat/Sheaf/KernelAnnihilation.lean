/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Module sheaves annihilated by the kernel of a structure map

For a structure map `φ : S ⟶ F_* R`, the kernel acts on an `S`-module sheaf sectionwise.
The predicate in this file is independent of any closed-immersion hypothesis and works for an
arbitrary continuous map of sites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v v₁ v₂ u₁ u₂

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
variable {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
variable [F.IsContinuous J K]

/-- An `S`-module sheaf is annihilated by the kernel of `φ : S ⟶ F_* R` when every local
scalar mapped to zero acts by zero. -/
@[stacks 08M3 "kernel-annihilation predicate"]
def IsAnnihilatedByKernel
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
    (M : SheafOfModules.{v} S) : Prop :=
  ∀ U : Cᵒᵖ, ∀ r : S.obj.obj U, ∀ m : M.val.obj U,
    φ.hom.app U r = 0 → r • m = 0

namespace IsAnnihilatedByKernel

end IsAnnihilatedByKernel

end SheafOfModules
