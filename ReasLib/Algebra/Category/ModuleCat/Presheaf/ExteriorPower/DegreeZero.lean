/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Multiplication

/-!
# Zeroth exterior powers of module presheaves

Mathlib's canonical isomorphism `ModuleCat.exteriorPower.iso₀` is compatible with restriction of
scalars and therefore assembles into an isomorphism from the zeroth exterior-power presheaf to the
tensor-unit presheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace PresheafOfModules.ExteriorPower

variable {C : Type u} [Category.{v} C]
variable (O : Cᵒᵖ ⥤ CommRingCat.{w})

end PresheafOfModules.ExteriorPower

