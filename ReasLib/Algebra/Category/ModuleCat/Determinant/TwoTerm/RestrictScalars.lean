/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Determinant.RestrictScalars
public import ReasLib.Algebra.Category.ModuleCat.Determinant.TwoTerm

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Module.Determinant TensorProduct

noncomputable section

universe u

namespace ModuleCat.TwoTermDeterminant

variable {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
variable {N₁ M₁ : ModuleCat.{u} R₁} {N₂ M₂ : ModuleCat.{u} R₂}

end ModuleCat.TwoTermDeterminant

end
