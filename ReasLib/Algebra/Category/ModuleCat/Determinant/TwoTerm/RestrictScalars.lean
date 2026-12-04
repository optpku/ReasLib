/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Determinant.RestrictScalars
public import ReasLib.Algebra.Category.ModuleCat.Determinant.TwoTerm

/-!
# Two-term determinants and restriction of scalars

This module brings together the determinant and canonical-element constructions
for cochain complexes, the construction of two-term complexes from module
morphisms, and the projection from a module determinant to an exterior power.
It also re-exports the maps on exterior algebras and exterior powers associated
to restriction of scalars.
-/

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
