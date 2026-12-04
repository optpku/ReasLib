/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ExteriorAlgebra.RestrictScalars
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.RestrictScalars
public import ReasLib.Algebra.Category.ModuleCat.Determinant

/-!
# Determinants and restriction of scalars

This module collects the determinant submodule and its inclusion into the
exterior algebra of a bundled module. It also re-exports the maps on exterior
algebras and on each exterior power induced by a module morphism into a
restriction of scalars.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Module.Determinant TensorProduct

noncomputable section

universe u

namespace ModuleCat.Determinant

variable {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
variable {M : ModuleCat.{u} R₁} {N : ModuleCat.{u} R₂}

end ModuleCat.Determinant

end
