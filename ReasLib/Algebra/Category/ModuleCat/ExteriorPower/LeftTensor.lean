/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.RestrictScalars
public import ReasLib.LinearAlgebra.ExteriorPower.LeftTensor

/-!
# Left tensor maps for exterior powers in `ModuleCat`

This file bundles the canonical map `M ⊗ Λ^n(N) ⟶ Λ^(n + 1)(N)` and its compatibility with
functorial exterior-power maps.  It is the categorical bridge from linear algebra to presheaves
and sheaves of modules.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u

namespace ModuleCat.exteriorPower

variable {R : Type u} [CommRing R]

/-- The canonical morphism `M ⊗ Λ^n(N) ⟶ Λ^(n + 1)(N)` induced by `f : M ⟶ N`. -/
noncomputable def leftTensorMap {M N : ModuleCat R} (f : M ⟶ N) (n : ℕ) :
    tensorObj M (N.exteriorPower n) ⟶ N.exteriorPower (n + 1) :=
  ModuleCat.ofHom (_root_.exteriorPower.leftTensorMap n f.hom)

end ModuleCat.exteriorPower
