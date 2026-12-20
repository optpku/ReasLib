/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower
public import ReasLib.LinearAlgebra.TensorPower.Symmetric.RestrictScalars

/-!
# Symmetric powers and restriction of scalars

This file bundles the symmetric-power map induced by a morphism whose target is a module over a
different commutative ring.  Scalar restriction is part of the target object, avoiding competing
ambient module instances at presheaf restriction maps.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace ModuleCat.symmetricPower

variable {R S T : Type u}
variable [CommRing R] [CommRing S] [CommRing T]

/-- The underlying function of the symmetric-power map along a scalar restriction. -/
noncomputable def mapRestrictScalarsFun (φ : R →+* S)
    {M : ModuleCat R} {N : ModuleCat S}
    (f : M ⟶ (ModuleCat.restrictScalars φ).obj N) (n : ℕ) :
    M.symmetricPower n → N.symmetricPower n :=
  @SymmetricPower.restrictScalarsMap R S _ _ φ.toAlgebra M _ _ N _ _
    (Module.compHom N φ) (@IsScalarTower.of_compHom R S N _ _ φ.toAlgebra _)
    (SymmetricPower.UFin n) f.hom

end ModuleCat.symmetricPower
