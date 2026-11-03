/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.Algebra.Homology.DerivedCategory.TensorProduct
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import ReasLib.CategoryTheory.DerivedCategory.Bounded
import ReasLib.Algebra.Homology.ChainComplex.IdealPowerResolution
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived tensor products with ideal-power torsion

This file owns the nonpositive cohomological bounds and zero-object criteria obtained by
tensoring with ideal-power torsion modules and bounded derived objects.

@stack 0H82
@stack 0G1T
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open scoped DerivedTensorProduct

universe u

namespace CategoryTheory.DerivedCategory.TensorProduct.IdealPowerTorsion

section

variable {R : Type u} [CommRing R] (I : Ideal R)

local notation "DMod" => _root_.DerivedCategory (ModuleCat R)
local notation "H" => _root_.DerivedCategory.homologyFunctor (ModuleCat R)
local notation "RmodI" => ModuleCat.single0Functor.obj (ModuleCat.of R (R ⧸ I))

-- Proof strategy: induct on the positive exponent using the short exact filtration of
-- `R ⧸ I ^ n` whose successive quotients are modules over `R ⧸ I`, and use triangulated
-- closure of `IsLE 0`.

-- Proof strategy: resolve `N` by direct sums of positive ideal-power quotients via
-- `ChainComplex.IdealPowerResolution.exists_resolution`, apply `quotient_isLE_zero`
-- termwise, and pass the bound through the derived realization.

-- Proof strategy: truncate the bounded object and induct along its finite Postnikov tower;
-- apply `module_isLE_zero` to every nonpositive cohomology object.

-- Proof strategy: apply `bounded_isLE_zero_of_nonpositive`, restricting `hMtors` to
-- nonpositive degrees.

-- Proof strategy: repeat the ideal-power filtration used by `quotient_isLE_zero`; tensoring
-- each successive `R ⧸ I`-module quotient is zero, so every extension is zero.

-- Proof strategy: use the ideal-power quotient resolution of `N`, apply `quotient_isZero`
-- to every term, and identify the derived tensor of the resulting acyclic model.

-- Proof strategy: induct over the finite cohomological amplitude of `M`; each Postnikov
-- layer is zero after tensoring by `module_isZero`.

end

end CategoryTheory.DerivedCategory.TensorProduct.IdealPowerTorsion
