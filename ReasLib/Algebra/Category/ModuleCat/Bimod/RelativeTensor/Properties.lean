/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.Algebra.Category.ModuleCat.Bimod.RelativeTensor.ModuleFunctor
public import ReasLib.Algebra.Category.ModuleCat.Bimod.RelativeTensor.Adjunction

/-!
# Relative tensor products and preservation properties

This module re-exports the relative tensor and tensor–Hom constructions for
ordinary modules. For an `(A, B)`-bimodule `K`, the relative tensor product over
`A` pairs a right `A`-module `M` with `K` to produce a right `B`-module.

The public imports also provide Mathlib's results on preservation of colimits by
left adjoints and its definitions of left exact, right exact, and exact functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.Algebra

universe u v

namespace Module.Bimodule.RelativeTensor.tensorModuleFunctor

variable {R A B : Type u} (K : Type u)
variable [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable [AddCommGroup K] [Module R K] [Module A K] [Module Bᵐᵒᵖ K]
variable [IsScalarTower R A K] [IsScalarTower R Bᵐᵒᵖ K]
variable [SMulCommClass A Bᵐᵒᵖ K]

end Module.Bimodule.RelativeTensor.tensorModuleFunctor
