/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.Equalizers
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import ReasLib.CategoryTheory.Filtration.Biproduct
public import ReasLib.CategoryTheory.Filtration.ZeroObject
public import ReasLib.CategoryTheory.Filtration.Strict.Pullback
public import ReasLib.CategoryTheory.Filtration.Strict.Pushout
public import ReasLib.CategoryTheory.Filtration.KernelCokernel.Universal
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Preabelian Structure on Filtered Objects

Filtered objects in an abelian category form a preadditive category with zero object,
biproducts, kernels, and cokernels.  This module bundles the pairwise pullback and pushout
constructions as global instances, so standard Mathlib limit APIs work without local instance
reconstruction.
-/

@[expose] public section

open CategoryTheory Limits

universe v u

namespace CategoryTheory.DecreasingFilteredObject

variable {C : Type u} [Category.{v} C]

end CategoryTheory.DecreasingFilteredObject
