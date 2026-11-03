/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Determinant
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.Prod
import Mathlib.Tactic.CrossRefAttribute

/-!
# Determinants of binary products in `ModuleCat`

This file bundles the explicit determinant product map for arbitrary module objects.  Its data is
the ambient exterior direct-sum map lifted through the determinant submodule; finite projectivity
is required only to assert that the resulting morphism is an isomorphism.
@stack 0FJB
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct Module.Determinant

universe u v w

namespace ModuleCat.Determinant

variable (R : Type u) [CommRing R]

end ModuleCat.Determinant
