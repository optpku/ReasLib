/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import ReasLib.AlgebraicGeometry.ChowGroup.Total

/-!
# Total Chow groups and rational coefficients

This module re-exports total relative Chow groups, which collect Chow groups
in all integer degrees, and the tensor product API used to extend
coefficients from the integers to the rationals.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum TensorProduct Topology

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

end AlgebraicGeometry.ChowGroup
