/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Theory
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Background for rational Chow cohomology

This module re-exports Chow Chern class theory and tensor products of modules.
Tensoring the integral graded groups with the rationals gives the coefficient
groups for rational Chow cohomology.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.ChowCohomology.Nonnegative

end AlgebraicGeometry.ChowCohomology.Nonnegative
