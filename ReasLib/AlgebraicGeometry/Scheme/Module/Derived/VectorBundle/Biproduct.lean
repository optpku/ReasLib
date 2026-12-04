/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.VectorBundle
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts

/-!
# Single-degree vector bundles and binary biproducts

This module re-exports binary biproducts and the predicates for derived modules
represented by a finite locally free sheaf in a single degree. The predicates specify
either a constant fiber rank or a pointwise strict upper bound on the fiber rank.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.IsVectorBundleOfRankLTInDegree

end AlgebraicGeometry.Scheme.ModuleDerived.IsVectorBundleOfRankLTInDegree
