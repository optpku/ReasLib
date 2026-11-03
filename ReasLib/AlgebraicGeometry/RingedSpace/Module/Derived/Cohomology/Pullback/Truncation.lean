/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Homology
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-! # Cohomology and arbitrary derived pullback

The comparison in degree `n` uses the upper edge of `τ≤n E` and the actual
truncation inclusion `τ≤n E ⟶ E`. It requires neither a bound on `E` nor flatness
of the morphism. Its upper-bounded specialization is the existing edge map.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology

end AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology
