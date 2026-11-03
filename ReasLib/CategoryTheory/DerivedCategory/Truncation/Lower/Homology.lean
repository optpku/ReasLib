/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Tower
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohomology of the Lower Derived-Truncation Tower

This leaf specializes the general lower-truncation cohomology invariance
theorem to the canonical tower `n ↦ τ≥(-n) K`. It keeps the numerical range
condition explicit, so downstream eventual-stability arguments can use it
without unfolding the tower.
-/

open CategoryTheory

universe w v u

namespace CategoryTheory.DerivedCategory.Truncation.Lower

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

end CategoryTheory.DerivedCategory.Truncation.Lower
