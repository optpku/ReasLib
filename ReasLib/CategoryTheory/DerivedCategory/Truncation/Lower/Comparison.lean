/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Homology.Conservative
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Tower.Cone
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived-Limit Comparisons for the Lower Truncation Tower

The data-bearing `Comparison` is a direct specialization of the neutral
`HomotopyLimit.Comparison` structure. Its proposition-valued companion
`Comparison.Exists` is the appropriate interface when downstream code
only needs the existence of compatible derived-limit data. Neither public
surface expands a chosen product presentation.
-/

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.DerivedCategory.Truncation.Lower

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

namespace Comparison.Exists

end Comparison.Exists

end CategoryTheory.DerivedCategory.Truncation.Lower
