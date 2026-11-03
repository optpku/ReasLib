/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Concentrated.Basic
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# The Canonical Heart of a Derived Category

The canonical `t`-structure on `DerivedCategory 𝒜` has heart `𝒜`, embedded by
the degree-zero `singleFunctor`.  The essential-image equality is the only
proof debt in the instance; its functor, fullness, faithfulness, and additive
structure are the canonical Mathlib data.
-/

open CategoryTheory
open DerivedCategory.TStructure

universe w v u

noncomputable section

namespace CategoryTheory.DerivedCategory

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

end CategoryTheory.DerivedCategory

end
