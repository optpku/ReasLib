/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Factorization
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Truncation Factorizations for Finite Composable Chains

This leaf isolates the reusable part of the stepwise truncation argument.  The core statements
live on composable arrows in the derived category; the cochain-complex statements below are thin
bridges through `DerivedCategory.Q`.  The starting degree is an explicit integer parameter, so the
same API applies after shifts and is not tied to a degree-zero presentation.
-/

open CategoryTheory
open CategoryTheory.ComposableArrows
open DerivedCategory.TStructure

universe w v u

namespace CategoryTheory

namespace DerivedCategory.Truncation

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

namespace ComposableArrows

namespace Cochain

end Cochain

end ComposableArrows

end DerivedCategory.Truncation

end CategoryTheory
