/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Injective
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# The Mathlib Injective-Object Model

Mathlib models complexes of injectives as complexes in
`CategoryTheory.InjectiveObject`.  This leaf compares that canonical model
with the source-faithful full subcategory
`HomotopyCategory.Plus.Injective` of `K⁺(𝒜)`.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty

universe v u

namespace CategoryTheory.HomotopyCategory.Plus.Injective

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]

end CategoryTheory.HomotopyCategory.Plus.Injective
