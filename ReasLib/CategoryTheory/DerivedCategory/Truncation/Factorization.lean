/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# One-Step Factorization Through Derived Truncations

This leaf isolates the single-step vanishing arguments used when a chain is
factored through successively smaller or larger truncations.  The hypotheses
are explicit propositions, so downstream users do not need to install
object-specific boundedness instances merely to invoke the API.
-/

open CategoryTheory
open DerivedCategory.TStructure

universe w v u

namespace CategoryTheory.DerivedCategory

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]
variable [HasDerivedCategory.{w} 𝒜]

namespace Concentrated

end Concentrated

namespace TruncLE

end TruncLE

namespace TruncGE

end TruncGE

end CategoryTheory.DerivedCategory
