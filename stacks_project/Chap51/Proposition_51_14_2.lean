/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.DerivedFinitenessCriterion
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.ModuleCat.SupportedOn
open DerivedCategory.Plus.CohomologyIn
open CategoryTheory.DerivedCategory.LocalizationAtPrime
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

/- Proposition 51.14.2: for a Noetherian ring with a dualizing complex, a
specialization-stable subset `T` of the spectrum, an integer `s`, and a bounded-below
coherent derived complex `K`, supported cohomology is finite through degree `s` exactly
when every chain `p ⊆ q`, with `p ∉ T` and `q ∈ T`, satisfies
`s < depth_{A_p}(K_p) + dim((A/p)_q)`. -/

