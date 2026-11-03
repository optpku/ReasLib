/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.DerivedAnnihilator
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open DerivedCategory.Plus
open CategoryTheory.DerivedCategory.LocalizationAtPrime
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

open CohomologyIn

/- Proposition 51.13.2: for a bounded-below complex with coherent cohomology over a
Noetherian ring admitting a dualizing complex, one ideal supported in `T'` annihilates its
`T`-supported local cohomology through degree `s` if and only if every chain `p ⊆ q`, with
`p ∉ T'` and `q ∈ T`, satisfies
`s < depth_{A_p}(K_p) + dim((A/p)_q)`. -/

end CategoryTheory.ModuleCat.SupportedOn
