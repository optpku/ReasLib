/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Annihilator
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped ENat

universe u

/- Proposition 51.10.1 (0EFC): for a finite module over a Noetherian ring admitting a
dualizing complex, a single ideal supported in `T'` annihilates its local cohomology
with support in `T` through degree `s` exactly when the corresponding localized
depth-plus-dimension inequality holds along every chain `p ⊆ q` with `p ∉ T'` and
`q ∈ T`. -/

