/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Cutoff.SumProduct

/-!
# Mixed bivariant products with cutoffs

This module re-exports the sum-cutoff product module and, through it, the
modules for cutoff completion and bivariant vanishing. With input cutoffs
`p` and `q`, the output cutoff is `p + q`. Below that cutoff the product
uses ambient images, while at or above it the mixed pairings use at least
one relative input.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Cutoff

end AlgebraicGeometry.BivariantClass.Cutoff

