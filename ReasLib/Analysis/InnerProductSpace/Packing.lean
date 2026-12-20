/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuanhe Zhang, Jason D. Lee, Fanghui Liu

Uses the Euclidean volume argument of Yuanhe Zhang, Jason D. Lee and Fanghui Liu,
SLT/CoveringNumber.lean, commit d0f506f0a695018265dccb33bcb05e2f5ca1c876.
-/
module

public import ReasLib.Analysis.InnerProductSpace.Euclidean.Packing

@[expose] public section

/-!
# Packing and internal covers in finite-dimensional real inner-product spaces

The Haar packing theorem applies in every finite-dimensional real normed space.
This file preserves the inner-product-space names for existing applications.

For **any** subset of a closed ball, the cover constructed here has centers in
that subset. Neither closedness nor finiteness of the subset is assumed. The
cardinal bound is `(1 + 2 * R / ε) ^ finrank ℝ E`, with the original radius and
constant. Strictly separated packing centers yield a net by **closed** balls.

-/

open Set Metric
open scoped NNReal ENNReal

namespace InnerProductSpace

alias finset_card_le_of_isSeparated := Metric.finset_card_le_of_isSeparated_closedBall

alias exists_finset_isCover_card_le :=
  Metric.exists_finset_isCover_card_le_of_subset_closedBall

alias exists_finset_cover_card_le :=
  Metric.exists_finset_cover_card_le_of_subset_closedBall

alias coveringNumber_toNat_le :=
  Metric.coveringNumber_toNat_le_of_subset_closedBall

alias coveringNumber_ne_top_of_subset_closedBall :=
  Metric.coveringNumber_ne_top_of_subset_closedBall

alias exists_finset_cover_card_le_one_of_finrank_eq_zero :=
  Metric.exists_finset_cover_card_le_one_of_finrank_eq_zero

end InnerProductSpace

end
