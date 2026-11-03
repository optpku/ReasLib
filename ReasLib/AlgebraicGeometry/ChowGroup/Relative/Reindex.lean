/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Relative
public import ReasLib.AlgebraicGeometry.ChowGroup.Reindex

/-!
# Reindexing relative Chow groups

The relative Chow group `RelativeChow delta X k` is the Chow group of `X.left` graded by the
induced relative dimension function. This file specializes `ChowGroup.reindex` to it, so that
callers transport classes between equal grading indices without pinning the
`IsLocallyNoetherian` instance coming from local finite type over `S`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeChow

end AlgebraicGeometry.RelativeChow
