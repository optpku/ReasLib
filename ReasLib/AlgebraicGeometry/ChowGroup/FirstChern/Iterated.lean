/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.FirstChern.Relative
public import ReasLib.AlgebraicGeometry.ChowGroup.Reindex

/-!
# Iterated first-Chern cap products

This module defines the successive first-Chern cap product associated to a
finite family of invertible modules, `CH_{k+d} → CH_k`, and records its basic
computation laws. The degree-zero operation `CH_d → CH_0` is its `k = 0`
specialization.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

end AlgebraicGeometry.ChowGroup
