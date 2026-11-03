/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowMotive.ChowGroup
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Correspondence

universe u

/- Definition 45.5.1: for a Chow motive `M = (X, p, m)` over `k`, the `i`th Chow
 group is `p (CH^(i + m)(X) ⊗ ℚ)` under the concrete rational Chow realization. -/

