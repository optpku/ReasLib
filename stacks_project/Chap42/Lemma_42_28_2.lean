/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.ChowGroup.FirstChern.Relative

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 42.28.2: The operation `firstChernClassCap` descends to Chow groups;
in input degree `k + 1`, it gives the map `CH_{k + 1}(X) → CH_k(X)`. -/

