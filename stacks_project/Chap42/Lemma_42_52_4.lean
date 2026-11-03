/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.Mixed.Triangulated
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated
open AlgebraicGeometry

universe u

/- Lemma 42.52.4. The full mixed localized Chern series is multiplicative
for a distinguished perfect triangle under the two off-center rank bounds
and any of the four connecting-map finiteness alternatives. -/

