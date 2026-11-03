/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.FirstChern.Divisor

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Definition 42.24.1: the Chow class of the divisor of any nonzero meromorphic section of
an invertible module is the first Chern class capped with the fundamental cycle. -/

