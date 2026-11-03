/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.FlatPullback

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 42.20.2: Flat pullback along a morphism of relative dimension `r` sends
rationally equivalent degree-`k` cycles to rationally equivalent degree-`k + r` cycles. -/

