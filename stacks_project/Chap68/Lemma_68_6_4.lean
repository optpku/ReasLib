/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Approximation
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 68.6.4: A quasi-compact reasonable algebraic space admits a filtered qcqs
étale-surjective approximation, also on sections over quasi-compact schemes, with a
local-isomorphism approximation by schemes when the target is a scheme. -/

