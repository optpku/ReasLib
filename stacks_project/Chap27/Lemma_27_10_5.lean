/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.RatioOpenSections
import StacksCheckRecall

@[expose] public section

open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 27.10.5: for positive integers `d` and `n` and a homogeneous element `f` of degree
`n * d`, the canonical section of the corresponding twist on the ratio open `W_d` is nonzero
exactly over `D₊(f) ∩ W_d`. -/

