/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.WeightedDoubleCover
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/-!
# Example 29.38.5

The reusable owner constructs a finite weighted double cover of the projective line, its
canonical twists, and the obstruction to relative very ampleness in degrees below the weight of
the square-root generator.
-/

/- Example 29.38.5: for the weighted double cover with square-root generator of positive degree
`d`, relative very ampleness of the canonical twist of index `n` implies `d ≤ n`. -/

