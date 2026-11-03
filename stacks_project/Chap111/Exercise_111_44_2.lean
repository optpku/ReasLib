/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Cohomology.CycleOfCurves
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Exercise 111.44.2: over an algebraically closed field `k`, a projective
1-dimensional `k`-scheme `X` containing a cycle of curves has `H¹(X, 𝒪_X)`
nonzero. -/

