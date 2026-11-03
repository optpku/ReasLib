/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.RatioOpen
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 27.10.4: for a positive degree, the union of the opens `D₊(f * g)` for homogeneous
elements whose degrees differ by that degree is the greatest open on which the corresponding
canonical twists are invertible and their multiplication maps are isomorphisms. -/

/- On the same ratio open, the canonical comparison between a graded module's associated sheaf
tensored with a twist and the associated sheaf of the shifted grading is an isomorphism at every
multiple of the positive degree. -/

