/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.GlobalSections.DualObstruction
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Example 98.24.1. A universal finite-projective cohomology model computes the
obstruction functor by degree-one ordinary tensor homology and, after shifting
its scalar extension by `-1`, by degree-two derived tensor homology. -/

