/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap52.Lemma_52_25_1
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.ComparisonEulerCharacteristic
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

/- 52.25.1.1: An admissible coherent comparison computes the Euler value as the
closed-fiber cokernel length minus the closed-fiber kernel length over `A`. -/

