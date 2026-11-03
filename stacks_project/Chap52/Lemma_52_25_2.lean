/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap52.«52_25_1_1»
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.ComparisonEulerCharacteristic
import StacksCheckRecall

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

/- Lemma 52.25.2: The closed-fiber cokernel length minus kernel length of a coherent
triple is independent of the admissible coherent extension and comparison maps. -/

