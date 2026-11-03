/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
import Mathlib.Tactic.CrossRefAttribute

/-!
# Immersions of the projective line

This leaf isolates the obstruction to immersing a projective line into an affine scheme from the
core construction of the projective line.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.ProjectiveLine

variable (k : Type u) [Field k]

end AlgebraicGeometry.ProjectiveLine
