/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.AmpleCriterion
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

universe u

/- Lemma 30.3.3: let `X` be a quasi-compact scheme and let `L` be an invertible
`𝒪_X`-module. If every quasi-coherent ideal subobject `I` has a positive tensor twist
`I.toModule ⊗ RingedSpace.TensorPower.sheaf L n` with vanishing first cohomology, then `L` is
ample. -/

