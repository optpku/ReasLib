/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.ProjectiveSpace.Beilinson.Generator

open CategoryTheory.Limits

universe u

/- 36.20.0.1: on standard projective `n`-space over `R`, the object `P` is
`∐ fun i : Fin (n + 1) ↦ twistingSheaf R n (-(i : ℤ))`. -/

