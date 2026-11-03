/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.ProjectiveSpace.TwistCohomology
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.Limits

universe u

/-
30.8.1.1 (1): degree-zero cohomology of `𝒪(d)` on standard projective `n`-space is the
degree-`d` homogeneous piece of the polynomial ring.
-/

/-
30.8.1.1 (2): cohomology of `𝒪(d)` on standard projective `n`-space vanishes outside degrees
zero and `n`.
-/

/-
30.8.1.1 (3): degree-`n` cohomology of `𝒪(d)` on standard projective `n`-space is the linear
dual of the homogeneous piece in degree `-n - 1 - d`.
-/

