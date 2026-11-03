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

/- Lemma 30.8.1
For a commutative ring `R`, the cohomology of the degree-`d` twisting sheaf on standard
projective `n`-space is the degree-`d` polynomial piece in degree zero when `d ≥ 0`, the
inverse-monomial (top-dual) piece in degree `n` when `d < 0`, and zero in all other cases,
as `R`-modules.
-/

