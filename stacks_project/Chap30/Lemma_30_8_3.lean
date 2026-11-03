/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.ProjectiveSpace.Relative.TwistCohomology
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 30.8.3

For projective `n`-space over a scheme, the higher direct images of the degree-`d` twisting
sheaf are the degree-`d` polynomial piece in the active degree-zero case, the internal dual of
the complementary piece in the active top-degree case, and zero outside these cases.
-/

