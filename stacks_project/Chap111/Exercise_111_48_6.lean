/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.SerreDuality

@[expose] public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

/- Exercise 111.48.6
For finite locally free modules on projective space over a field, cup product followed by
trace gives a perfect pairing in complementary degrees. Ext from the tensor unit represents
cohomology; the preceding rank-one assertion supplies the basis-free identification of the
top cohomology of the dualizing twist with k.
-/

