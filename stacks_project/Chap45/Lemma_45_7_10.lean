/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.WeilCohomology.Classical.MotivicRealization

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open GradedObject.Monoidal

universe u v w y z

/- Lemma 45.7.10: a classical Weil cohomology theory over an algebraically closed
field with characteristic-zero coefficients determines a ℚ-linear strong monoidal
realization of Chow motives in graded `F`-modules, compatible with the Koszul symmetry
and recovering the theory on every represented smooth projective variety. -/

