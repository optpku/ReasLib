/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Ample.ProjectiveSpace
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 29.39.7: For a finite-type morphism, an invertible module is relatively ample if and
only if, locally on the base, a positive tensor power is pulled back from the tautological module
along an immersion into a finite relative projective space. -/

