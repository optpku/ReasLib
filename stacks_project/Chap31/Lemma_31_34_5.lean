/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Blowup.Separation
import StacksCheckRecall

open CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 31.34.5: if `X` is quasi-compact and quasi-separated and `U, V ⊆ X` are disjoint
quasi-compact open subschemes, then an admissible blowup separates their inverse images into a
disjoint two-open cover of its source. -/

