/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.ProperBirational
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 53.18.4 (1): If `X` is proper over a field `k` and has dimension at most one,
then a proper birational morphism `f : X' ⟶ X` satisfies the stated structure-sheaf
cohomology inequality. -/

/- Lemma 53.18.4 (2): Under the hypotheses of (1), if `X` is reduced, the map
on global functions induced by `f` is surjective, and equality holds, then `f`
is an isomorphism. -/

