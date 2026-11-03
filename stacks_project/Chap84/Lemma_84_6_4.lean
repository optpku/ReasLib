/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.EtaleComparison
import StacksCheckRecall

/-!
# Lemma 84.6.4

The printed formula for `a_Y` has an `X` subscript typo; the well-typed
composite uses `π_Y ∘ ε_Y` on the `Y` side.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Fppf
open scoped MorphismOfTopoiIn

universe u

/- Lemma 84.6.4 (1): the big fppf and big étale morphisms commute with
identity-induced comparison. -/

/- Lemma 84.6.4 (2): the big fppf and small étale morphisms commute with
the comparisons `a_X = π_X ∘ ε_X` and `a_Y = π_Y ∘ ε_Y`. -/

