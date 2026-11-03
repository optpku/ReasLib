/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.LocalCohomology
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.Scheme

universe u

/- Lemma 58.22.3
   In Situation 58.19.1, the restriction functor is fully faithful under the stated
   completeness, regularity, and finite local-cohomology hypotheses. -/

