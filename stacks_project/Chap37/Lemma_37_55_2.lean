/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.SmoothStratification

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 37.55.2: a finite-presentation morphism between quasi-compact, quasi-separated schemes
admits a finite filtration by finite-type closed subschemes, beginning with a thickening and ending
in the empty subscheme, such that each successive stratum has a surjective finite locally free cover
over which the pulled-back source has a finite filtration with smooth successive strata. -/

