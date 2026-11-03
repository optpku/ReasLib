/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.FlatStratification

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

/- Lemma 37.54.2: a finite-presentation morphism between quasi-compact, quasi-separated schemes
admits a finite descending chain of finite-type closed subschemes, beginning with a thickening and
ending in the empty subscheme, over whose successive locally closed strata the morphism is flat. -/

