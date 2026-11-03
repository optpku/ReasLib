/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidScheme.FiniteLocallyFree
public import stacks_project.Chap39.Lemma_39_13_4_Groupoid

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

/- Lemma 40.14.2: A groupoid scheme with finite source and target maps admits an invariant
open subscheme and an invariant closed thickening whose closure meets every orbit and whose
restricted source and target maps are finite locally free. -/

