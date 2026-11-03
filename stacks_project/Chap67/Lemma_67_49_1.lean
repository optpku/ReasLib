/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteComponents

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 67.49.1: The four étale-atlas characterizations of finiteness of irreducible
components on quasi-compact opens of an algebraic space are equivalent. -/

/- For a representable algebraic space, the property is exactly finiteness of irreducible
components on every quasi-compact open of the representing scheme. -/

