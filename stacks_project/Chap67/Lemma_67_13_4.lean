/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.ClosedImmersion
import StacksCheckRecall

/-!
# Closed immersions of algebraic spaces are separated

A closed immersion of algebraic spaces over a scheme `S` is separated.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Lemma 67.13.4: A closed immersion of algebraic spaces is separated. -/

