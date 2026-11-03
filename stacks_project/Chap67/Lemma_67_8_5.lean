/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
import StacksCheckRecall

/-!
# Composition of quasi-compact morphisms of algebraic spaces

The composition of a pair of quasi-compact morphisms of algebraic spaces is
quasi-compact.
-/

@[expose] public section

open CategoryTheory

universe u

/- Lemma 67.8.5: The composition of a pair of quasi-compact morphisms of algebraic spaces
is quasi-compact. -/

