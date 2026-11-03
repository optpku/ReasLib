/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.Cohomology.Dimension
import StacksCheckRecall

/-!
# Lemma 48.34.1
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 48.34.1: if cohomology of a coherent module on a variety is nonzero
in degree `d`, then `d` is at most the dimension, and equality forces properness. -/

