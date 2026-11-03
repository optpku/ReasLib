/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StrictTransform.Flat
import StacksCheckRecall

/-!
# Lemma 71.18.4

Pointwise flatness over the center makes the strict transform of an algebraic
space (resp. a quasi-coherent module) coincide with the ambient base change
(resp. the pullback), via invertibility of the canonical closed immersion
(resp. quotient).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 71.18.4 (1): flatness over the center identifies the strict transform
with the ambient base change through its canonical inclusion. -/

/- Lemma 71.18.4 (2): relative flatness over the center identifies the module
strict transform with the pullback through its canonical quotient. -/

