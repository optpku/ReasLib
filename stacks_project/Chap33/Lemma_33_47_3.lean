/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LinearSystem.Bertini
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry TensorProduct

noncomputable section

/- Lemma 33.47.3: if a generating linear system on a scheme smooth over a field induces an
immersion into projective space, then its general scalar-extended divisor is smooth over the
extension field. -/

