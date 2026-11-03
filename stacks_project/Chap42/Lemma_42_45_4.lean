/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.ChernCharacter.Dual

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

/- Lemma 42.45.4: The degree-`i` Chern-character component of the dual of a finite
locally free module `E` is `(-1) ^ i` times the corresponding component of `E` in
`Aⁱ(X) ⊗[ℤ] ℚ`. -/

