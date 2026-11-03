/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Thickening.Torsion
import StacksCheckRecall

@[expose] public section

open CategoryTheory AddSubgroup
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.IsThickening

variable {X X' : Scheme.{u}} (i : X ⟶ X') [IsThickening i]

/- Lemma 37.4.2: if `n` is invertible in `Γ(X, ⊤)`, pullback along a thickening
bijects the `n`-torsion subgroups of the Picard groups of `X'` and `X`. -/

end AlgebraicGeometry.IsThickening
