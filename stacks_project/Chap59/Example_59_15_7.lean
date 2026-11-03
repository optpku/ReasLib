/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Fpqc
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

/- Example 59.15.7 (1): the presheaf `T/S ↦ Γ(T, Ω[T/S])` on `(Over S)ᵒᵖ`. -/

/- Example 59.15.7 (2): this presheaf is a sheaf for the Zariski topology. -/

/- Example 59.15.7 (3): the affine-line morphism over `Spec (ZMod p)` is induced by Frobenius. -/

/- Example 59.15.7 (3): the singleton Frobenius family is an fpqc covering. -/

/- Example 59.15.7 (4): restriction along Frobenius is the zero map on differentials. -/

/- Example 59.15.7 (4): the singleton Frobenius presieve does not satisfy the sheaf condition. -/

/- Example 59.15.7 (5): the presheaf is not a sheaf for the fpqc topology. -/

