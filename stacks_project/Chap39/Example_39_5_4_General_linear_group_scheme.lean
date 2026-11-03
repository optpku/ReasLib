/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.AlgebraicGeometry.Limits
import StacksCheckRecall
import ReasLib.AlgebraicGeometry.GeneralLinear.GroupScheme

universe u

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry CategoryTheory.MonObj TensorProduct

section

variable (n : ℕ)

/- Example 39.5.4 (General linear group scheme) (1): the integral general linear group scheme has
the determinant-localized coordinate-ring spectrum as its underlying scheme. -/

end

section

variable (n : ℕ)
variable (T : Over (Spec (CommRingCat.of (ULift.{u} ℤ))))

/- Example 39.5.4 (General linear group scheme) (2): its points over a scheme over
`Spec (CommRingCat.of (ULift ℤ))` are multiplicatively equivalent to invertible matrices over
global sections. -/

end

section

variable (n : ℕ)

/- Example 39.5.4 (General linear group scheme) (3): multiplication on the general linear group
scheme is dual to the comultiplication on the determinant-localized coordinate ring. -/

/- Companion coordinate formula for the comultiplication in part (3). -/

end

section

variable (S : Scheme.{u}) (n : ℕ)

/- Example 39.5.4 (General linear group scheme) (4): pullback to any scheme `S` remains a group
scheme whose points are invertible matrices over global sections. -/

end
