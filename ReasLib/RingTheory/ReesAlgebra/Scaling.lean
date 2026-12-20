/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.ReesAlgebra.Grading.Structure

/-!
# Principal Scaling of Rees Algebras

This leaf packages the functorial map obtained by replacing the Rees variable
`t` with `f * t`.  It is independent of any homogeneous localization or
affine blowup chart.

@stack 0BBI
-/

@[expose] public section

noncomputable section

universe u

open Polynomial

namespace ReesAlgebra.Scaling

section

variable {R : Type u} [CommRing R]

/-- The principal scaling `fI = (f) * I` of an ideal `I`. -/
@[stacks 0BBI "principal scaling of an ideal"]
def ideal (I : Ideal R) (f : R) : Ideal R :=
  Ideal.span ({f} : Set R) * I

end

end ReesAlgebra.Scaling
