/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.ReesAlgebra.Grading.Structure

/-!
# Degree-zero component of a Rees algebra

The degree-zero homogeneous component of a Rees algebra is canonically
isomorphic to its coefficient ring.
-/

@[expose] public section

noncomputable section

universe u

namespace ReesAlgebra.Grading

variable {A : Type u} [CommRing A]

/-- The coefficient of degree zero in a homogeneous Rees element. -/
def degreeZeroCoeff (I : Ideal A) (x : grade I 0) : A :=
  (x : reesAlgebra I).1.coeff 0

end ReesAlgebra.Grading
