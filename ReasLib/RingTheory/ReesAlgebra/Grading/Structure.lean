/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.ReesAlgebra.Grading.Decomposition

/-!
# Structural Maps for a Graded Rees Algebra

This leaf supplies degree-one elements, functorial Rees-algebra maps, and the
degree-zero scalar algebra after the canonical grading has been constructed.
-/

@[expose] public section

noncomputable section

universe u

open Polynomial

namespace ReesAlgebra.Grading

section

variable {R : Type u} [CommRing R]
variable (I : Ideal R)

/-- The degree-one homogeneous element `a^(1) = a t` of `reesAlgebra I`. -/
@[stacks 052Q "degree-one Rees element"]
def degreeOne (a : I) : reesAlgebra I :=
  ⟨monomial 1 a.1,
    (reesAlgebra.monomial_mem).2
      (Eq.mp (congrArg (fun J : Ideal R => a.1 ∈ J) (pow_one I).symm) a.2)⟩

/-- The canonical ring homomorphism from `R` to the degree-zero Rees piece. -/
@[stacks 052Q "degree-zero Rees algebra map"]
noncomputable def zeroAlgebraMap : R →+* grade I 0 :=
  algebraMap R (grade I 0)

end

end ReesAlgebra.Grading
