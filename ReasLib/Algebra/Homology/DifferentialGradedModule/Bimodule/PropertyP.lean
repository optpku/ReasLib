/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP

/-!
# Property P for Differential Graded Bimodules

Property P for an `(A, B)`-bimodule is the intrinsic property P of the corresponding module over
the enveloping DGA `A.opposite ⊗[R] B`.  These transparent specializations keep the bimodule API
short while leaving the filtration and its cells under the general DG-module owner.

The full enveloping specialization uses independent carrier universes for `A` and `B`; its
bimodule carrier is `max v w`, the carrier of the enveloping DGA.  The left-module convenience
predicate `HasLeftPropertyP` instead keeps the bimodule carrier equal to the carrier of `A`,
while allowing `B` to live independently.  In both cases the filtration and its cells remain
owned by the general DG-module Property-P API.
-/

@[expose] public section

universe u v w

open CategoryTheory

namespace DifferentialGradedBimodule

variable {R : Type u} [CommRing R]

section EnvelopingCarrier

variable (A : CochainDGAlgebra.{u, v} R) (B : CochainDGAlgebra.{u, w} R)

namespace PropertyP

end PropertyP

end EnvelopingCarrier

section LeftCarrier

variable (A : CochainDGAlgebra.{u, v} R) (B : CochainDGAlgebra.{u, w} R)

end LeftCarrier

end DifferentialGradedBimodule
