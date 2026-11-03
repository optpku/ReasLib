/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Enveloping
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Opposite

/-!
# Differential Graded Bimodules

Differential graded `(A, B)`-bimodules are modeled canonically as right modules over the
enveloping DGA `A.opposite ⊗[R] B`.  Restriction along the two factor maps recovers the right
`B`-module and the Koszul-twisted left `A`-module without duplicating module or morphism laws.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory

variable {R : Type u} [CommRing R]

namespace DifferentialGradedBimodule

variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

namespace Hom

end Hom

end DifferentialGradedBimodule
