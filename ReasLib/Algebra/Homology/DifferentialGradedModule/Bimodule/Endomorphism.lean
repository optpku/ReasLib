/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Endomorphism
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule
public import ReasLib.Algebra.Homology.DifferentialGradedModule.DifferentialGraded

/-!
# Bimodule Actions and Endomorphism DGAs

A compatible left action on a fixed right differential graded module is represented intrinsically
by a DGA map into its endomorphism DGA in the differential graded category of right modules.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory
open DifferentialGradedCategory
open ComplexShape HomologicalComplex
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {B : CochainDGAlgebra.{u, w} R}

end DifferentialGradedModule

namespace DifferentialGradedBimodule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

namespace LeftAction

/- The tensor lift and `mapBifunctorDesc` below place the underlying right module in the
enveloping carrier universe `max w x`; the carrier universes of `A` and `B` remain independent. -/
section EnvelopingCarrier

end EnvelopingCarrier

end LeftAction

end DifferentialGradedBimodule
