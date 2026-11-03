/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Rees
public import ReasLib.RingTheory.MvPolynomial.GradedModule
public import ReasLib.RingTheory.ReesAlgebra.Grading.PowerInclusion

@[expose] public section

noncomputable section

open scoped BigOperators TensorProduct

universe u v w

namespace Ideal.LocalCohomology

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end Ideal.LocalCohomology
