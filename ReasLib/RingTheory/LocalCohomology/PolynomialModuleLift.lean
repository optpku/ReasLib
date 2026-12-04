/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Rees
public import ReasLib.RingTheory.MvPolynomial.GradedModule
public import ReasLib.RingTheory.ReesAlgebra.Grading.PowerInclusion

/-!
# Graded polynomial modules and Rees modules

This module re-exports Rees modules, whose degree-`n` pieces are the
submodules `I^n M`, and graded multivariate polynomial modules, whose
degree-`n` pieces tensor homogeneous polynomials of degree `n` with the
coefficient module. It also exposes the inclusion of positive powers of
an ideal into the ideal for use in Rees algebra grading arguments.
-/

@[expose] public section

noncomputable section

open scoped BigOperators TensorProduct

universe u v w

namespace Ideal.LocalCohomology

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

end Ideal.LocalCohomology
