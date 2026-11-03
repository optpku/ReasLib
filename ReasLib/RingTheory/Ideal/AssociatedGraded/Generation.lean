/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import ReasLib.RingTheory.Ideal.AssociatedGraded.StageClass

/-!
# Generation of an Associated Graded Ring in Degree One

The quotient-Rees associated graded ring of an ideal is generated over its
degree-zero part by the classes in degree one.
-/

@[expose] public section

noncomputable section

universe u v

open scoped HomogeneousIdeal Ideal

namespace Ideal.AssociatedGraded

variable {R : Type u} [CommRing R]

end Ideal.AssociatedGraded
