/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.ReesAlgebra.Grading
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# Quotients of graded Rees algebras

The quotient of a ring by an ideal induces a graded map of Rees algebras.
Its homogeneous kernel is characterized coefficientwise.
-/

@[expose] public section

noncomputable section

universe u

open Polynomial

namespace ReesAlgebra.Grading

variable {A : Type u} [CommRing A]

end ReesAlgebra.Grading
