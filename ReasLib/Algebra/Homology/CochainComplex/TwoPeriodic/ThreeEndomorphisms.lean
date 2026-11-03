/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ModuleEnd

/-!
# Two-periodic complexes from three module endomorphisms

Three endomorphisms whose individual ranges and kernels agree with those of complementary
twofold composites determine complexes on the module, a range, and a kernel quotient.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end CategoryTheory.TwoPeriodicEndomorphism
