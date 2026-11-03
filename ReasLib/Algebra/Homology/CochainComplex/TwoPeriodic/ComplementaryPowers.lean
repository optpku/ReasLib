/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Multiplicity

/-!
# Complementary Powers in Two-Periodic Endomorphism Complexes

This file constructs the two-periodic complex associated to complementary powers of a
nilpotent module endomorphism and studies its homology lengths and multiplicity.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.TwoPeriodicEndomorphism

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end CategoryTheory.TwoPeriodicEndomorphism
