/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension.IdealPowerLift
public import ReasLib.RingTheory.MvPolynomial.StandardGrading
public import ReasLib.RingTheory.ReesAlgebra.Presentation

@[expose] public section

noncomputable section

open scoped BigOperators

universe u

namespace ReesAlgebra.Grading

variable {A : Type u} [CommRing A]

/-- The inclusion of a positive ideal power is compatible with the identity map of the ring. -/
theorem powerInclusion_comap (I : Ideal A) {c : ℕ} (hc : 1 ≤ c) :
    I ^ c ≤ Ideal.comap (RingHom.id A) I := by
  simpa only [Ideal.comap_id] using
    (Ideal.pow_le_self (I := I) (n := c) (by omega))

section LocalCohomology

variable [IsNoetherianRing A]

end LocalCohomology

end ReesAlgebra.Grading
