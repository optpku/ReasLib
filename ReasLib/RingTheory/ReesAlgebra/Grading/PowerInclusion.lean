/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import ReasLib.Algebra.Module.IdealPower.Hom
public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.CohomologicalDimension
public import ReasLib.RingTheory.MvPolynomial.StandardGrading
public import ReasLib.RingTheory.ReesAlgebra.Presentation

/-!
# Inclusion of positive ideal powers

For an ideal `I` of a commutative ring `A` and a positive exponent `c`, this
module proves that `I ^ c` is contained in the comap of `I` along the identity
ring homomorphism of `A`. The identity comap equals `I`, so the statement
expresses the usual containment of every positive power of an ideal in the
ideal itself.
-/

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
