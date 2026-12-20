/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Away.Module
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Module.Basic

/-!
# Graded modules on projective-spectrum charts

This leaf owns the comparison from the degree-zero localization of a graded
module on a basic open to its localization at a point of that open.  The
selected scalar structures are named data because the denominator inclusion
is not a canonical global algebra action.

@stack 00JR
-/

@[expose] public section

open AlgebraicGeometry ProjectiveSpectrum LocalizedModule HomogeneousLocalization

universe u v w

namespace HomogeneousLocalization.Module

variable {R : Type u} {S : Type v} {M : Type w}
variable [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M]
variable (𝒜 : ℕ → Submodule R S) (ℳ : ℕ → Submodule R M)
variable [GradedAlgebra 𝒜] [SetLike.GradedSMul 𝒜 ℳ]

attribute [local instance] RingHomInvPair.of_ringEquiv

/-- The algebra structure induced by enlarging denominators from powers of `f`
to the complement of the homogeneous prime represented by `x`. -/
@[stacks 00JR "basic-open to homogeneous-prime algebra", implicit_reducible]
noncomputable def awayAtPrimeAlgebra {d : ℕ} (f : 𝒜 d)
    (x : AlgebraicGeometry.Proj.basicOpen 𝒜 (f : S)) :
    letI := x.1.isPrime
    Algebra (Away 𝒜 (f : S))
      (HomogeneousLocalization.AtPrime 𝒜 x.1.asHomogeneousIdeal.toIdeal) := by
  letI := x.1.isPrime
  have hf : (f : S) ∈ x.1.asHomogeneousIdeal.toIdeal.primeCompl := by
    rw [Ideal.mem_primeCompl_iff]
    exact (AlgebraicGeometry.Proj.mem_basicOpen 𝒜 (f : S) x.1).mp x.2
  exact (mapId 𝒜 (Submonoid.powers_le.mpr hf)).toAlgebra

-- Local declaration justification (selected denominator map): all following declarations use
-- this named action; registering it globally would compete with other homogeneous-localization
-- actions.
attribute [local instance] awayAtPrimeAlgebra

/-- The corresponding action of the basic-open ring on the ordinary module
localization at `x`. -/
@[stacks 00JR "basic-open action on the module localization at a point", implicit_reducible]
noncomputable def awayAtPrimeModule {d : ℕ} (f : 𝒜 d)
    (x : AlgebraicGeometry.Proj.basicOpen 𝒜 (f : S)) :
    letI := x.1.isPrime
    Module (Away 𝒜 (f : S))
      (LocalizedModule x.1.asHomogeneousIdeal.toIdeal.primeCompl M) := by
  letI := x.1.isPrime
  letI := awayAtPrimeAlgebra 𝒜 f x
  exact Module.compHom (LocalizedModule x.1.asHomogeneousIdeal.toIdeal.primeCompl M)
    (algebraMap (Away 𝒜 (f : S))
      (HomogeneousLocalization.AtPrime 𝒜 x.1.asHomogeneousIdeal.toIdeal))

attribute [local instance] awayAtPrimeModule

end HomogeneousLocalization.Module
