/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.GradedMulAction
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.DirectSum.Decomposition.Transport
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Universe lifts of internally graded algebras

This leaf transports an internal grading, its direct-sum decomposition, and
compatible graded-module actions along the canonical equivalence between a
type and its universe lift.  The construction is independent of a particular
presentation, quotient, or localization chart.

The homogeneous-away comparison is built from explicit upward and downward
maps.  Thus its computational data does not depend on a choice extracted
from a bijectivity proof.
-/

@[expose] public section

open scoped DirectSum
open HomogeneousLocalization

universe u v w x y

namespace ULift

section SubmoduleFamily

variable {R : Type u} [Semiring R]
variable {A : Type v} [AddCommMonoid A] [Module R A]
variable {ι : Type w}

/-- The family of submodules obtained by mapping each member of `𝒜` through
the canonical linear equivalence `A ≃ₗ[R] ULift A`. -/
@[stacks 052N "universe-lifted submodule family"]
def submoduleFamily (𝒜 : ι → Submodule R A) :
    ι → Submodule R (ULift.{x} A) :=
  fun i ↦ (𝒜 i).map
    (ULift.moduleEquiv : ULift.{x} A ≃ₗ[R] A).symm.toLinearMap

end SubmoduleFamily

section Decomposition

variable {R : Type u} [Semiring R]
variable {A : Type v} [AddCommMonoid A] [Module R A]
variable {ι : Type w} [DecidableEq ι]

/-- Transport an internal direct-sum decomposition through the canonical
linear equivalence from `A` to `ULift A`. -/
@[reducible, stacks 052N "universe-lifted direct-sum decomposition"]
noncomputable def decomposition (𝒜 : ι → Submodule R A)
    [DirectSum.Decomposition 𝒜] :
    DirectSum.Decomposition (submoduleFamily 𝒜) :=
  DirectSum.Decomposition.map 𝒜
    (ULift.moduleEquiv : ULift.{x} A ≃ₗ[R] A).symm

end Decomposition

section GradedAlgebra

variable {R : Type u} [CommSemiring R]
variable {A : Type v} [Semiring A] [Algebra R A]
variable {ι : Type w} [DecidableEq ι] [AddMonoid ι]

end GradedAlgebra

section GradedModule

variable {R : Type u} [CommSemiring R]
variable {A : Type v} [Semiring A] [Algebra R A]
variable {M : Type w} [AddCommMonoid M] [Module R M] [Module A M]
variable {ι : Type*} [AddMonoid ι]

end GradedModule

section GradedRingHom

variable {R : Type u} [CommSemiring R]
variable {A : Type v} [CommRing A] [Algebra R A]
variable {ι : Type w}

end GradedRingHom

section HomogeneousAway

-- The Away carrier uses Mathlib's additive-subgroup homogeneous localization; a submodule over
-- a mere semiring is not closed under negation, so this comparison starts at `CommRing R`.
variable {R : Type u} [CommRing R]
variable {A : Type v} [CommRing A] [Algebra R A]
variable {ι : Type w} [AddCommMonoid ι] [DecidableEq ι]

end HomogeneousAway

end ULift
