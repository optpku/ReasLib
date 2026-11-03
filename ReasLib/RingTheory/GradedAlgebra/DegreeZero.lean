/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.FiniteType
public import ReasLib.RingTheory.FiniteType.Transport
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Neutral degree-zero support for graded algebras

This leaf contains only constructions attached to the degree-zero component of an internally
graded algebra.  In particular, it does not mention localization: localization-specific bridges
belong in the homogeneous-localization leaves.
-/

@[expose] public section

noncomputable section

universe u v w

namespace SetLike.GradeZero

variable {ι : Type u} [AddMonoid ι] [DecidableEq ι]
variable {R : Type v} {S : Type w}
variable [CommSemiring R] [CommSemiring S] [Algebra R S]
variable (𝒜 : ι → Submodule R S) [GradedAlgebra 𝒜]

end SetLike.GradeZero

namespace GradedAlgebra

variable {ι : Type u} [DecidableEq ι] [AddCommMonoid ι] [PartialOrder ι]
  [CanonicallyOrderedAdd ι]
variable {R : Type v} {S : Type w}
variable [CommSemiring R] [Semiring S] [Algebra R S]
variable (𝒜 : ι → Submodule R S) [GradedAlgebra 𝒜]

end GradedAlgebra

namespace GradedAlgebra

variable {ι : Type u} [AddMonoid ι] [DecidableEq ι]
variable {R : Type v} {S : Type w}
variable [CommSemiring R] [CommSemiring S] [Algebra R S]
variable (𝒜 : ι → Submodule R S) [GradedAlgebra 𝒜]

end GradedAlgebra

namespace GradedAlgebra

variable {ι : Type w} [AddMonoid ι] [DecidableEq ι]
variable {R : Type u} {S : Type v}
variable [CommSemiring R] [CommSemiring S] [Algebra R S]
variable (𝒜 : ι → Submodule R S) [GradedAlgebra 𝒜]

end GradedAlgebra
