/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.GradedAlgebra.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import ReasLib.RingTheory.GradedAlgebra.DegreeZero
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# The irrelevant ideal of a nonnegatively graded algebra

This file owns the reusable algebra around the irrelevant ideal.  Minimal-prime
homogeneity is stated independently of any base field.  Maximality and the
closed point are then exposed first from a field structure on the degree-zero
piece and second through the source-facing degree-zero equivalence.
-/

open scoped HomogeneousIdeal

universe u v w

namespace Ideal.IsHomogeneous

variable {S : Type v} {σ : Type w}
variable [CommRing S] [SetLike σ S] [AddSubmonoidClass σ S]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜]

end Ideal.IsHomogeneous

namespace Ideal

variable {S : Type v} {σ : Type w}
variable [CommRing S] [SetLike σ S] [AddSubmonoidClass σ S]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

end Ideal

namespace HomogeneousIdeal

section PositiveGenerators

variable {S : Type v} {σ : Type w}
variable [CommSemiring S] [SetLike σ S] [AddSubmonoidClass σ S]
variable {𝒜 : ℕ → σ} [GradedRing 𝒜] {s : Set S}

end PositiveGenerators

section IrrelevantBot

variable {S : Type v} {σ : Type w}
variable [CommSemiring S] [SetLike σ S] [AddSubmonoidClass σ S]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

end IrrelevantBot

section FieldDegreeZero

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (𝒜 : ℕ → Submodule R S) [GradedAlgebra 𝒜]

end FieldDegreeZero

section DegreeZeroEquiv

variable {k : Type u} {S : Type v} [Field k] [CommRing S] [Algebra k S]
variable (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]

end DegreeZeroEquiv

end HomogeneousIdeal

namespace Ideal.IsHomogeneous

section FieldDegreeZero

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {𝒜 : ℕ → Submodule R S} [GradedAlgebra 𝒜]

end FieldDegreeZero

section DegreeZeroEquiv

variable {k : Type u} {S : Type v} [Field k] [CommRing S] [Algebra k S]
variable {𝒜 : ℕ → Submodule k S} [GradedAlgebra 𝒜]

end DegreeZeroEquiv

end Ideal.IsHomogeneous

namespace HomogeneousIdeal

section FieldDegreeZero

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable (𝒜 : ℕ → Submodule R S) [GradedAlgebra 𝒜]

end FieldDegreeZero

section DegreeZeroEquiv

variable {k : Type u} {S : Type v} [Field k] [CommRing S] [Algebra k S]
variable (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]

end DegreeZeroEquiv

end HomogeneousIdeal
