/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.GradedAlgebra.Quotient

@[expose] public section

noncomputable section

universe u v

open HomogeneousIdeal

namespace GradedAlgebra.DegreeOneQuotient

variable {R : Type u} {S : Type v} [CommSemiring R] [CommRing S] [Algebra R S]
variable (𝒜 : ℕ → Submodule R S) [GradedAlgebra 𝒜]

/-
API design: the reusable quotient grading, component maps, component equivalences, and descended
algebra structure are owned by `GradedAlgebra.Quotient`.  This source-facing namespace retains only
the degree-one consequences used by Proposition 10.58.7.  The quotient map is the canonical ring
homomorphism `Ideal.Quotient.mk`; no auxiliary base-algebra coercion is exposed in these statements.
-/

-- Local instance justification (defeq pin): `irrelevant 𝒜bar` must use the exact quotient grading
-- structure produced by `GradedAlgebra.Quotient.spanSingletonGradedAlgebra`.

-- Local instance justification (defeq pin): the generator package and `irrelevant 𝒜bar` must
-- elaborate against the same explicit quotient graded-algebra structure.

end GradedAlgebra.DegreeOneQuotient

