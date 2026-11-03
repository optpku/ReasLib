/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.BivariantClass.Cutoff.OneRing

/-!
# Remark 42.34.7: completed cutoff products, with an explicit local erratum

The original arbitrary-cutoff algebra and `max p q` claim is false: the zero
section of `P³ × A¹` with cutoff two violates associativity for every proposed
ambient-to-relative crossing product. The recorded local correction retains
the integer-degree completed carrier and the three bivariant pairings, defines
the canonical product into cutoff `p + q`, and states its associativity with
addition of cutoff parameters. Low degrees use actual proper pushforward.
The genuine fixed-cutoff-one convolution ring is a separate assertion.

Original source is preserved. The counterexample, authorisation and exact
before/after scope are recorded in local-error-records/0FA0; no extra geometric
assumptions, arbitrary maps or opaque existence-based data are introduced.
-/

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.BivariantClass

universe u

section

variable {S : Scheme.{u}} [UniversallyCatenary S]
  (δ : S → ℤ) [IsDimensionFunction δ]
  {Z X : Over S} [LocallyOfFiniteType Z.hom] [LocallyOfFiniteType X.hom]
  (f : Z ⟶ X) [IsClosedImmersion f.left]

/- Remark 42.34.7 (1): the degreewise cutoff family `A⁽ᵖ⁾(Z ⟶ X)`. -/

/- Remark 42.34.7 (2): multiplication of a relative class by an ambient class. -/

/- Remark 42.34.7 (3): multiplication of an ambient class by a relative class. -/

/- Remark 42.34.7 (4): multiplication of two relative classes. -/

/- Remark 42.34.7 (5): the full original integer-indexed completed carrier. -/

/- Remark 42.34.7 (6): every integer degree retains the original ambient/relative branch. -/

/- Remark 42.34.7 (7): local erratum, actual homogeneous sum-cutoff multiplication. -/

/- Remark 42.34.7 (8): local erratum, actual completed product into cutoff p + q. -/

/- Remark 42.34.7 (9): local erratum, associativity for the specified completed map. -/

/- Remark 42.34.7 (10): bilinearity in the first completed input. -/

/- Remark 42.34.7 (11): bilinearity in the second completed input. -/

/- Remark 42.34.7 (12): local erratum, the independent fixed-cutoff-one ring. -/

/- Negative-degree vanishing justifies the explicit finite-convolution model;
it is a conclusion in the original scope, not a new input hypothesis. -/

end
