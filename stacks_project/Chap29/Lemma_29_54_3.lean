/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Coproduct.Affine
import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Coproduct.FiniteComponents
import ReasLib.RingTheory.IntegralClosure.Pi

open TopologicalSpace
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} [IsReduced X]
  [Scheme.HasFiniteIrreducibleComponentsOnCompactOpens X]
  (U : X.affineOpens)

/- Lemma 29.54.3 (1): an affine section ring has finitely many minimal primes. -/
@[stacks 035P]
#check (Scheme.affineOpen_sections_finite_minimalPrimes U :
  (minimalPrimes Γ(X, (U : X.Opens))).Finite)

/- Lemma 29.54.3 (2): the total quotient ring is the product of the fraction
rings of the minimal-prime quotients. -/
@[stacks 035P]
#check (Localization.totalQuotientToFractionRingPi_bijective
  Γ(X, (U : X.Opens)) (Scheme.affineOpen_sections_finite_minimalPrimes U) :
    Function.Bijective
      (Localization.totalQuotientToFractionRingPi Γ(X, (U : X.Opens))))

/- Lemma 29.54.3 (3): the integral closure in the total quotient ring is the
product of the integral closures of the minimal-prime quotients. -/

/- Supporting check: finite components make the generic-point coproduct map
quasi-compact. -/

/- Supporting check: finite components make the generic-point coproduct map
quasi-separated. -/

/- Supporting check: sections on the generic-point coproduct over an affine
open realize the total quotient ring. -/

/- Supporting check: the inverse image of the affine open under the
normalization morphism is affine. -/

/- Supporting check: the normalization preimage is the range of its canonical
affine normalization chart. -/

/- Supporting check: the section ring of the normalization preimage is the
canonical integral closure. -/

/- Lemma 29.54.3 (4): the normalization preimage is the spectrum of the
integral closure in the total quotient ring. -/

end AlgebraicGeometry
