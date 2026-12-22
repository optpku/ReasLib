/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.HopkinsLevitzki
public import ReasLib.Algebra.Module.Length
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic
public import ReasLib.RingTheory.Ideal.HilbertSamuel
public import ReasLib.RingTheory.Ideal.OfDefinition
public import ReasLib.RingTheory.LocalRing.Quotient
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Polynomial
public import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degrees of Hilbert--Samuel Polynomials

@stack 00K9
@stack 00KA
@stack 00KQ

The degree of an eventual Hilbert--Samuel polynomial is independent of the
chosen ideal of definition.  Statements use arbitrary polynomial
representatives, so they do not depend on a chosen-polynomial owner.
-/

@[expose] public section

universe u v w

namespace Ideal.HilbertSamuel

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

section Representative

variable [hR : IsNoetherianRing R] [hM : Module.Finite R M]
include hR hM

end Representative

/-! ### The canonical degree invariant

`degree` is deliberately owned by the Hilbert--Samuel namespace.  It is the
degree of the canonical maximal-ideal `χ` polynomial, while the preceding
theorems allow callers to work with any ideal-of-definition representative. -/

section Definition

variable (R : Type u) (M : Type v)
variable [CommRing R] [IsLocalRing R]
variable [AddCommGroup M] [Module R M]

/-- The degree of the selected maximal-ideal Hilbert--Samuel `χ`-polynomial.
Under the usual Noetherian finite-module hypotheses, this is the ordinary
Hilbert--Samuel degree.  Outside that domain it is the total extension induced
by `chiPolynomial`, which uses the zero polynomial when no eventual
representative exists. -/
@[stacks 00KA "Hilbert-Samuel degree invariant"]
noncomputable def degree : WithBot ℕ :=
  (chiPolynomial (IsLocalRing.maximalIdeal R) M).degree

end Definition

section Canonical

variable {R : Type u} {M : Type v}
variable [CommRing R] [IsLocalRing R]
variable [AddCommGroup M] [Module R M]

variable [hR : IsNoetherianRing R] [hM : Module.Finite R M]
include hR hM

end Canonical

section Basic

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Basic

section RingQuotient

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable [hR : IsNoetherianRing R]
include hR

end RingQuotient

end Ideal.HilbertSamuel
