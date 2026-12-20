/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.GradedModule
public import ReasLib.Algebra.DirectSum.NatToInt
public import ReasLib.RingTheory.Ideal.AssociatedGraded.StageClass
public import ReasLib.Algebra.Module.Length
public import ReasLib.RingTheory.Ideal.HilbertSamuel
public import ReasLib.RingTheory.Ideal.OfDefinition
public import ReasLib.RingTheory.LocalRing.Quotient
public import ReasLib.RingTheory.Polynomial.Numerical
public import ReasLib.RingTheory.Polynomial.Evaluation
public import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hilbert--Samuel Numerical Polynomials

The core theorem is stated for any ideal with Artinian quotient.  The familiar
Noetherian-local formulation for an ideal of definition is supplied as a thin
specialization for source texts and downstream applications.
-/

@[expose] public section

universe u v

/-! ### Canonical eventual polynomials

The reusable API lives below the Hilbert--Samuel namespace.  The module
argument remains explicit, while the construction is identified by the
invariant (`chiPolynomial` or `phiPolynomial`). -/

namespace Ideal.HilbertSamuel

section Generic

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Generic

section OfDefinition

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end OfDefinition

section Canonical

variable {R : Type u} [CommRing R]
variable (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M]

/-- A totalized candidate for the rational polynomial representing the Hilbert--Samuel
`φ`-function of `I`.  Read it as a genuine representative only through
`phiPolynomial_eventuallyEqNat_iff` or a specification theorem. -/
@[stacks 09CA "Hilbert-Samuel phi polynomial"]
noncomputable def phiPolynomial : Polynomial ℚ :=
  Polynomial.eventualRepresentative
    (fun n ↦ ((Ideal.hilbertSamuelPhi I M n).toNat : ℚ))

/-- A totalized candidate for the rational polynomial representing the Hilbert--Samuel
`χ`-function of `I`.  Read it as a genuine representative only through
`chiPolynomial_eventuallyEqNat_iff` or a specification theorem. -/
@[stacks 00KA "Hilbert-Samuel chi polynomial"]
noncomputable def chiPolynomial : Polynomial ℚ :=
  Polynomial.eventualRepresentative
    (fun n ↦ ((Ideal.hilbertSamuelChi I M n).toNat : ℚ))

variable [IsNoetherianRing R] [Module.Finite R M] [IsArtinianRing (R ⧸ I)]

end Canonical

section OfDefinitionSpec

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable (I : Ideal R) (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]

end OfDefinitionSpec

end Ideal.HilbertSamuel
