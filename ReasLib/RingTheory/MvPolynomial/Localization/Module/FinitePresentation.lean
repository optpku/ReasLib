/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.FinitePresentation.RingEquiv
public import ReasLib.RingTheory.MvPolynomial.Localization.Module

/-!
# Finite Presentation on Coefficient-Localized Polynomial Charts

This leaf transfers finite presentation of a polynomial module to the
coefficient-localized polynomial chart.  The result keeps the normalized
`awayCModule` action explicit, so it can be used without choosing a global
scalar presentation for the localized carrier.

@stack 051T
-/

@[expose] public section

universe u v w

namespace MvPolynomial.Localization

open scoped MvPolynomial.Localization

variable {σ : Type u} {A : Type v} [CommRing A]
variable {N : Type w} [AddCommGroup N] [Module (MvPolynomial σ A) N]

attribute [local instance] MvPolynomial.algebraMvPolynomial

end MvPolynomial.Localization

/-! In the normalized coefficient-localization scope, finite presentation is
inferred from the original polynomial-module finite-presentation instance. -/

section

open scoped MvPolynomial.Localization

variable {σ : Type u} {A : Type v} [CommRing A]
variable {N : Type w} [AddCommGroup N] [Module (MvPolynomial σ A) N]
variable (f : A) [Module.FinitePresentation (MvPolynomial σ A) N]

attribute [local instance] MvPolynomial.algebraMvPolynomial

end
