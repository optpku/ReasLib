/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.FinitePresentation.RestrictScalars
public import ReasLib.RingTheory.GenericFlatness.Localization.Intermediate
public import ReasLib.RingTheory.MvPolynomial.Localization.Module

/-!
# Multivariate Polynomial Models for Generic Flatness

This leaf specializes the intermediate-presentation generic-flatness API to
finite-variable coefficient-localized multivariate polynomial rings.  It
relies on Mathlib's finite-presentation instance for a finite-variable
polynomial algebra and on the reusable finite-presentation transport for a
compatible module over a finitely presented algebra.

@stack 051T
-/

@[expose] public section

universe u v w x

namespace GenericFlatness.LocalizationCondition

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module S M]

end GenericFlatness.LocalizationCondition
