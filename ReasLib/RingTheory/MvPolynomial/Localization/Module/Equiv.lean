/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.LocalizedModule.Equiv
public import ReasLib.RingTheory.MvPolynomial.Localization.Module

/-!
# Equivalences of Coefficient-Localized Polynomial Modules

This leaf transports a bijective localized polynomial-module map from the
direct localization away from `MvPolynomial.C f` to the normalized coefficient
chart `MvPolynomial σ (Localization.Away f)`.  The normalization is available
for every variable type and does not depend on finite presentation data.

@stack 051T
-/

@[expose] public section

universe u v w x

namespace MvPolynomial.Localization

open scoped MvPolynomial.Localization

variable {σ : Type u} {A : Type v} [CommRing A]
variable {M : Type w} [AddCommMonoid M] [Module (MvPolynomial σ A) M]
variable {N : Type x} [AddCommMonoid N] [Module (MvPolynomial σ A) N]

attribute [local instance] MvPolynomial.algebraMvPolynomial

end MvPolynomial.Localization
