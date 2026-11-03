/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Free
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.MvPolynomial.Localization.Module

/-!
# Free Modules on Coefficient Localization Charts

This leaf records the reusable freeness interface for the normalized chart
`MvPolynomial σ (Localization.Away f)`.  It deliberately leaves the
underlying scalar action in `MvPolynomial.Localization`, where competing
presentations of the same localized module are kept scoped.

@stack 051S
@stack 051T
-/

@[expose] public section

universe u v w

namespace MvPolynomial.Localization

variable {σ : Type u} {A : Type v} [CommRing A]

open scoped MvPolynomial.Localization

attribute [local instance] MvPolynomial.algebraMvPolynomial

section

variable {N : Type w} [AddCommMonoid N] [Module (MvPolynomial σ A) N]

end

section

variable {N : Type w} [AddCommGroup N] [Module (MvPolynomial σ A) N]

end

end MvPolynomial.Localization
