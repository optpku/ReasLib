/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.Algebra.AlgHom.Factorisation.SmoothQuotient
public import ReasLib.RingTheory.RingHom.IndSmooth.Basic

/-!
# Smooth quotient factorizations across square-zero ideals

This leaf isolates the quotient-factorization step for ind-smooth targets
modulo a square-zero ideal.
-/

@[expose] public section

universe u v w

namespace AlgHom.QuotientFactorisation.Smooth

variable {R : Type u} {A : Type v} {Λ : Type w}
variable [CommRing R] [CommRing A] [CommRing Λ]
variable [Algebra R A] [Algebra R Λ]

end AlgHom.QuotientFactorisation.Smooth
