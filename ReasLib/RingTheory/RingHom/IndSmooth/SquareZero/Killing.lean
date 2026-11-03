/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.Algebra.AlgHom.Factorisation.Killing
public import ReasLib.RingTheory.RingHom.IndSmooth.Basic

/-!
# Killing ideals across square-zero thickenings

This leaf isolates the smooth ideal-killing step for ind-smooth targets
modulo a square-zero ideal.
-/

@[expose] public section

universe u v w

namespace AlgHom.Factorisation.Smooth.Killing

variable {R : Type u} {Λ : Type w}
variable [CommRing R] [CommRing Λ] [Algebra R Λ]

end AlgHom.Factorisation.Smooth.Killing
