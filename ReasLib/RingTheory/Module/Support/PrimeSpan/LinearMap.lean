/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Module.Support.PrimeSpan.Determinant
public import ReasLib.RingTheory.Module.Support.LinearMap
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.OrderOfVanishing.Basic

/-!
# Local and residue-field behavior of linear maps

This module re-exports the loci where a linear map is injective, surjective, or
bijective after localization or after base change to a prime's residue field.
It also re-exports residue fields at prime ideals and the order of vanishing,
defined for a ring element as the module length of the quotient by its principal
ideal.
-/

@[expose] public section

noncomputable section

universe u v w

namespace LinearMap

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
variable {N : Type w} [AddCommGroup N] [Module R N] [Module.Finite R N]

end LinearMap
