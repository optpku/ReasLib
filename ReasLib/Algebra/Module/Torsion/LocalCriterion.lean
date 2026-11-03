/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.Tactic.CrossRefAttribute

/-!
# Maximal-local detection of torsion-freeness

This leaf owns the domain criterion that torsion-freeness of a module can be checked after
localization at every maximal ideal.
-/

@[expose] public section

universe u v

namespace Module.IsTorsionFree

variable {R : Type u} [CommRing R] [IsDomain R]
variable {M : Type v} [AddCommGroup M] [Module R M]

-- Proof strategy: use `IsLocalizedModule.isTorsionFree` in the forward direction; for the reverse
-- direction apply `Module.IsTorsionFree.of_smul_eq_zero` and
-- `eq_zero_of_localization_maximal` to the canonical `LocalizedModule.mkLinearMap` maps.

end Module.IsTorsionFree
