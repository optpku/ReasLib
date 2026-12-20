/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.PNat.Basic
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Directed systems of ideal-power annihilator stages

This leaf owns the canonical positive-power stage diagram attached to an ideal and a module.
The stage objects use `Ideal.powerAnnihilatedSubmodule`; the source-facing name
`Ideal.powerTorsion` is the concise finite-stage notation in the predicate leaf. The colimit
and supremum interfaces are delegated to the generic directed-submodule support.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

universe u v

namespace Ideal

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The supremum of the positive-power annihilator stages, as a submodule of `M`. -/
abbrev powerAnnihilatedStagesSup (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] : Submodule R M :=
  ⨆ n : ℕ+, I.powerAnnihilatedSubmodule M (n : ℕ)

end Ideal
