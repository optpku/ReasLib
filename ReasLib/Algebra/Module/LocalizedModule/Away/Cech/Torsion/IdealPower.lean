/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Torsion
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ideal-power torsion detected by localization families

For a finite generating family of an ideal, vanishing of the first
power-torsion stage, vanishing of every positive stage, and injectivity of the
principal-open localization-family map are equivalent.

@stack 05EA
-/

@[expose] public section

universe u v w

namespace LocalizedModule.Away.Cech

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {ι : Type w} [Finite ι]

-- Proof strategy: use the Cech kernel criterion to turn `hf` into vanishing of the torsion
-- submodule for the generating set, then compare `I ^ n` with products of those generators.

-- Proof strategy: prove `(1) → (3)` with the finite-family Cech kernel criterion,
-- `(3) → (2)` by `powerTorsion_eq_bot_of_familyMap_injective`, and specialize `(2)` at `1`.

end LocalizedModule.Away.Cech
