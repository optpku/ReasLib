/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import ReasLib.Algebra.Category.ModuleCat.Tor.Exact
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.RingTheory.RingHom.Quotient
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo.ModuleCech

import Mathlib.Tactic.CrossRefAttribute

/-!
# Consequences of the module Beauville-Laszlo criterion

Completion-separatedness, first-Tor vanishing, and flatness give practical sufficient conditions
for module glueability.

@stack 0BNX
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

section

variable {R : Type u} [CommRing R]
variable {R' : Type u} [CommRing R'] [Algebra R R']
variable {M : Type u} [AddCommGroup M] [Module R M]

/-- The restriction of the adic-completion map to the submodule killed by `f`. -/
@[stacks 0BNX "comparison from f-torsion to adic completion"]
noncomputable abbrev fTorsionToAdicCompletion (M : Type u)
    [AddCommGroup M] [Module R M] (f : R) :
    Submodule.torsionBy R M f →ₗ[R] AdicCompletion (principalIdeal f) M :=
  (AdicCompletion.of (principalIdeal f) M).domRestrict (Submodule.torsionBy R M f)

/-- Remark 15.91.11 (1), intersection criterion: injectivity on `f`-torsion is equivalent to
trivial intersection with all positive principal powers. -/
@[stacks 0BNX "Remark 15.91.11 (1), intersection criterion"]
theorem fTorsionToAdicCompletion_injective_iff_torsion_inf_principalPowers_eq_bot
    (f : R) :
    Function.Injective (fTorsionToAdicCompletion M f) ↔
      Submodule.torsionBy R M f ⊓
          ⨅ n : ℕ+, principalPowerIdeal f (n : ℕ) • (⊤ : Submodule R M) =
        ⊥ := by
  have hker : (AdicCompletion.of (principalIdeal f) M).ker =
      ⨅ n : ℕ+, principalPowerIdeal f (n : ℕ) • (⊤ : Submodule R M) := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro hx
      apply (Submodule.mem_iInf _).mpr
      intro n
      have hn := congrArg (AdicCompletion.eval (principalIdeal f) M (n : ℕ)) hx
      simpa [AdicCompletion.eval_of] using hn
    · intro hx
      apply AdicCompletion.ext
      intro n
      cases n with
      | zero => simp [AdicCompletion.of_apply]
      | succ n =>
        have hn := (Submodule.mem_iInf _).mp hx ⟨n + 1, Nat.succ_pos n⟩
        simpa [AdicCompletion.of_apply] using hn
  rw [fTorsionToAdicCompletion, LinearMap.injective_domRestrict_iff,
    disjoint_iff, hker]

end
