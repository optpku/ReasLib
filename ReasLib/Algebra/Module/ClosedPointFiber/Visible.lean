/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import ReasLib.Algebra.Module.ClosedPointFiber
import Mathlib.Tactic.CrossRefAttribute

/-!
# Visible quotients of closed-point module fibers

This leaf owns the canonical quotient `V(x)` of a closed-point fiber by the vectors invisible to
global linear forms.  It also records the short exact sequence defining `V(x)` and the localized
splitting criterion for finitely presented modules.

@stack 0GV9
-/

@[expose] public section

open scoped ClosedPointFiber

universe u v

namespace Module.ClosedFiber

variable {R : Type u} [CommRing R]

/-- The composite `N → R → R / x` underlying the fiberwise linear form induced by
`φ : Module.Dual R N`. -/
@[stacks 0GV9 "quotient linear form over the base ring"]
noncomputable def quotientLinearFormBase
    (N : Type v) [AddCommGroup N] [Module R N]
    (x : closedPoints (PrimeSpectrum R)) (φ : Module.Dual R N) :
    N →ₗ[R] R ⧸ x.1.asIdeal :=
  (Ideal.Quotient.mkₐ R x.1.asIdeal).toLinearMap.comp φ

/-- The ideal multiple `xN` lies in the kernel of the quotient-valued form induced by `φ`. -/
theorem smulTop_le_ker_quotientLinearFormBase
    (N : Type v) [AddCommGroup N] [Module R N]
    (x : closedPoints (PrimeSpectrum R)) (φ : Module.Dual R N) :
    x.1.asIdeal • (⊤ : Submodule R N) ≤
      LinearMap.ker (quotientLinearFormBase N x φ) := by
  intro z hz
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro r hr n hn
    change Ideal.Quotient.mk x.1.asIdeal (φ (r • n)) = 0
    rw [map_smul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right (φ n) x.1.asIdeal hr)
  · intro z₁ z₂ hz₁ hz₂
    rw [LinearMap.mem_ker] at hz₁ hz₂ ⊢
    change (quotientLinearFormBase N x φ) (z₁ + z₂) = 0
    rw [(quotientLinearFormBase N x φ).map_add, hz₁, hz₂, add_zero]

/-- The `R`-linear map on `N(x)` induced by a global linear form, before transporting the target
from `R / x` to `κ(x)`. -/
@[stacks 0GV9 "quotient linear form on the closed-point fiber"]
noncomputable def quotientLinearFormMap
    (N : Type v) [AddCommGroup N] [Module R N]
    (x : closedPoints (PrimeSpectrum R)) (φ : Module.Dual R N) :
    N﹙x﹚ →ₗ[R] R ⧸ x.1.asIdeal :=
  (x.1.asIdeal • (⊤ : Submodule R N)).liftQ
    (quotientLinearFormBase N x φ)
    (smulTop_le_ker_quotientLinearFormBase N x φ)

/-- The quotient-valued fiber form respects the `R / x`-scalar action. -/
theorem quotientLinearFormMap_map_smul
    (N : Type v) [AddCommGroup N] [Module R N]
    (x : closedPoints (PrimeSpectrum R)) (φ : Module.Dual R N)
    (c : R ⧸ x.1.asIdeal) (q : N﹙x﹚) :
    quotientLinearFormMap N x φ (c • q) = c • quotientLinearFormMap N x φ q := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  refine Submodule.Quotient.induction_on (x.1.asIdeal • (⊤ : Submodule R N)) q ?_
  intro n
  rw [Module.Quotient.mk_smul_mk]
  change Ideal.Quotient.mk x.1.asIdeal (φ (r • n)) = _
  simp [quotientLinearFormMap, quotientLinearFormBase, Submodule.liftQ_apply,
    map_smul, smul_eq_mul]

/-- A global `R`-linear form induces an `(R / x)`-linear form on the quotient fiber. -/
@[stacks 0GV9 "quotient-valued closed-point fiber form"]
noncomputable def quotientLinearForm
    (N : Type v) [AddCommGroup N] [Module R N]
    (x : closedPoints (PrimeSpectrum R)) (φ : Module.Dual R N) :
    Module.Dual (R ⧸ x.1.asIdeal) (N﹙x﹚) :=
  { toFun := quotientLinearFormMap N x φ
    map_add' := (quotientLinearFormMap N x φ).map_add
    map_smul' := quotientLinearFormMap_map_smul N x φ }

scoped[ClosedPointFiber] notation:max "B(" x:max ")" =>
  Module.ClosedFiber.invisible _ x

scoped[ClosedPointFiber] notation:max "V(" x:max ")" =>
  Module.ClosedFiber.Visible _ x

/-- The `R`-linear map sending the standard basis of `R^r` to a selected family of sections. -/
@[stacks 0GV9 "linear map of selected sections"]
noncomputable abbrev selectedSectionsMap
    {N : Type v} [AddCommGroup N] [Module R N]
    {r : ℕ} (s : Fin r → N) : (Fin r → R) →ₗ[R] N :=
  (Pi.basisFun R (Fin r)).constr R s

/-- The selected sections split after inverting an element away from `x` when their localized map
admits a left inverse. -/
@[stacks 0GV9 "selected sections split after localization"]
def SelectedSectionsSplitAfterInverting
    {N : Type v} [AddCommGroup N] [Module R N]
    {r : ℕ} (x : closedPoints (PrimeSpectrum R)) (s : Fin r → N) : Prop :=
  ∃ f : R, f ∉ x.1.asIdeal ∧
    ∃ ρ : LocalizedModule.Away f N →ₗ[Localization.Away f]
        LocalizedModule.Away f (Fin r → R),
      Function.LeftInverse ρ
        (LocalizedModule.map (Submonoid.powers f) (selectedSectionsMap s))

-- Proof strategy: a localized left inverse yields coordinate forms whose reductions separate the
-- visible classes. Conversely extend the independent visible classes to coordinate forms, lift
-- them globally using `visibleLinearForm_surjective`, and invert one element outside `x` so the
-- resulting matrix identities give a left inverse to the localized selected-sections map.

end Module.ClosedFiber
