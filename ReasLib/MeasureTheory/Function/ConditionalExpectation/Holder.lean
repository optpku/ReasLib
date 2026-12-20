/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import ReasLib.Analysis.Convex.GeometricMean
import ReasLib.MeasureTheory.Function.Integrable

/-!
# Conditional Hölder inequality

The conditional expectation of a weighted geometric mean of nonnegative
integrable functions is bounded almost everywhere by the weighted
geometric mean of their conditional expectations. Applying this to
absolute powers with Hölder-conjugate exponents bounds the conditional
expectation of the absolute product by the product of the corresponding
conditional moment roots.
-/

public section

open scoped MeasureTheory

namespace MeasureTheory

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {m : MeasurableSpace Ω}

/-- For a weight `α ∈ [0, 1]` and integrable, almost everywhere nonnegative real functions
`f` and `g`, the conditional expectation of their weighted geometric mean is almost everywhere
bounded above by the weighted geometric mean of their conditional expectations. -/
theorem condExp_weightedGeometricMean_le {α : ℝ} {f g : Ω → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf_nonneg : 0 ≤ᵐ[μ] f) (hg_nonneg : 0 ≤ᵐ[μ] g) :
    μ[fun x ↦ f x ^ α * g x ^ (1 - α) | m] ≤ᵐ[μ] μ[f | m] ^ α * μ[g | m] ^ (1 - α) := by
  have hzero : 0 ≤ (0 : ℝ) ^ α * (0 : ℝ) ^ (1 - α) :=
    mul_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _)
  by_cases! hm : ¬ m ≤ mΩ
  · refine ae_of_all μ fun x ↦ ?_
    simpa only [condExp_of_not_le hm, Pi.zero_apply, Pi.pow_apply, Pi.mul_apply] using hzero
  by_cases! hσ : ¬ SigmaFinite (μ.trim hm)
  · refine ae_of_all μ fun x ↦ ?_
    simpa only [condExp_of_not_sigmaFinite hm hσ, Pi.zero_apply, Pi.pow_apply, Pi.mul_apply]
      using hzero
  let s : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.Ici 0
  let φ : ℝ × ℝ → ℝ := fun z ↦ z.1 ^ α * z.2 ^ (1 - α)
  let F : Ω → ℝ × ℝ := fun x ↦ (f x, g x)
  have hF_int : Integrable F μ := hf.prodMk hg
  have hF_mem : ∀ᵐ x ∂μ, F x ∈ s := by
    filter_upwards [hf_nonneg, hg_nonneg] with x hfx hgx
    exact ⟨hfx, hgx⟩
  have hφF_int : Integrable (φ ∘ F) μ :=
    @integrable_weightedGeometricMean Ω mΩ μ α f g hα0 hα1 hf hg hf_nonneg hg_nonneg
  have hφ_cont : Continuous φ :=
    ((Real.continuous_rpow_const hα0).comp continuous_fst).mul
      ((Real.continuous_rpow_const (sub_nonneg.mpr hα1)).comp continuous_snd)
  have hφ_concave : ConcaveOn ℝ s φ := Real.concaveOn_weightedGeometricMean hα0 hα1
  -- Apply conditional Jensen to the pair and then identify each conditional coordinate.
  have hJensen : μ[φ ∘ F | m] ≤ᵐ[μ] φ ∘ μ[F | m] :=
    hφ_concave.condExp_map_le hm hφ_cont.continuousOn.upperSemicontinuousOn hF_mem
      (isClosed_Ici.prod isClosed_Ici) hF_int hφF_int
  have hfst : (fun x ↦ (μ[F | m] x).1) =ᵐ[μ] μ[f | m] :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp_condExp_comm (m := m) hF_int
  have hsnd : (fun x ↦ (μ[F | m] x).2) =ᵐ[μ] μ[g | m] :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp_condExp_comm (m := m) hF_int
  filter_upwards [hJensen, hfst, hsnd] with x hJensenx hfstx hsndx
  change μ[φ ∘ F | m] x ≤ (μ[F | m] x).1 ^ α * (μ[F | m] x).2 ^ (1 - α) at hJensenx
  rw [hfstx, hsndx] at hJensenx
  exact hJensenx

/-- For Hölder-conjugate exponents, taking the reciprocal powers of the absolute moments
recovers the absolute values, whose product equals the absolute value of the product. -/
private lemma holderWeightedGeom_eq_abs_mul {p q x y : ℝ} (hpq : p.HolderConjugate q) :
    (|x| ^ p) ^ (1 / p) * (|y| ^ q) ^ (1 / q) = |x * y| := by
  rw [one_div, one_div, Real.rpow_rpow_inv (abs_nonneg x) hpq.pos.ne',
    Real.rpow_rpow_inv (abs_nonneg y) hpq.symm.pos.ne', abs_mul]

/-- Conditional Hölder's inequality for real functions in `Lᵖ(μ)` and `Lᑫ(μ)` with
Hölder-conjugate exponents `p` and `q`. The conditional expectation of the absolute product
is bounded almost everywhere by the product of the conditional absolute moments raised to
`1 / p` and `1 / q`, respectively. -/
theorem condExp_abs_mul_le {p q : ℝ} (hpq : p.HolderConjugate q) {f g : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    μ[fun x ↦ |f x * g x| | m] ≤ᵐ[μ]
      μ[fun x ↦ |f x| ^ p | m] ^ (1 / p) * μ[fun x ↦ |g x| ^ q | m] ^ (1 / q) := by
  have hf_int : Integrable (fun x ↦ |f x| ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hpq.pos.le, Real.norm_eq_abs] using
      hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos) ENNReal.ofReal_ne_top
  have hg_int : Integrable (fun x ↦ |g x| ^ q) μ := by
    simpa only [ENNReal.toReal_ofReal hpq.symm.pos.le, Real.norm_eq_abs] using
      hg.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos) ENNReal.ofReal_ne_top
  have hp_inv_le : 1 / p ≤ 1 := by
    rw [one_div]
    exact (inv_le_one₀ hpq.pos).mpr hpq.lt.le
  have hweight : 1 - 1 / p = 1 / q := by
    simpa only [one_div] using hpq.one_sub_inv
  have hmean := condExp_weightedGeometricMean_le (mΩ := mΩ) (μ := μ) (m := m)
    hpq.one_div_pos.le hp_inv_le
    hf_int hg_int
    (ae_of_all μ fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) p)
    (ae_of_all μ fun x ↦ Real.rpow_nonneg (abs_nonneg (g x)) q)
  rw [hweight] at hmean
  have hprod : μ[fun x ↦ |f x * g x| | m] =ᵐ[μ]
      μ[fun x ↦ (|f x| ^ p) ^ (1 / p) * (|g x| ^ q) ^ (1 / q) | m] :=
    condExp_congr_ae (ae_of_all μ fun _ ↦ (holderWeightedGeom_eq_abs_mul hpq).symm)
  exact hprod.trans_le hmean

end MeasureTheory
