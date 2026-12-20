/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
public import ReasLib.Analysis.KurdykaLojasiewicz.Desingularizer
public import ReasLib.Topology.MetricSpace.InfDist

/-!
# The convex Kurdyka–Łojasiewicz inequality from growth

`ConvexAnalysis.HasKLWith` fixes a neighborhood, a strict upper level band,
and a desingularizer. For an extended-real objective with a subgradient at
the base point, the slope in this inequality is the extended distance from
zero to the subdifferential. The module gives an equivalent formulation
using the norm of each subgradient.

For a proper lower semicontinuous convex objective in finite dimension, a
local power lower bound on the objective gap in terms of distance to the
global minimizer set yields the KL inequality with a power desingularizer
on the same window.
-/

public section

open scoped Topology

universe u

namespace ConvexAnalysis

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The finite-window convex Kurdyka–Łojasiewicz property at `x₀` with specified neighborhood
`U`, height `η`, and desingularizer `φ`. The distance to an empty subdifferential is infinite. -/
@[expose] def HasKLWith (f : E → EReal) (x₀ : E) (U : Set E) (η : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsFiniteKLDesingularizer η φ ∧ U ∈ 𝓝 x₀ ∧ (finiteInnerProductSubdifferential f x₀).Nonempty ∧
    ∀ x ∈ U, f x₀ < f x → f x < f x₀ + (η : EReal) →
      (1 : ENNReal) ≤
        ENNReal.ofReal (deriv φ ((f x).toReal - (f x₀).toReal)) *
          Metric.infEDist 0 (finiteInnerProductSubdifferential f x)

/-- The finite-window convex KL inequality can be stated against the norm of each subgradient. -/
theorem hasKLWith_iff {f : E → EReal} {x₀ : E} {U : Set E} {η : ℝ} {φ : ℝ → ℝ} :
    HasKLWith f x₀ U η φ ↔
      IsFiniteKLDesingularizer η φ ∧ U ∈ 𝓝 x₀ ∧ (finiteInnerProductSubdifferential f x₀).Nonempty ∧
        ∀ x ∈ U, f x₀ < f x → f x < f x₀ + (η : EReal) →
          ∀ v ∈ finiteInnerProductSubdifferential f x,
            1 ≤ deriv φ ((f x).toReal - (f x₀).toReal) * ‖v‖ := by
  -- Keep the shared premises; a base subgradient makes the base value finite.
  unfold HasKLWith
  refine and_congr_right fun hφ ↦ and_congr_right fun _ ↦ and_congr_right fun hBase ↦ ?_
  obtain ⟨v, hv⟩ := hBase
  obtain ⟨hBot, hTop, _⟩ := mem_finiteInnerProductSubdifferential_iff.mp hv
  have hBaseCast := EReal.coe_toReal hTop.ne hBot.ne'
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦
    forall_congr' fun hLower ↦ forall_congr' fun hUpper ↦ ?_
  -- Both window endpoints give real inequalities, so the derivative is positive.
  rw [← hBaseCast, ← EReal.coe_add] at hUpper
  have hxCast := EReal.coe_toReal (hUpper.trans (EReal.coe_lt_top _)).ne
    (hBot.trans hLower).ne'
  rw [← hBaseCast, ← hxCast, EReal.coe_lt_coe_iff] at hLower
  rw [← hxCast, EReal.coe_lt_coe_iff] at hUpper
  have hGap : (f x).toReal - (f x₀).toReal ∈ Set.Ioo 0 η :=
    ⟨sub_pos.mpr hLower, sub_lt_iff_lt_add.mpr (hUpper.trans_eq (add_comm _ _))⟩
  have hDeriv := (isFiniteKLDesingularizer_iff.mp hφ).2.2.2.2.2.2 _ hGap
  -- Apply the infimum equivalence at zero, where distance is the norm.
  simpa only [dist_zero_left] using
    Metric.one_le_ofReal_mul_infEDist_iff (x := 0) (S := finiteInnerProductSubdifferential f x) hDeriv

/-- A power lower bound on the gap and a slope-distance upper bound imply that
the derivative of the power desingularizer times the slope is at least one. -/
private lemma one_le_deriv_klPowerDesingularizer_mul_of_growth {g c r d a : ℝ} (hg : 0 < g) (hc : 0 < c)
    (hr : 0 < r) (hd : 0 ≤ d) (ha : 0 ≤ a) (hGrowth : c * d ^ r ≤ g) (hGap : g ≤ a * d) :
    1 ≤ deriv (klPowerDesingularizer c r) g * a := by
  -- The growth hypothesis bounds the distance by the positive `r`-th root.
  have hRoot : d ≤ (g / c) ^ (1 / r) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos hd (div_pos hg hc).le hr]
    exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hGrowth)
  -- Substitute the root bound into the gap estimate and divide by the gap.
  rw [deriv_klPowerDesingularizer hc hr hg, div_mul_eq_mul_div, le_div_iff₀ hg, one_mul, mul_comm]
  exact hGap.trans (mul_le_mul_of_nonneg_left hRoot ha)

/-- For a proper, lower semicontinuous objective with convex epigraph, a local power growth bound
in the distance to the global minimizer set yields the convex KL property with
`klPowerDesingularizer c r` on the same neighborhood and strict value window. -/
theorem hasKLWith_of_growth [FiniteDimensional ℝ E] (f : E → EReal) (x₀ : E) (U : Set E) (η c r : ℝ)
    (hProper : IsProperExtendedRealFunction f)
    (hConvex : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    (hLsc : LowerSemicontinuous f) (hMin : IsMinOn f Set.univ x₀)
    (hU : U ∈ 𝓝 x₀) (hη : 0 < η) (hc : 0 < c) (hr : 1 ≤ r)
    (hGrowth : ∀ x ∈ U, f x₀ < f x → f x < f x₀ + (η : EReal) →
      c * Real.rpow (Metric.infDist x {y | IsMinOn f Set.univ y}) r ≤
        (f x).toReal - (f x₀).toReal) :
    HasKLWith f x₀ U η (klPowerDesingularizer c r) := by
  -- Properness and minimality give a finite base value and a zero subgradient there.
  obtain ⟨hNeverBot, z, hz⟩ := (isProperExtendedRealFunction_iff f).mp hProper
  have hBot : ⊥ < f x₀ := bot_lt_iff_ne_bot.mpr (hNeverBot x₀)
  have hTop := (isMinOn_univ_iff.mp hMin z).trans_lt (mem_effective_domain.mp hz)
  refine hasKLWith_iff.mpr ⟨isFiniteKLDesingularizer_klPowerDesingularizer hη hc hr, hU,
    ⟨0, zero_mem_finiteInnerProductSubdifferential_of_isMinOn hMin hBot hTop⟩, ?_⟩
  intro x hx hLower hUpper v hv
  -- Inside the strict window the extended-real values give a positive real gap.
  have hBaseCast := EReal.coe_toReal hTop.ne hBot.ne'
  have hxTop : f x < ⊤ := by
    rw [← hBaseCast, ← EReal.coe_add] at hUpper
    exact hUpper.trans (EReal.coe_lt_top _)
  have hxCast := EReal.coe_toReal hxTop.ne (hBot.trans hLower).ne'
  have hGap : 0 < (f x).toReal - (f x₀).toReal := by
    rw [← hBaseCast, ← hxCast, EReal.coe_lt_coe_iff] at hLower
    exact sub_pos.mpr hLower
  have hrPos : 0 < r := zero_lt_one.trans_le hr
  -- Growth and affine support give the bound at each subgradient.
  exact one_le_deriv_klPowerDesingularizer_mul_of_growth hGap hc hrPos
    Metric.infDist_nonneg (norm_nonneg v) (hGrowth x hx hLower hUpper)
    (value_gap_le_norm_mul_infDist_minimizers hMin hBot hv)

end ConvexAnalysis
