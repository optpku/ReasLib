/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Uniform integrability of conditional expectations

On a finite measure space, conditional expectations of a uniformly integrable
family of real functions are uniformly integrable in `L¹`, jointly over the
functions and the conditioning sub-σ-algebras. For two finite measures with
`ν ≪ μ`, the real-valued Radon–Nikodym derivatives of their trims form a
uniformly integrable family over all sub-σ-algebras. Each trimmed density is
a conditional expectation of the ambient density.
-/

public section

open scoped NNReal ENNReal

namespace MeasureTheory

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-- On a finite measure space, the conditional expectations of a uniformly integrable real-valued
family `X` with respect to sub-σ-algebras `ℱ j` are uniformly integrable in `L¹`, jointly over
all pairs of an index of `X` and an index of `ℱ`. -/
theorem UniformIntegrable.condExp
    {I : Type v} {J : Type w} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : I → Ω → ℝ} (hX : UniformIntegrable X 1 μ)
    {ℱ : J → MeasurableSpace Ω} (hℱ : ∀ j, ℱ j ≤ mΩ) :
    UniformIntegrable (fun ij : I × J ↦ μ[X ij.1 | ℱ ij.2]) 1 μ := by
  let Y : I × J → Ω → ℝ := fun ij ↦ μ[X ij.1 | ℱ ij.2]
  change UniformIntegrable Y 1 μ
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top
    (fun ij ↦ (stronglyMeasurable_condExp.mono (hℱ ij.2)).aestronglyMeasurable) ?_
  intro ε hε
  -- Control the large-value tails uniformly by transferring the original tail estimate
  -- for `X` to the conditional expectations `Y (i, j) = μ[X i | ℱ j]`.
  obtain ⟨δ, hδ, hXδ⟩ := (unifIntegrable_iff.mp hX.unifIntegrable) ε hε
  obtain ⟨M, hM⟩ := hX.2
  have hδfinite : min δ 1 ≠ ∞ :=
    (lt_of_le_of_lt (min_le_right δ 1) ENNReal.one_lt_top).ne
  let δnn : ℝ≥0 := (min δ 1).toNNReal
  let C : ℝ≥0 := δnn⁻¹ * max M 1
  refine ⟨C, fun ij ↦ ?_⟩
  rcases ij with ⟨i, j⟩
  let s : Set Ω := {x | C ≤ ‖Y (i, j) x‖₊}
  have hℱj : ℱ j ≤ mΩ := hℱ j
  have hsℱ : MeasurableSet[ℱ j] s := by
    have hYmeas : StronglyMeasurable[ℱ j] (Y (i, j)) := stronglyMeasurable_condExp
    exact @measurableSet_le _ _ _ _ _ (ℱ j) _ _ _ _ _ measurable_const
      (@Measurable.nnnorm _ _ _ _ _ (ℱ j) _ hYmeas.measurable)
  have hs : MeasurableSet[mΩ] s := hℱj s hsℱ
  have hsμ : μ s ≤ δ := by
    have hδnn : 0 < δnn := ENNReal.toNNReal_pos (lt_min hδ zero_lt_one).ne' hδfinite
    have hCpos : 0 < C := by
      exact mul_pos (inv_pos.2 hδnn) (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
    have hsμ' : μ s ≤ (C : ℝ≥0∞)⁻¹ * eLpNorm (Y (i, j)) 1 μ := by
      simpa [s, ENNReal.toReal_one, ENNReal.rpow_one, enorm_eq_nnnorm] using
        meas_ge_le_mul_pow_eLpNorm_enorm μ one_ne_zero ENNReal.one_ne_top
          (f := Y (i, j)) (ε := (C : ℝ≥0∞))
          (ENNReal.coe_ne_zero.2 hCpos.ne') (by simp)
    refine hsμ'.trans ?_
    calc
      (C : ℝ≥0∞)⁻¹ * eLpNorm (Y (i, j)) 1 μ ≤ (C : ℝ≥0∞)⁻¹ * M := by
        gcongr
        simpa [Y] using
          le_trans (show eLpNorm (μ[X i | ℱ j]) 1 μ ≤ eLpNorm (X i) 1 μ from
            eLpNorm_condExp_le_eLpNorm (X i) le_rfl) (hM i)
      _ ≤ (δnn : ℝ≥0∞) := by
        have hnn : C⁻¹ * M ≤ δnn := by
          rw [inv_mul_le_iff₀ hCpos]
          calc
            M ≤ max M 1 := le_max_left _ _
            _ = C * δnn := by
              rw [mul_comm C δnn, show C = δnn⁻¹ * max M 1 from rfl, ← mul_assoc,
                mul_inv_cancel₀ hδnn.ne', one_mul]
        rw [← ENNReal.coe_inv hCpos.ne', ← ENNReal.coe_mul]
        exact_mod_cast hnn
      _ ≤ δ := by
        change ((min δ 1).toNNReal : ℝ≥0∞) ≤ δ
        rw [ENNReal.coe_toNNReal hδfinite]
        exact min_le_left δ 1
  have hXi : Integrable (X i) μ := memLp_one_iff_integrable.1 (hX.memLp i)
  have hcond :
      eLpNorm (s.indicator (Y (i, j))) 1 μ ≤ eLpNorm (s.indicator (X i)) 1 μ := by
    change eLpNorm (s.indicator (μ[X i | ℱ j])) 1 μ ≤ _
    rw [← eLpNorm_congr_ae (condExp_indicator hXi hsℱ)]
    exact eLpNorm_condExp_le_eLpNorm _ le_rfl
  refine hcond.trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]
  exact hXδ i s hsμ

/-- If `μ` and `ν` are finite measures and `ν ≪ μ`, the Radon–Nikodym derivatives of
`ν.trim hℱ` with respect to `μ.trim hℱ`, converted to real values by `ENNReal.toReal`, form
a uniformly integrable family in `L¹(μ)` over all sub-σ-algebras `ℱ` of the ambient
σ-algebra. -/
theorem Measure.uniformIntegrable_rnDeriv_trim
    {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hνμ : ν ≪ μ) :
    UniformIntegrable
      (fun ℱ : {ℱ : MeasurableSpace Ω // ℱ ≤ mΩ} ↦
        fun x ↦ ((ν.trim ℱ.2).rnDeriv (μ.trim ℱ.2) x).toReal)
      1 μ := by
  let g : Ω → ℝ := fun x ↦ (ν.rnDeriv μ x).toReal
  have hg : Integrable g μ := Measure.integrable_toReal_rnDeriv
  refine (hg.uniformIntegrable_condExp
    (fun ℱ : {ℱ : MeasurableSpace Ω // ℱ ≤ mΩ} ↦ ℱ.2)).ae_eq ?_
  intro ℱ
  -- The trimmed density is the conditional expectation of the ambient density.
  exact (ae_eq_of_ae_eq_trim (toReal_rnDeriv_trim ℱ.2 hνμ)).symm

end MeasureTheory
