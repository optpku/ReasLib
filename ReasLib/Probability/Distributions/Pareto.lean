/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.HasLaw
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The symmetric Pareto distribution

The symmetric Pareto law is the equally weighted mixture of a Pareto law
with scale one and shape `1 / α` and its reflection. For `0 < α < 1 / 2`
it has mean zero and variance `1 / (1 - 2 * α)`. At `α = 1 / 2` the
mass outside `[-R, R]` is `R⁻²` and the second moment truncated to that
interval is `2 log R` for `R ≥ 1`. The full second moment is infinite.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 15.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

noncomputable section

/-- The symmetric Pareto-type density obtained by symmetrizing the canonical Pareto density
`paretoPDFReal 1 (1 / α)` along `x ↦ |x|`. -/
@[expose] def symmetricParetoPDFReal (α x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * paretoPDFReal 1 (1 / α) |x|

/-- The symmetric Pareto density is the textbook power-law density
`x ↦ (2 α)⁻¹ |x|^(-1 - 1 / α) 1_{|x| ≥ 1}(x)`. -/
theorem symmetricParetoPDFReal_eq (α x : ℝ) :
    symmetricParetoPDFReal α x =
      if 1 ≤ |x| then (1 / (2 * α)) * |x| ^ (-1 - 1 / α) else 0 := by
  have hexp : -(1 / α + 1) = -1 - 1 / α := by ring
  by_cases hx : 1 ≤ |x|
  · simp only [symmetricParetoPDFReal, paretoPDFReal, hx, ite_true, Real.one_rpow, mul_one, hexp]
    ring
  · simp [symmetricParetoPDFReal, paretoPDFReal, hx]

/-- The `ENNReal` density of the symmetric law splits into the
canonical Pareto density and its reflection. -/
lemma ofReal_symmetricParetoPDFReal_eq (α x : ℝ) :
    ENNReal.ofReal (symmetricParetoPDFReal α x) =
      (1 / 2 : ENNReal) * paretoPDF 1 (1 / α) x +
        (1 / 2 : ENNReal) * paretoPDF 1 (1 / α) (-x) := by
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [symmetricParetoPDFReal, ENNReal.ofReal_mul (by positivity), hhalf]
  change (1 / 2 : ENNReal) * paretoPDF 1 (1 / α) |x| = _
  by_cases hx : 0 ≤ x
  · have hneglt : -x < 1 := by linarith
    simp [abs_of_nonneg hx, paretoPDF_of_lt hneglt]
  · have hxlt : x < 0 := lt_of_not_ge hx
    have hxlt1 : x < 1 := by linarith
    simp [abs_of_neg hxlt, paretoPDF_of_lt hxlt1]

/-- Reflecting a measurable density across `x ↦ -x` rewrites the
restricted Lebesgue `lintegral` on a measurable set. -/
private lemma lintegral_preimage_neg_eq (f : ℝ → ℝ≥0∞) (hf : Measurable f) {s : Set ℝ}
    (hs : MeasurableSet s) :
    ∫⁻ x in (fun x : ℝ ↦ -x) ⁻¹' s, f x ∂volume = ∫⁻ x in s, f (-x) ∂volume := by
  have hneg_meas : Measurable (fun x : ℝ ↦ -x) := by fun_prop
  have hmap := setLIntegral_map (μ := (volume : Measure ℝ))
    (g := fun x : ℝ ↦ -x) (f := fun y : ℝ ↦ f (-y)) hs (hf.comp hneg_meas) hneg_meas
  change (∫⁻ y in s, f (-y) ∂(volume : Measure ℝ).map Neg.neg) = _ at hmap
  simpa only [Measure.map_neg_eq_self, neg_neg] using hmap.symm

/-- The symmetric Pareto-type law on `ℝ` with Lebesgue density
`symmetricParetoPDFReal α`. -/
@[expose] def symmetricParetoMeasure (α : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (symmetricParetoPDFReal α x))

/-- The density-defined symmetric Pareto law agrees with the symmetrized canonical Pareto law
obtained by averaging `paretoMeasure 1 (1 / α)` and its reflection. -/
theorem symmetricParetoMeasure_eq_average (α : ℝ) :
    symmetricParetoMeasure α =
      (1 / 2 : ENNReal) • paretoMeasure 1 (1 / α) +
        (1 / 2 : ENNReal) • (paretoMeasure 1 (1 / α)).map (fun x ↦ -x) := by
  have hpareto_meas : Measurable (paretoPDF 1 (1 / α)) :=
    (measurable_paretoPDFReal 1 (1 / α)).ennreal_ofReal
  have hpareto_reflect_meas : Measurable (fun x : ℝ ↦ paretoPDF 1 (1 / α) (-x)) :=
    hpareto_meas.comp (by fun_prop)
  have hhalf_pareto_reflect_meas :
      Measurable (fun x : ℝ ↦ (1 / 2 : ENNReal) * paretoPDF 1 (1 / α) (-x)) := by
    fun_prop
  ext s hs
  -- Rewrite all measures through their density formulas on the same measurable set.
  rw [symmetricParetoMeasure, withDensity_apply _ hs]
  rw [show (fun x ↦ ENNReal.ofReal (symmetricParetoPDFReal α x)) =
      fun x ↦ (1 / 2 : ENNReal) * paretoPDF 1 (1 / α) x
        + (1 / 2 : ENNReal) * paretoPDF 1 (1 / α) (-x) by
      funext x
      exact ofReal_symmetricParetoPDFReal_eq α x]
  have hadd :
      ∫⁻ x in s, (1 / 2 : ENNReal) * paretoPDF 1 (1 / α) x +
          (1 / 2 : ENNReal) * paretoPDF 1 (1 / α) (-x) ∂volume =
        ∫⁻ x in s, (1 / 2 : ENNReal) * paretoPDF 1 (1 / α) x ∂volume +
          ∫⁻ x in s, (1 / 2 : ENNReal) * paretoPDF 1 (1 / α) (-x) ∂volume := by
    simpa using
      (lintegral_add_right
        (μ := volume.restrict s)
        (f := fun x : ℝ ↦ (1 / 2 : ENNReal) * paretoPDF 1 (1 / α) x)
        (g := fun x : ℝ ↦ (1 / 2 : ENNReal) * paretoPDF 1 (1 / α) (-x))
        hhalf_pareto_reflect_meas)
  have hbase_apply :
      ((1 / 2 : ENNReal) • paretoMeasure 1 (1 / α)) s =
        (1 / 2 : ENNReal) * ∫⁻ x in s, paretoPDF 1 (1 / α) x ∂volume := by
    rw [Measure.coe_smul, Pi.smul_apply, smul_eq_mul, paretoMeasure, withDensity_apply _ hs]
  have hmap_apply :
      ((1 / 2 : ENNReal) • (paretoMeasure 1 (1 / α)).map (fun x : ℝ ↦ -x)) s =
        (1 / 2 : ENNReal) * ∫⁻ x in s, paretoPDF 1 (1 / α) (-x) ∂volume := by
    rw [Measure.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Measure.map_apply (by fun_prop) hs, paretoMeasure]
    rw [withDensity_apply _ ((by fun_prop : Measurable (fun x : ℝ ↦ -x)) hs)]
    rw [lintegral_preimage_neg_eq (f := paretoPDF 1 (1 / α)) hpareto_meas hs]
  calc
    ∫⁻ x in s, (1 / 2 : ENNReal) * paretoPDF 1 (1 / α) x +
        (1 / 2 : ENNReal) * paretoPDF 1 (1 / α) (-x) ∂volume
      = (1 / 2 : ENNReal) * ∫⁻ x in s, paretoPDF 1 (1 / α) x ∂volume +
          (1 / 2 : ENNReal) * ∫⁻ x in s, paretoPDF 1 (1 / α) (-x) ∂volume := by
            rw [hadd]
            rw [lintegral_const_mul _ hpareto_meas]
            rw [lintegral_const_mul _ hpareto_reflect_meas]
    _ = ((1 / 2 : ENNReal) • paretoMeasure 1 (1 / α)) s +
          ((1 / 2 : ENNReal) • (paretoMeasure 1 (1 / α)).map (fun x : ℝ ↦ -x)) s := by
            rw [hbase_apply, hmap_apply]
    _ = ((1 / 2 : ENNReal) • paretoMeasure 1 (1 / α) +
          (1 / 2 : ENNReal) • (paretoMeasure 1 (1 / α)).map (fun x : ℝ ↦ -x)) s := by
            rw [Measure.add_apply]

-- Proof sketch: rewrite `symmetricParetoMeasure α` using
-- `symmetricParetoMeasure_eq_average`, then combine
-- `isProbabilityMeasure_paretoMeasure 1 (1 / α)` with the preserved total mass under reflection.
/-- For `α > 0`, the symmetric Pareto law has total mass `1`. -/
theorem isProbabilityMeasure_symmetricParetoMeasure (α : ℝ) (hα0 : 0 < α) :
    IsProbabilityMeasure (symmetricParetoMeasure α) where
  measure_univ := by
    have hpareto_univ : (paretoMeasure 1 (1 / α)) Set.univ = 1 :=
      (isProbabilityMeasure_paretoMeasure zero_lt_one (one_div_pos.mpr hα0)).measure_univ
    have hmap_univ :
        (paretoMeasure 1 (1 / α)).map (fun x : ℝ ↦ -x) Set.univ = 1 := by
      rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]
      exact hpareto_univ
    -- The symmetrized law is the average of two probability measures.
    calc
      symmetricParetoMeasure α Set.univ
          = ((1 / 2 : ENNReal) • paretoMeasure 1 (1 / α) +
              (1 / 2 : ENNReal) • (paretoMeasure 1 (1 / α)).map (fun x : ℝ ↦ -x)) Set.univ := by
                rw [symmetricParetoMeasure_eq_average α]
      _ = (1 / 2 : ENNReal) * (paretoMeasure 1 (1 / α)) Set.univ +
            (1 / 2 : ENNReal) * ((paretoMeasure 1 (1 / α)).map (fun x : ℝ ↦ -x)) Set.univ := by
              simp [Measure.add_apply, smul_eq_mul]
      _ = (1 / 2 : ENNReal) * 1 + (1 / 2 : ENNReal) * 1 := by rw [hpareto_univ, hmap_univ]
      _ = 1 := by
            simpa using ENNReal.inv_two_add_inv_two

/-- The symmetric Pareto law is a probability measure when its parameter is positive. -/
instance instIsProbabilityMeasureSymmetricParetoMeasure (α : ℝ) [Fact (0 < α)] :
    IsProbabilityMeasure (symmetricParetoMeasure α) :=
  isProbabilityMeasure_symmetricParetoMeasure α Fact.out

/-- The second moment of `paretoMeasure 1 (1 / α)` is
`1 / (1 - 2 * α)` when `0 < α < 1 / 2`. -/
private lemma integral_sq_paretoMeasure_one_inv (α : ℝ) (hα0 : 0 < α) (hα_half : α < 1 / 2) :
    ∫ x, x ^ 2 ∂paretoMeasure 1 (1 / α) = 1 / (1 - 2 * α) := by
  have hshape_pos : 0 < 1 / α := one_div_pos.mpr hα0
  have hExp : 1 - 1 / α < -1 := by
    have htwo : (2 : ℝ) < 1 / α := by
      rw [_root_.lt_div_iff₀ hα0]
      linarith
    linarith
  have hpareto_meas : Measurable (paretoPDF 1 (1 / α)) :=
    (measurable_paretoPDFReal 1 (1 / α)).ennreal_ofReal
  have hIntegrand :
      (fun x : ℝ ↦ (paretoPDF 1 (1 / α) x).toReal • x ^ 2) =
        Set.indicator (Set.Ici (1 : ℝ)) (fun x : ℝ ↦ (1 / α) * x ^ (1 - 1 / α)) := by
    funext x
    by_cases hx : 1 ≤ x
    · have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have hxmem : x ∈ Set.Ici (1 : ℝ) := hx
      rw [paretoPDF_of_le hx, ENNReal.toReal_ofReal]
      · rw [smul_eq_mul, Set.indicator_of_mem hxmem]
        have hxpow : x ^ (2 : ℕ) = x ^ (2 : ℝ) := by
          exact (Real.rpow_natCast x 2).symm
        have hrpow : x ^ (-(1 / α + 1)) * x ^ (2 : ℝ) = x ^ (1 - 1 / α) := by
          rw [← Real.rpow_add hx0]
          congr 1
          ring
        rw [hxpow]
        calc
          ((1 / α) * 1 ^ (1 / α) * x ^ (-(1 / α + 1))) * x ^ (2 : ℝ)
              = (1 / α) * (x ^ (-(1 / α + 1)) * x ^ (2 : ℝ)) := by
                  simp [Real.one_rpow, mul_left_comm, mul_comm]
          _ = (1 / α) * x ^ (1 - 1 / α) := by rw [hrpow]
      · positivity
    · have hxmem : x ∉ Set.Ici (1 : ℝ) := hx
      rw [paretoPDF_of_lt (lt_of_not_ge hx), ENNReal.toReal_zero, zero_smul,
        Set.indicator_of_notMem hxmem]
  -- Convert the density integral to a scalar multiple of a power integral on `(1, ∞)`.
  rw [paretoMeasure,
    integral_withDensity_eq_integral_toReal_smul
      hpareto_meas
      (by
        filter_upwards with x
        simp [paretoPDF]),
    hIntegrand, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_Ioi_rpow_of_lt hExp zero_lt_one]
  have hden : 2 - 1 / α ≠ 0 := by
    linarith
  field_simp [hα0.ne', hden]
  have hrewrite : -(α - 1 + α) = 1 - α * 2 := by ring
  rw [Real.one_rpow, one_div, neg_inv]
  simpa using congrArg Inv.inv hrewrite

/-- The symmetric Pareto law has the same second moment as the base
Pareto law because `x ↦ x ^ 2` is even. -/
lemma integral_sq_symmetricParetoMeasure (α : ℝ) (hα0 : 0 < α) (hα_half : α < 1 / 2) :
    ∫ x, x ^ 2 ∂symmetricParetoMeasure α = 1 / (1 - 2 * α) := by
  let μ : Measure ℝ := paretoMeasure 1 (1 / α)
  have hsq :
      ∫ x, x ^ 2 ∂μ = 1 / (1 - 2 * α) :=
    integral_sq_paretoMeasure_one_inv α hα0 hα_half
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hsq]
    have hpos : 0 < 1 / (1 - 2 * α) := by
      have : 0 < 1 - 2 * α := by linarith
      positivity
    exact ne_of_gt hpos
  have hsq_map_int : Integrable (fun x : ℝ ↦ x ^ 2) (μ.map (fun x ↦ -x)) := by
    have hsq_comp : Integrable ((fun x : ℝ ↦ x ^ 2) ∘ fun x : ℝ ↦ -x) μ := by
      simpa [Function.comp_def, sq] using hsq_int
    exact (integrable_map_equiv (μ := μ) (MeasurableEquiv.neg ℝ) (fun x : ℝ ↦ x ^ 2)).2 hsq_comp
  have hsq_map :
      ∫ x, x ^ 2 ∂μ.map (fun x : ℝ ↦ -x) = ∫ x, x ^ 2 ∂μ := by
    have hmap_raw :
        ∫ x, x ^ 2 ∂Measure.map Neg.neg μ = ∫ x, (-x) ^ 2 ∂μ := by
      exact integral_map_equiv (μ := μ) (MeasurableEquiv.neg ℝ) (fun x : ℝ ↦ x ^ 2)
    calc
      ∫ x, x ^ 2 ∂μ.map (fun x : ℝ ↦ -x) = ∫ x, x ^ 2 ∂Measure.map Neg.neg μ := by rfl
      _ = ∫ x, (-x) ^ 2 ∂μ := hmap_raw
      _ = ∫ x, x ^ 2 ∂μ := by simp [sq]
  -- Rewrite the symmetric law as the average of the base law and its reflection.
  calc
    ∫ x, x ^ 2 ∂symmetricParetoMeasure α
        = ∫ x, x ^ 2 ∂((1 / 2 : ℝ≥0∞) • μ + (1 / 2 : ℝ≥0∞) • μ.map (fun x : ℝ ↦ -x)) := by
            rw [symmetricParetoMeasure_eq_average α]
    _ =
        ∫ x, x ^ 2 ∂((1 / 2 : ℝ≥0∞) • μ) +
          ∫ x, x ^ 2 ∂((1 / 2 : ℝ≥0∞) • μ.map (fun x : ℝ ↦ -x)) := by
          exact integral_add_measure
            (hsq_int.smul_measure (by simp : (1 / 2 : ℝ≥0∞) ≠ ∞))
            (hsq_map_int.smul_measure (by simp : (1 / 2 : ℝ≥0∞) ≠ ∞))
    _ = (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ + (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂μ.map (fun x : ℝ ↦ -x) := by
          rw [integral_smul_measure, integral_smul_measure]
          simp
    _ = (1 / 2 : ℝ) * (1 / (1 - 2 * α)) + (1 / 2 : ℝ) * (1 / (1 - 2 * α)) := by
          simp [hsq, hsq_map]
    _ = 1 / (1 - 2 * α) := by ring

/-- The identity map belongs to `L²` for the symmetric Pareto law when
`0 < α < 1 / 2`. -/
lemma memLp_two_id_symmetricParetoMeasure (α : ℝ) (hα0 : 0 < α) (hα_half : α < 1 / 2) :
    MemLp id 2 (symmetricParetoMeasure α) := by
  -- The positive second moment provides the required `L²` integrability.
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 <| Integrable.of_integral_ne_zero ?_
  rw [show (∫ x, id x ^ 2 ∂symmetricParetoMeasure α) =
      ∫ x, x ^ 2 ∂symmetricParetoMeasure α by rfl]
  rw [integral_sq_symmetricParetoMeasure α hα0 hα_half]
  have hpos : 0 < 1 / (1 - 2 * α) := by
    have : 0 < 1 - 2 * α := by linarith
    positivity
  exact ne_of_gt hpos

-- Proof sketch: symmetry makes the first moment vanish. For the second moment, reduce to
-- `2 * ∫_[1,∞) (2 α)⁻¹ x^(1 - 1 / α) dx`, which converges exactly when `α < 1 / 2` and evaluates
-- to `1 / (1 - 2 α)`.
/-- The symmetric Pareto law is centered and has variance `1 / (1 - 2 α)` whenever `0 < α <
1 / 2`. -/
theorem symmetricParetoMeasure_mean_variance (α : ℝ) (hα0 : 0 < α) (hα_half : α < 1 / 2) :
    (∫ x, x ∂symmetricParetoMeasure α) = 0 ∧
      Var[id; symmetricParetoMeasure α] = 1 / (1 - 2 * α) := by
  let μ : Measure ℝ := paretoMeasure 1 (1 / α)
  have hμ_sq :
      ∫ x, x ^ 2 ∂μ = 1 / (1 - 2 * α) :=
    integral_sq_paretoMeasure_one_inv α hα0 hα_half
  have hμ_memLp : MemLp id 2 μ := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).2 <| Integrable.of_integral_ne_zero ?_
    rw [show (∫ x, id x ^ 2 ∂μ) = ∫ x, x ^ 2 ∂μ by rfl]
    rw [hμ_sq]
    have hpos : 0 < 1 / (1 - 2 * α) := by
      have : 0 < 1 - 2 * α := by linarith
      positivity
    exact ne_of_gt hpos
  have hμ_univ : μ Set.univ = 1 :=
    (isProbabilityMeasure_paretoMeasure zero_lt_one (one_div_pos.mpr hα0)).measure_univ
  have hμ_finite : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  have hμ_int : Integrable id μ :=
    @MemLp.integrable _ _ _ _ _ _ _ one_le_two _ hμ_finite hμ_memLp
  have hμ_map_int : Integrable id (μ.map (fun x ↦ -x)) := by
    have hμ_neg_int : Integrable (fun x : ℝ ↦ -x) μ := hμ_int.neg
    have hμ_comp_int : Integrable (id ∘ fun x : ℝ ↦ -x) μ := by
      simpa [Function.comp_def] using hμ_neg_int
    exact (integrable_map_equiv (μ := μ) (MeasurableEquiv.neg ℝ) id).2 hμ_comp_int
  have hmean :
      (∫ x, x ∂symmetricParetoMeasure α) = 0 := by
    have hmap_mean :
        ∫ x, x ∂μ.map (fun x : ℝ ↦ -x) = -∫ x, x ∂μ := by
      calc
        ∫ x, x ∂μ.map (fun x : ℝ ↦ -x) = ∫ x, -x ∂μ := by
          simpa using (integral_map_equiv (μ := μ) (MeasurableEquiv.neg ℝ) id)
        _ = -∫ x, x ∂μ := by rw [integral_neg]
    -- The reflected component contributes the negative of the original mean.
    calc
      ∫ x, x ∂symmetricParetoMeasure α
          = ∫ x, x ∂((1 / 2 : ℝ≥0∞) • μ + (1 / 2 : ℝ≥0∞) • μ.map (fun x : ℝ ↦ -x)) := by
              rw [symmetricParetoMeasure_eq_average α]
      _ = ∫ x, x ∂((1 / 2 : ℝ≥0∞) • μ) + ∫ x, x ∂((1 / 2 : ℝ≥0∞) • μ.map (fun x : ℝ ↦ -x)) := by
            exact integral_add_measure
              (hμ_int.smul_measure (by simp : (1 / 2 : ℝ≥0∞) ≠ ∞))
              (hμ_map_int.smul_measure (by simp : (1 / 2 : ℝ≥0∞) ≠ ∞))
      _ = (1 / 2 : ℝ) * ∫ x, x ∂μ + (1 / 2 : ℝ) * ∫ x, x ∂μ.map (fun x : ℝ ↦ -x) := by
            rw [integral_smul_measure, integral_smul_measure]
            simp
      _ = 0 := by rw [hmap_mean]; ring
  constructor
  · exact hmean
  · -- With zero mean, the variance equals the second moment.
    rw [variance_eq_integral (show AEMeasurable (id : ℝ → ℝ) _ from measurable_id.aemeasurable)]
    change (∫ x, (x - (∫ y, y ∂symmetricParetoMeasure α)) ^ 2 ∂symmetricParetoMeasure α) = _
    simpa only [hmean, sub_zero] using integral_sq_symmetricParetoMeasure α hα0 hα_half

-- Proof sketch: transport the expectation and variance identities from the pushforward law
-- `P.map X = symmetricParetoMeasure α` using `hX`, then apply
-- `symmetricParetoMeasure_mean_variance`.
/-- If a real random variable has distribution with density
`x ↦ (2 α)⁻¹ |x|^(-1 - 1 / α) 1_{|x| ≥ 1}` for some `0 < α < 1 / 2`, then it has mean `0` and
variance `1 / (1 - 2 α)`. -/
theorem HasLaw.symmetricPareto_mean_variance
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (α : ℝ) (hα0 : 0 < α) (hα_half : α < 1 / 2)
    (hX : HasLaw X (symmetricParetoMeasure α) P) :
    P[X] = 0 ∧ Var[X; P] = 1 / (1 - 2 * α) := by
  obtain ⟨hmean, hvar⟩ := symmetricParetoMeasure_mean_variance α hα0 hα_half
  -- Transport expectation and variance through the law equality.
  constructor
  · rw [hX.integral_eq, hmean]
  · rw [hX.variance_eq, hvar]


universe u

/-- On the positive tail `(1, ∞)`, multiplying the inverse-cube-tail
density by `x^2` leaves the harmonic kernel `x⁻¹`. -/
private lemma inverseCubeTail_sqDensity_eq_invOnIoi :
    Set.EqOn
      (fun x : ℝ ↦ x ^ (2 : ℕ) *
        (ENNReal.ofReal (symmetricParetoPDFReal (1 / 2) x)).toReal)
      (fun x : ℝ ↦ x⁻¹)
      (Set.Ioi 1) := by
  intro x hx
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hx1 : 1 ≤ |x| := by
    simpa [abs_of_pos hx0] using le_of_lt hx
  have hDensity :
      (ENNReal.ofReal (symmetricParetoPDFReal (1 / 2) x)).toReal = (x ^ (3 : ℕ))⁻¹ := by
    rw [symmetricParetoPDFReal_eq (1 / 2) x]
    have hx1' : 1 ≤ x := le_of_lt hx
    have hpow_nonneg : 0 ≤ x ^ (-1 - 2 : ℝ) := by positivity
    have hpow :
        x ^ (-1 - 2 : ℝ) = (x ^ (3 : ℕ))⁻¹ := by
      calc
        x ^ (-1 - 2 : ℝ) = x ^ (-(3 : ℝ)) := by norm_num
        _ = (x ^ (3 : ℝ))⁻¹ := by rw [Real.rpow_neg (le_of_lt hx0)]
        _ = (x ^ (3 : ℕ))⁻¹ := by simp
    simp [hx1', abs_of_pos hx0]
    rw [ENNReal.toReal_ofReal hpow_nonneg, hpow]
  have hx_ne : x ≠ 0 := ne_of_gt hx0
  calc
    x ^ (2 : ℕ) * (ENNReal.ofReal (symmetricParetoPDFReal (1 / 2) x)).toReal
        = x ^ (2 : ℕ) * (x ^ (3 : ℕ))⁻¹ := by rw [hDensity]
    _ = x⁻¹ := by
          field_simp [hx_ne]

/-- The square truncated to `[-R, R]` is integrable under the
one-sided shape-`2` Pareto law. -/
private lemma integrable_paretoShapeTwo_truncatedSquare (R : ℝ) :
    Integrable
      (Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)))
      (paretoMeasure 1 2) := by
  have hprob : IsProbabilityMeasure (paretoMeasure 1 2) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two
  have hfinite : IsFiniteMeasure (paretoMeasure 1 2) :=
    ⟨by rw [hprob.measure_univ]; exact ENNReal.one_lt_top⟩
  have hmeas :
      Measurable (Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ))) := by
    exact (measurable_id.pow_const 2).indicator measurableSet_Icc
  -- Proof comment: on `[-R, R]` the truncated square is bounded by the constant `R²`.
  refine @Integrable.of_bound (α := ℝ) (E := ℝ) (μ := _) (f := _) _ _ hfinite
    hmeas.aestronglyMeasurable (R ^ (2 : ℕ)) ?_
  filter_upwards with x
  by_cases hx : x ∈ Set.Icc (-R) R
  · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
    nlinarith [hx.1, hx.2]
  · rw [Set.indicator_of_notMem hx]
    simpa using (show (0 : ℝ) ≤ R ^ (2 : ℕ) by positivity)

/-- The square truncated to `[-R, R]` is integrable under the
inverse-cube-tail law. -/
private lemma integrable_inverseCubeTail_truncatedSquare (R : ℝ) :
    Integrable
      (Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)))
      (symmetricParetoMeasure (1 / 2)) := by
  have hprob : IsProbabilityMeasure (symmetricParetoMeasure (1 / 2)) :=
    isProbabilityMeasure_symmetricParetoMeasure (1 / 2) (by norm_num)
  have hfinite : IsFiniteMeasure (symmetricParetoMeasure (1 / 2)) :=
    ⟨by rw [hprob.measure_univ]; exact ENNReal.one_lt_top⟩
  have hmeas :
      Measurable (Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ))) := by
    exact (measurable_id.pow_const 2).indicator measurableSet_Icc
  -- Proof comment: the same bounded-support argument works because the inverse-cube-tail law is
  -- also a probability measure.
  refine @Integrable.of_bound (α := ℝ) (E := ℝ) (μ := _) (f := _) _ _ hfinite
    hmeas.aestronglyMeasurable (R ^ (2 : ℕ)) ?_
  filter_upwards with x
  by_cases hx : x ∈ Set.Icc (-R) R
  · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
    nlinarith [hx.1, hx.2]
  · rw [Set.indicator_of_notMem hx]
    simpa using (show (0 : ℝ) ≤ R ^ (2 : ℕ) by positivity)

/-- The one-sided Pareto law `paretoMeasure 1 2` has tail mass
`R⁻²` on `(R, ∞)`. -/
private lemma paretoMeasure_shapeTwo_Ioi (R : ℝ) (hR : 1 ≤ R) :
    paretoMeasure 1 2 (Set.Ioi R) = ENNReal.ofReal ((R⁻¹) ^ (2 : ℕ)) := by
  have hprob : IsProbabilityMeasure (paretoMeasure 1 2) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two
  have hfinite : IsFiniteMeasure (paretoMeasure 1 2) :=
    ⟨by rw [hprob.measure_univ]; exact ENNReal.one_lt_top⟩
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  rw [← ENNReal.ofReal_toReal (@measure_lt_top _ _ (paretoMeasure 1 2) hfinite (Set.Ioi R)).ne]
  refine congrArg ENNReal.ofReal ?_
  rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi]
  change (∫⁻ a in Set.Ioi R, ENNReal.ofReal (paretoPDFReal 1 2 a) ∂volume).toReal = (R⁻¹) ^ (2 : ℕ)
  have hnonneg :
      0 ≤ᵐ[volume.restrict (Set.Ioi R)] fun x : ℝ ↦ paretoPDFReal 1 2 x := by
    exact Filter.Eventually.of_forall fun x ↦ paretoPDFReal_nonneg zero_le_one zero_le_two x
  have hmeasR : AEStronglyMeasurable (paretoPDFReal 1 2) (volume.restrict (Set.Ioi R)) :=
    (measurable_paretoPDFReal 1 2).aestronglyMeasurable
  rw [← integral_eq_lintegral_of_nonneg_ae hnonneg hmeasR]
  have hkernel :
      ∫ x in Set.Ioi R, paretoPDFReal 1 2 x ∂volume =
        ∫ x in Set.Ioi R, (2 : ℝ) * x ^ (-(3 : ℝ)) ∂volume := by
    -- Proof comment: on `(R, ∞)` with `R ≥ 1`, the Pareto density is the explicit `2 x⁻³`
    -- kernel.
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx1 : 1 ≤ x := le_trans hR (le_of_lt hx)
    rw [paretoPDFReal, ite_eq_left hx1]
    norm_num
  rw [hkernel, integral_const_mul, integral_Ioi_rpow_of_lt (a := -3) (by norm_num) hR0]
  calc
    (2 : ℝ) * (-R ^ ((-3 : ℝ) + 1) / ((-3 : ℝ) + 1)) = R ^ (-(2 : ℝ)) := by
      ring
    _ = (R⁻¹) ^ (2 : ℕ) := by
          rw [Real.rpow_neg (le_of_lt hR0)]
          have hpow : R ^ (2 : ℝ) = (R ^ (2 : ℕ) : ℝ) := by
            simp
          rw [hpow, inv_pow]

/-- For `R ≥ 1`, the inverse-cube-tail law has exact tail mass `R⁻²` outside
`[-R, R]`. -/
lemma symmetricPareto_half_tailMass (R : ℝ) (hR : 1 ≤ R) :
    symmetricParetoMeasure (1 / 2) {x : ℝ | R < |x|} = ENNReal.ofReal ((R⁻¹) ^ (2 : ℕ)) := by
  let s : Set ℝ := {x : ℝ | R < |x|}
  have hs : MeasurableSet s := by
    exact measurableSet_lt measurable_const continuous_abs.measurable
  have hbase :
      paretoMeasure 1 2 s = ENNReal.ofReal ((R⁻¹) ^ (2 : ℕ)) := by
    rw [paretoMeasure, withDensity_apply _ hs]
    -- Proof comment: the one-sided Pareto law charges only the positive half-line, so the shell
    -- event reduces to `(R, ∞)`.
    calc
      ∫⁻ x in s, paretoPDF 1 2 x ∂volume
          = ∫⁻ x, Set.indicator (Set.Ioi R) (paretoPDF 1 2) x ∂volume := by
            rw [← lintegral_indicator hs]
            refine lintegral_congr_ae <| Filter.Eventually.of_forall fun x ↦ ?_
            by_cases hsx : x ∈ s
            · by_cases hxR : x ∈ Set.Ioi R
              · simp [hsx, hxR]
              · have hx_nonpos : x ≤ 0 := by
                  by_contra hx_pos
                  have hx_pos' : 0 < x := lt_of_not_ge hx_pos
                  have hx_mem : x ∈ Set.Ioi R := by
                    simpa [s, Set.mem_Ioi, abs_of_pos hx_pos'] using hsx
                  exact hxR hx_mem
                have hxlt1 : x < 1 := lt_of_le_of_lt hx_nonpos zero_lt_one
                simp [hsx, hxR, paretoPDF_of_lt hxlt1]
            · have hxR : x ∉ Set.Ioi R := by
                intro hxR
                exact hsx <| by
                  have hxR' : R < x := hxR
                  have hx_pos : 0 < x := by linarith
                  simpa [s, Set.mem_Ioi, abs_of_pos hx_pos] using hxR'
              simp [hxR, hsx]
      _ = ∫⁻ x in Set.Ioi R, paretoPDF 1 2 x ∂volume := by
            rw [lintegral_indicator measurableSet_Ioi]
      _ = paretoMeasure 1 2 (Set.Ioi R) := by
            rw [paretoMeasure, withDensity_apply _ measurableSet_Ioi]
      _ = ENNReal.ofReal ((R⁻¹) ^ (2 : ℕ)) := paretoMeasure_shapeTwo_Ioi R hR
  have hmap :
      ((paretoMeasure 1 2).map (fun x ↦ -x)) s = paretoMeasure 1 2 s := by
    -- Proof comment: the shell event is invariant under reflection.
    rw [Measure.map_apply (by fun_prop) hs]
    congr 1
    ext x
    simp [s, abs_neg]
  -- Proof comment: both halves of the symmetrized measure contribute the same shell mass.
  calc
    symmetricParetoMeasure (1 / 2) s
        = ((1 / 2 : ENNReal) • paretoMeasure 1 2 +
            (1 / 2 : ENNReal) • (paretoMeasure 1 2).map (fun x ↦ -x)) s := by
              rw [symmetricParetoMeasure_eq_average]
              norm_num
    _ = (1 / 2 : ENNReal) * paretoMeasure 1 2 s +
          (1 / 2 : ENNReal) * ((paretoMeasure 1 2).map (fun x ↦ -x) s) := by
            simp [Measure.add_apply, smul_eq_mul]
    _ = (1 / 2 : ENNReal) * paretoMeasure 1 2 s + (1 / 2 : ENNReal) * paretoMeasure 1 2 s := by
          rw [hmap]
    _ = paretoMeasure 1 2 s := by
          have hhalf : (1 / 2 : ENNReal) + 1 / 2 = 1 := by
            simpa using ENNReal.inv_two_add_inv_two
          rw [← add_mul, hhalf, one_mul]
    _ = ENNReal.ofReal ((R⁻¹) ^ (2 : ℕ)) := hbase

/-- The truncated second moment of `paretoMeasure 1 2` on `[-R, R]`
equals `2 log R`. -/
private lemma paretoMeasure_shapeTwo_truncatedSecondMoment (R : ℝ) (hR : 1 ≤ R) :
    ∫ x in Set.Icc (-R) R, x ^ (2 : ℕ) ∂paretoMeasure 1 2 = 2 * Real.log R := by
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hpareto_meas : Measurable (paretoPDF 1 2) := by
    exact (measurable_paretoPDFReal 1 2).ennreal_ofReal
  have hkernel :
      (fun x : ℝ ↦
        (paretoPDF 1 2 x).toReal •
          Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) x) =
        Set.indicator (Set.Icc (1 : ℝ) R) (fun x : ℝ ↦ (2 : ℝ) * x⁻¹) := by
    -- Proof comment: on `[1, R]` the shape-`2` Pareto density is `2 * x⁻³`, so multiplying by
    -- `x²` leaves the harmonic kernel `2 / x`; away from that interval one side vanishes.
    funext x
    by_cases hx : x ∈ Set.Icc (1 : ℝ) R
    · have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
      have hx_ne : x ≠ 0 := ne_of_gt hx0
      have hsupport : x ∈ Set.Icc (-R) R := by
        constructor
        · linarith
        · exact hx.2
      rw [Set.indicator_of_mem hsupport, Set.indicator_of_mem hx, smul_eq_mul]
      rw [paretoPDF_of_le hx.1, ENNReal.toReal_ofReal]
      · have hxpow_base :
            x ^ (-(2 + 1 : ℝ)) * x ^ (2 : ℕ) = x⁻¹ := by
          rw [show x ^ (2 : ℕ) = x ^ (2 : ℝ) by exact (Real.rpow_natCast x 2).symm]
          calc
            x ^ (-(2 + 1 : ℝ)) * x ^ (2 : ℝ) = x ^ (-(1 : ℝ)) := by
              rw [← Real.rpow_add hx0]
              congr 1
              ring
            _ = x⁻¹ := by
              rw [Real.rpow_neg (le_of_lt hx0)]
              simp
        have hxpow : x ^ (-1 + -2 : ℝ) * x ^ (2 : ℕ) = x⁻¹ := by
          simpa using hxpow_base
        have hxpow' : x ^ (2 : ℕ) * x ^ (-1 + -2 : ℝ) = x⁻¹ := by
          calc
            x ^ (2 : ℕ) * x ^ (-1 + -2 : ℝ) = x ^ (-1 + -2 : ℝ) * x ^ (2 : ℕ) := by ring
            _ = x⁻¹ := hxpow
        simpa [mul_assoc, mul_left_comm, mul_comm] using congrArg (fun t : ℝ ↦ 2 * t) hxpow'
      · positivity
    · have hx_split : x < 1 ∨ R < x := by
        by_cases hx1 : x < 1
        · exact Or.inl hx1
        · have hx1' : 1 ≤ x := le_of_not_gt hx1
          have hxR : ¬ x ≤ R := fun hxR ↦ hx ⟨hx1', hxR⟩
          exact Or.inr (lt_of_not_ge hxR)
      rcases hx_split with hx_lt1 | hRx
      · by_cases hsupport : x ∈ Set.Icc (-R) R
        · rw [Set.indicator_of_mem hsupport, Set.indicator_of_notMem hx, smul_eq_mul,
            paretoPDF_of_lt hx_lt1, ENNReal.toReal_zero]
          simp
        · rw [Set.indicator_of_notMem hsupport, Set.indicator_of_notMem hx]
          simp
      · have hsupport : x ∉ Set.Icc (-R) R := fun hsupport ↦ not_lt_of_ge hsupport.2 hRx
        rw [Set.indicator_of_notMem hsupport, Set.indicator_of_notMem hx]
        simp
  rw [← integral_indicator measurableSet_Icc]
  calc
    ∫ x, Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) x ∂paretoMeasure 1 2
        = ∫ x,
            (paretoPDF 1 2 x).toReal •
              Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) x ∂volume := by
            rw [paretoMeasure]
            simpa [smul_eq_mul] using
              (integral_withDensity_eq_integral_toReal_smul
                hpareto_meas
                (by
                  filter_upwards with x
                  simp [paretoPDF])
                (fun x : ℝ ↦ Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) x))
    _ = ∫ x, Set.indicator (Set.Icc (1 : ℝ) R) (fun x : ℝ ↦ (2 : ℝ) * x⁻¹) x ∂volume := by
          rw [hkernel]
    _ = ∫ x in Set.Icc (1 : ℝ) R, (2 : ℝ) * x⁻¹ ∂volume := by
          rw [integral_indicator measurableSet_Icc]
    _ = ∫ x in Set.Ioc (1 : ℝ) R, (2 : ℝ) * x⁻¹ ∂volume := by
          rw [integral_Icc_eq_integral_Ioc]
    _ = ∫ x in (1 : ℝ)..R, (2 : ℝ) * x⁻¹ := by
          rw [← intervalIntegral.integral_of_le hR]
    _ = 2 * ∫ x in (1 : ℝ)..R, x⁻¹ := by
          rw [intervalIntegral.integral_const_mul]
    _ = 2 * Real.log R := by
          rw [integral_inv_of_pos zero_lt_one hR0]
          simp

/-- For `R ≥ 1`, the truncated second moment of the inverse-cube-tail law on
`[-R, R]` is exactly `2 log R`. -/
lemma symmetricPareto_half_truncatedSecondMoment (R : ℝ) (hR : 1 ≤ R) :
    ∫ x in Set.Icc (-R) R, x ^ (2 : ℕ) ∂symmetricParetoMeasure (1 / 2) = 2 * Real.log R := by
  let μ : Measure ℝ := paretoMeasure 1 2
  let g : ℝ → ℝ := Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ))
  rw [← integral_indicator measurableSet_Icc]
  have hg_int : Integrable g μ := by
    simpa [g, μ] using integrable_paretoShapeTwo_truncatedSquare R
  have hbase : ∫ x, g x ∂μ = 2 * Real.log R := by
    calc
      ∫ x, g x ∂μ = ∫ x in Set.Icc (-R) R, x ^ (2 : ℕ) ∂μ := by
        simpa [g] using
          (integral_indicator (μ := μ) (f := fun x : ℝ ↦ x ^ (2 : ℕ)) measurableSet_Icc)
      _ = 2 * Real.log R := by simpa [μ] using paretoMeasure_shapeTwo_truncatedSecondMoment R hR
  have hg_comp :
      Integrable (g ∘ fun x : ℝ ↦ -x) μ := by
    -- Proof comment: the truncation interval is symmetric and `x ↦ x²` is even, so composing
    -- with reflection does not change the truncated square.
    have hg_even : (g ∘ fun x : ℝ ↦ -x) = g := by
      funext x
      dsimp [g]
      by_cases hx : x ∈ Set.Icc (-R) R
      · have hnegx : -x ∈ Set.Icc (-R) R := by
          constructor <;> linarith [hx.1, hx.2]
        simp [hx, hnegx, sq]
      · have hnegx : -x ∉ Set.Icc (-R) R := by
          intro hnegx
          apply hx
          constructor <;> linarith [hnegx.1, hnegx.2]
        simp [hx, hnegx]
    rw [hg_even]
    exact hg_int
  have hg_map_int : Integrable g (μ.map (fun x : ℝ ↦ -x)) := by
    exact (integrable_map_equiv (μ := μ) (MeasurableEquiv.neg ℝ) g).2 hg_comp
  have hg_map :
      ∫ x, g x ∂μ.map (fun x : ℝ ↦ -x) = ∫ x, g x ∂μ := by
    calc
      ∫ x, g x ∂μ.map (fun x : ℝ ↦ -x) = ∫ x, g (-x) ∂μ := by
            simpa [μ, g] using (integral_map_equiv (μ := μ) (MeasurableEquiv.neg ℝ) g)
      _ = ∫ x, g x ∂μ := by
            refine integral_congr_ae <| Filter.Eventually.of_forall fun x ↦ ?_
            dsimp [g]
            by_cases hx : x ∈ Set.Icc (-R) R
            · have hnegx : -x ∈ Set.Icc (-R) R := by
                constructor <;> linarith [hx.1, hx.2]
              simp [hx, hnegx, sq]
            · have hnegx : -x ∉ Set.Icc (-R) R := by
                intro hnegx
                apply hx
                constructor <;> linarith [hnegx.1, hnegx.2]
              simp [hx, hnegx]
  -- Proof comment: rewrite the inverse-cube-tail law as the average of the one-sided Pareto law
  -- and its reflection, then use the evenness of the truncated square.
  calc
    ∫ x, Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) x
        ∂symmetricParetoMeasure (1 / 2)
        = ∫ x, g x ∂symmetricParetoMeasure (1 / 2) := by
            rfl
    _
        = ∫ x, g x ∂((1 / 2 : ENNReal) • μ + (1 / 2 : ENNReal) • μ.map (fun x ↦ -x)) := by
            rw [symmetricParetoMeasure_eq_average]
            norm_num [μ]
    _ = ∫ x, g x ∂((1 / 2 : ENNReal) • μ) + ∫ x, g x ∂((1 / 2 : ENNReal) • μ.map (fun x ↦ -x)) := by
          exact integral_add_measure
            (hg_int.smul_measure (by simp : (1 / 2 : ENNReal) ≠ ∞))
            (hg_map_int.smul_measure (by simp : (1 / 2 : ENNReal) ≠ ∞))
    _ = (1 / 2 : ℝ) * ∫ x, g x ∂μ + (1 / 2 : ℝ) * ∫ x, g x ∂μ.map (fun x ↦ -x) := by
          rw [integral_smul_measure, integral_smul_measure]
          simp
    _ = (1 / 2 : ℝ) * (2 * Real.log R) + (1 / 2 : ℝ) * (2 * Real.log R) := by
          rw [hg_map, hbase]
    _ = 2 * Real.log R := by ring

/-- For `1 ≤ r ≤ R`, the inverse-cube-tail truncated second moment on the shell
`{x | r < |x| ∧ |x| ≤ R}` is the logarithmic gap `2 (log R - log r)`. -/
lemma symmetricPareto_half_shellSecondMoment (r R : ℝ) (hr : 1 ≤ r) (hR : r ≤ R) :
    ∫ x,
        Set.indicator {x : ℝ | r < |x| ∧ |x| ≤ R} (fun x ↦ x ^ (2 : ℕ)) x
          ∂symmetricParetoMeasure (1 / 2) =
      2 * (Real.log R - Real.log r) := by
  have hR_ge_one : 1 ≤ R := le_trans hr hR
  have hshell :
      Set.indicator {x : ℝ | r < |x| ∧ |x| ≤ R} (fun x ↦ x ^ (2 : ℕ)) =
        fun x : ℝ ↦
          Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) x -
            Set.indicator (Set.Icc (-r) r) (fun x : ℝ ↦ x ^ (2 : ℕ)) x := by
    -- Proof comment: the shell is the difference between the large symmetric truncation and the
    -- nested smaller truncation because `r ≤ R`.
    funext x
    by_cases hRabs : |x| ≤ R
    · by_cases hrabs : |x| ≤ r
      · have hbig : x ∈ Set.Icc (-R) R := by
          simpa [Set.mem_Icc, abs_le] using hRabs
        have hsmall : x ∈ Set.Icc (-r) r := by
          simpa [Set.mem_Icc, abs_le] using hrabs
        have hshell_not : x ∉ {x : ℝ | r < |x| ∧ |x| ≤ R} := by
          simp [hrabs]
        simp [hshell_not, hbig, hsmall]
      · have hbig : x ∈ Set.Icc (-R) R := by
          simpa [Set.mem_Icc, abs_le] using hRabs
        have hsmall_not : x ∉ Set.Icc (-r) r := by
          simpa [Set.mem_Icc, abs_le] using hrabs
        have hshell : x ∈ {x : ℝ | r < |x| ∧ |x| ≤ R} := by
          simp [lt_of_not_ge hrabs, hRabs]
        simp [hshell, hbig, hsmall_not]
    · have hbig_not : x ∉ Set.Icc (-R) R := by
        simpa [Set.mem_Icc, abs_le] using hRabs
      have hsmall_not : x ∉ Set.Icc (-r) r := by
        intro hsmall
        apply hRabs
        exact le_trans (by simpa [Set.mem_Icc, abs_le] using hsmall) hR
      have hshell_not : x ∉ {x : ℝ | r < |x| ∧ |x| ≤ R} := by
        simp [hRabs]
      simp [hshell_not, hbig_not, hsmall_not]
  rw [hshell]
  -- Proof comment: once the shell is rewritten as a difference of nested truncations, the exact
  -- logarithmic formulas subtract directly.
  have hbig :
      ∫ x, Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) x
          ∂symmetricParetoMeasure (1 / 2) = 2 * Real.log R := by
    calc
      ∫ x, Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) x
          ∂symmetricParetoMeasure (1 / 2)
          = ∫ x in Set.Icc (-R) R, x ^ (2 : ℕ) ∂symmetricParetoMeasure (1 / 2) := by
              simpa using
                (integral_indicator
                  (μ := symmetricParetoMeasure (1 / 2))
                  (f := fun x : ℝ ↦ x ^ (2 : ℕ))
                  measurableSet_Icc)
      _ = 2 * Real.log R := symmetricPareto_half_truncatedSecondMoment R hR_ge_one
  have hsmall :
      ∫ x, Set.indicator (Set.Icc (-r) r) (fun x : ℝ ↦ x ^ (2 : ℕ)) x
          ∂symmetricParetoMeasure (1 / 2) = 2 * Real.log r := by
    calc
      ∫ x, Set.indicator (Set.Icc (-r) r) (fun x : ℝ ↦ x ^ (2 : ℕ)) x
          ∂symmetricParetoMeasure (1 / 2)
          = ∫ x in Set.Icc (-r) r, x ^ (2 : ℕ) ∂symmetricParetoMeasure (1 / 2) := by
              simpa using
                (integral_indicator
                  (μ := symmetricParetoMeasure (1 / 2))
                  (f := fun x : ℝ ↦ x ^ (2 : ℕ))
                  measurableSet_Icc)
      _ = 2 * Real.log r := symmetricPareto_half_truncatedSecondMoment r hr
  rw [integral_sub
    (integrable_inverseCubeTail_truncatedSquare R)
    (integrable_inverseCubeTail_truncatedSquare r),
    hbig, hsmall]
  ring

/-- A random variable with law `symmetricParetoMeasure (1 / 2)`, equivalently with density
`x ↦ |x|⁻³ 1_{|x| ≥ 1}(x)`, has infinite second moment. -/
theorem secondMoment_eq_top_of_hasLaw_symmetricPareto_half {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : HasLaw X (symmetricParetoMeasure (1 / 2)) P) :
    ∫⁻ ω, ENNReal.ofReal ((X ω) ^ (2 : ℕ)) ∂P = ⊤ := by
  by_contra hfinite
  let M : ℝ := (∫⁻ ω, ENNReal.ofReal ((X ω) ^ (2 : ℕ)) ∂P).toReal
  have htrunc_eq (R : ℝ) (hR : 1 ≤ R) :
      ∫⁻ ω,
          ENNReal.ofReal
            (Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) (X ω)) ∂P =
        ENNReal.ofReal (2 * Real.log R) := by
    have hmeas :
        AEMeasurable
          (fun x : ℝ ↦
            ENNReal.ofReal (Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) x))
          (symmetricParetoMeasure (1 / 2)) := by
      exact
        (((measurable_id.pow_const 2).indicator measurableSet_Icc).ennreal_ofReal).aemeasurable
    have hnonneg :
        0 ≤ᵐ[symmetricParetoMeasure (1 / 2)]
          fun x : ℝ ↦ Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) x := by
      exact Filter.Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ Set.Icc (-R) R <;> simp [hx, sq_nonneg]
    -- Proof comment: first transport the truncated square through the law of `X`, then collapse
    -- the `ENNReal` truncation integral back to the explicit real integral.
    calc
      ∫⁻ ω,
          ENNReal.ofReal
            (Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) (X ω)) ∂P
          = ∫⁻ x,
              ENNReal.ofReal
                (Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) x)
              ∂symmetricParetoMeasure (1 / 2) := by
                exact hX.lintegral_comp hmeas
      _ =
          ENNReal.ofReal
            (∫ x, Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) x
              ∂symmetricParetoMeasure (1 / 2)) := by
              rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
                (integrable_inverseCubeTail_truncatedSquare R) hnonneg]
      _ = ENNReal.ofReal (2 * Real.log R) := by
            have hbase :
                ∫ x, Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) x
                    ∂symmetricParetoMeasure (1 / 2) = 2 * Real.log R := by
              calc
                ∫ x, Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) x
                    ∂symmetricParetoMeasure (1 / 2)
                    = ∫ x in Set.Icc (-R) R, x ^ (2 : ℕ) ∂symmetricParetoMeasure (1 / 2) := by
                        simpa using
                          (integral_indicator
                            (μ := symmetricParetoMeasure (1 / 2))
                            (f := fun x : ℝ ↦ x ^ (2 : ℕ))
                            measurableSet_Icc)
                _ = 2 * Real.log R := symmetricPareto_half_truncatedSecondMoment R hR
            rw [hbase]
  have hlower (R : ℝ) (hR : 1 ≤ R) :
      ENNReal.ofReal (2 * Real.log R) ≤
        ∫⁻ ω, ENNReal.ofReal ((X ω) ^ (2 : ℕ)) ∂P := by
    calc
      ENNReal.ofReal (2 * Real.log R)
          = ∫⁻ ω,
              ENNReal.ofReal
                (Set.indicator (Set.Icc (-R) R) (fun x : ℝ ↦ x ^ (2 : ℕ)) (X ω)) ∂P := by
                  rw [htrunc_eq R hR]
      _ ≤ ∫⁻ ω, ENNReal.ofReal ((X ω) ^ (2 : ℕ)) ∂P := by
            refine lintegral_mono_ae <| Filter.Eventually.of_forall fun ω ↦ ?_
            by_cases hx : X ω ∈ Set.Icc (-R) R
            · simp [hx]
            · simp [hx]
  have hbound (R : ℝ) (hR : 1 ≤ R) : 2 * Real.log R ≤ M := by
    exact (ENNReal.ofReal_le_iff_le_toReal hfinite).1 (hlower R hR)
  let R : ℝ := Real.exp (M + 1)
  have hR : 1 ≤ R := by
    have hR_lt : (1 : ℝ) < R := by
      dsimp [R, M]
      have hpos : 0 < (∫⁻ ω, ENNReal.ofReal ((X ω) ^ (2 : ℕ)) ∂P).toReal + 1 := by positivity
      simpa [Real.exp_zero] using Real.exp_lt_exp.mpr hpos
    linarith
  have hcontra : 2 * (M + 1) ≤ M := by
    simpa [R, M, Real.log_exp] using hbound R hR
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    positivity
  linarith

end

end ProbabilityTheory
