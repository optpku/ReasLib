/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Moments.MGF
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The cubic-weighted Laplace distribution

Normalizing `x ↦ exp (-|x|) / (1 + |x|^3)` gives an even, continuous
probability density. Its exponential moment at `t` is finite exactly for
`t ∈ [-1, 1]`, including both endpoints because the remaining tail there
is bounded by an integrable cubic decay.

The extended log moment generating function is even and continuous on the
closed interval. It takes the value `⊤` outside, so it is discontinuous at the
endpoints as a function on the whole real line.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
-/

public section

open Filter MeasureTheory Set
open scoped ProbabilityTheory ENNReal Topology

namespace ProbabilityTheory.CubicWeightedLaplace

/-- The unnormalized Lebesgue-density profile
`x ↦ exp (-|x|) / (1 + |x|^3)`. -/
@[expose] noncomputable def profile (x : ℝ) : ℝ :=
  Real.exp (-|x|) / (1 + |x| ^ (3 : ℕ))

/-- The normalizing constant
`c = ∫ exp (-|x|) / (1 + |x|^3) dx`. -/
@[expose] noncomputable def normalizer : ℝ :=
  ∫ x : ℝ, Real.exp (-|x|) / (1 + |x| ^ (3 : ℕ)) ∂volume

/-- The normalized density
`x ↦ c⁻¹ exp (-|x|) / (1 + |x|^3)`. -/
@[expose] noncomputable def density (x : ℝ) : ℝ :=
  normalizer⁻¹ * Real.exp (-|x|) / (1 + |x| ^ (3 : ℕ))

/-- The probability law on `ℝ` whose density is
`x ↦ c⁻¹ exp (-|x|) / (1 + |x|^3)` with respect to Lebesgue measure. -/
@[expose] noncomputable def measure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (density x))

/-- The base integrand is continuous on `ℝ`. -/
lemma continuous_profile : Continuous profile := by
  -- Both numerator and denominator are continuous, and the denominator never
  -- vanishes because it is at least `1`.
  unfold profile
  refine Continuous.div ?_ ?_ ?_
  · fun_prop
  · fun_prop
  · intro x
    positivity

/-- The base integrand is integrable on `ℝ`. -/
lemma integrable_profile : Integrable profile := by
  -- Split at the origin and compare each side with a pure exponential tail.
  rw [← integrableOn_univ, ← Iic_union_Ioi, integrableOn_union]
  constructor
  · refine Integrable.mono' (integrableOn_exp_mul_Iic (a := 1) zero_lt_one 0) ?_ ?_
    · exact continuous_profile.stronglyMeasurable.aestronglyMeasurable
    · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Iic] with x hx
      have hx_le : x ≤ 0 := hx
      have hdenom_pos : 0 < 1 + |x| ^ (3 : ℕ) := by positivity
      have hdenom_ge : (1 : ℝ) ≤ 1 + |x| ^ (3 : ℕ) := by
        nlinarith [pow_nonneg (abs_nonneg x) (3 : ℕ)]
      have hexp_nonneg : 0 ≤ Real.exp x := by positivity
      have hdiv :
          Real.exp x / (1 + |x| ^ (3 : ℕ)) ≤ Real.exp x := by
        refine (div_le_iff₀ hdenom_pos).2 ?_
        nlinarith
      have hnonneg : 0 ≤ profile x := by
        exact div_nonneg (by positivity) (by positivity)
      calc
        |profile x| = profile x := abs_of_nonneg hnonneg
        _ = Real.exp x / (1 + |x| ^ (3 : ℕ)) := by
              simp [profile, abs_of_nonpos hx_le]
        _ ≤ Real.exp x := hdiv
        _ = Real.exp (1 * x) := by simp
  · refine Integrable.mono' (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0) ?_ ?_
    · exact continuous_profile.stronglyMeasurable.aestronglyMeasurable
    · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := hx
      have hdenom_pos : 0 < 1 + |x| ^ (3 : ℕ) := by positivity
      have hdenom_ge : (1 : ℝ) ≤ 1 + |x| ^ (3 : ℕ) := by
        nlinarith [pow_nonneg (abs_nonneg x) (3 : ℕ)]
      have hexp_nonneg : 0 ≤ Real.exp (-x) := by positivity
      have hdiv :
          Real.exp (-x) / (1 + |x| ^ (3 : ℕ)) ≤ Real.exp (-x) := by
        refine (div_le_iff₀ hdenom_pos).2 ?_
        nlinarith
      have hnonneg : 0 ≤ profile x := by
        exact div_nonneg (by positivity) (by positivity)
      calc
        |profile x| = profile x := abs_of_nonneg hnonneg
        _ = Real.exp (-x) / (1 + |x| ^ (3 : ℕ)) := by
              simp [profile, abs_of_pos hx_pos]
        _ ≤ Real.exp (-x) := hdiv
        _ = Real.exp (-1 * x) := by ring_nf

/-- The normalizing constant `c` is strictly positive. -/
lemma normalizer_pos : 0 < normalizer := by
  -- The base integrand is everywhere positive, hence its integral over Lebesgue
  -- measure is strictly positive.
  change 0 < ∫ x, profile x ∂volume
  have hnonneg : ∀ x : ℝ, 0 ≤ profile x := by
    intro x
    exact div_nonneg (by positivity) (by positivity)
  have hsupport : Function.support profile = Set.univ := by
    ext x
    simp [profile, Function.mem_support,
      show Real.exp (-|x|) ≠ 0 by positivity,
      show (1 + |x| ^ (3 : ℕ)) ≠ 0 by positivity]
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg hnonneg
    integrable_profile, hsupport]
  simp

/-- The normalized density is pointwise nonnegative. -/
lemma density_nonneg (x : ℝ) : 0 ≤ density x := by
  -- All three factors in the density are nonnegative, and the normalization
  -- constant is strictly positive.
  unfold density
  exact div_nonneg
    (mul_nonneg (inv_nonneg.mpr normalizer_pos.le) (by positivity))
    (by positivity)

/-- The normalized density is integrable on `ℝ`. -/
lemma integrable_density : Integrable density := by
  -- The density is a constant multiple of the already integrable base integrand.
  convert
      (integrable_profile.const_mul normalizer⁻¹) using 1
  ext x
  rw [density, profile, mul_div_assoc]

/-- The normalized density is continuous on `ℝ`. -/
lemma continuous_density : Continuous density := by
  -- `density` is the fixed normalization constant times the continuous
  -- base profile.
  have hdensity :
      density = fun x ↦
        normalizer⁻¹ * profile x := by
    funext x
    rw [density, profile, mul_div_assoc]
  rw [hdensity]
  exact continuous_profile.const_mul normalizer⁻¹

/-- The normalized density is measurable as a real-valued function. -/
lemma measurable_density : Measurable density :=
  continuous_density.measurable

/-- The normalized density is the inverse normalization constant times the
unnormalized base profile. -/
lemma density_eq_inv_mul_profile (x : ℝ) :
    density x =
      normalizer⁻¹ * profile x := by
  -- Isolate the fixed scalar normalization from the explicit base profile.
  rw [density, profile, mul_div_assoc]

/-- The density is even. -/
lemma density_neg (x : ℝ) :
    density (-x) = density x := by
  -- The only `x`-dependence is through `|x|`.
  simp [density, abs_neg]

-- The density is nonnegative and integrates to `1` by the choice of the
-- normalizing constant `normalizer`, so the weighted Lebesgue measure is a
-- probability measure.
/-- The law defined by `measure` is a probability measure. -/
instance instIsProbabilityMeasure :
    IsProbabilityMeasure measure := by
  refine ⟨?_⟩
  -- Rewrite the total mass as the integral of the density and evaluate the
  -- normalization factor explicitly.
  rw [measure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnonneg : 0 ≤ᵐ[volume] density :=
    Filter.Eventually.of_forall density_nonneg
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal integrable_density hnonneg]
  have hnorm_ne : normalizer ≠ 0 :=
    normalizer_pos.ne'
  have hmass : ∫ x, density x ∂volume = 1 := by
    -- `density = c⁻¹ • profile`, so the integral is
    -- `c⁻¹ * c`.
    have hdensity :
        density = fun x ↦
          normalizer⁻¹ * profile x := by
      funext x
      rw [density, profile, mul_div_assoc]
    calc
      ∫ x, density x ∂volume
          = normalizer⁻¹ * ∫ x, profile x ∂volume := by
              rw [hdensity, integral_const_mul]
      _ = normalizer⁻¹ * normalizer := by
              simp [normalizer, profile]
      _ = 1 := by
              field_simp [hnorm_ne]
  simp [hmass]

/-- Reflecting the law across `x ↦ -x` leaves it unchanged. -/
lemma map_neg_measure :
    measure.map (fun x : ℝ ↦ -x) = measure := by
  -- Rewrite both measures through `withDensity`, then use the evenness of the
  -- density together with the invariance of Lebesgue measure under reflection.
  let hpres : MeasurePreserving (fun x : ℝ ↦ -x) volume volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  ext s hs
  rw [measure, Measure.map_apply measurable_neg hs, withDensity_apply _ hs,
    withDensity_apply _ ((by fun_prop : Measurable (fun x : ℝ ↦ -x)) hs)]
  calc
    ∫⁻ x in (fun x : ℝ ↦ -x) ⁻¹' s, ENNReal.ofReal (density x) ∂volume
        =
          ∫⁻ x in (fun x : ℝ ↦ -x) ⁻¹' s, ENNReal.ofReal (density (-x)) ∂volume := by
            refine lintegral_congr_ae ?_
            filter_upwards with x
            exact congrArg ENNReal.ofReal (density_neg x).symm
    _ = ∫⁻ x in s, ENNReal.ofReal (density x) ∂volume := by
          simpa using
            hpres.setLIntegral_comp_preimage hs measurable_density.ennreal_ofReal

/-- Integrability under `measure` is equivalent to
Lebesgue integrability against the explicit base density. -/
lemma mem_integrableExpSet_iff {t : ℝ} :
    t ∈ integrableExpSet id measure ↔
      Integrable (fun x : ℝ ↦ Real.exp (t * x) * profile x) volume := by
  -- First transport integrability through `withDensity`, then remove the fixed
  -- normalization constant using the explicit density/base-profile rewrite.
  change Integrable (fun x : ℝ ↦ Real.exp (t * x)) measure ↔ _
  rw [measure]
  have hdensity_lt_top :
      ∀ᵐ x ∂volume, ENNReal.ofReal (density x) < ∞ := by
    filter_upwards with x
    simp
  have htransport :
      Integrable (fun x : ℝ ↦ Real.exp (t * x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (density x)) ↔
        Integrable (fun x : ℝ ↦ Real.exp (t * x) * density x) volume := by
    simpa [density_nonneg, mul_comm, mul_left_comm, mul_assoc] using
      (MeasureTheory.integrable_withDensity_iff
        (μ := volume)
        (f := fun x ↦ ENNReal.ofReal (density x))
        measurable_density.ennreal_ofReal
        hdensity_lt_top
        (g := fun x : ℝ ↦ Real.exp (t * x)))
  rw [htransport]
  have hconst_unit : IsUnit normalizer⁻¹ :=
    IsUnit.mk0 _ (inv_ne_zero normalizer_pos.ne')
  have hrewrite :
      (fun x : ℝ ↦ Real.exp (t * x) * density x) =
        fun x : ℝ ↦
          normalizer⁻¹ *
            (Real.exp (t * x) * profile x) := by
    funext x
    rw [density_eq_inv_mul_profile]
    ring
  rw [hrewrite]
  simpa using
    (integrable_const_mul_iff hconst_unit
      (fun x : ℝ ↦ Real.exp (t * x) * profile x) (μ := volume))

/-- The positive-half-line envelope `x ↦ (1 + x^3)⁻¹` is integrable
on `Set.Ioi 0`. -/
private lemma integrableOn_cubicEnvelope :
    IntegrableOn (fun x : ℝ ↦ 1 / (1 + x ^ (3 : ℕ))) (Set.Ioi 0) := by
  -- Split the half-line into the compact core `(0, 1]` and the tail `(1, ∞)`.
  have hcore : IntegrableOn (fun x : ℝ ↦ 1 / (1 + x ^ (3 : ℕ))) (Set.Icc (0 : ℝ) 1) := by
    -- On the compact interval, continuity is enough.
    have hcont :
        ContinuousOn (fun x : ℝ ↦ 1 / (1 + x ^ (3 : ℕ))) (Set.Icc (0 : ℝ) 1) := by
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · fun_prop
      · intro x
        intro hx
        have hx_nonneg : 0 ≤ x := hx.1
        positivity
    exact hcont.integrableOn_compact isCompact_Icc
  have hcore' : IntegrableOn (fun x : ℝ ↦ 1 / (1 + x ^ (3 : ℕ))) (Set.Ioc (0 : ℝ) 1) := by
    -- Removing the left endpoint does not change integrability for Lebesgue
    -- measure.
    exact (integrableOn_Icc_iff_integrableOn_Ioc : _).1 hcore
  have htailModel : IntegrableOn (fun x : ℝ ↦ 1 / x ^ (3 : ℕ)) (Set.Ioi (1 : ℝ)) := by
    -- The tail is dominated by the integrable power `x ↦ x⁻³`.
    have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-(3 : ℝ))) (Set.Ioi (1 : ℝ)) := by
      simpa using
        integrableOn_Ioi_rpow_of_lt (a := -(3 : ℝ)) (c := (1 : ℝ)) (by norm_num) zero_lt_one
    refine hrpow.congr_fun ?_ measurableSet_Ioi
    intro x hx
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    simpa [one_div, Real.rpow_natCast] using
      (Real.rpow_neg (le_of_lt hx_pos) (3 : ℝ))
  have htail : IntegrableOn (fun x : ℝ ↦ 1 / (1 + x ^ (3 : ℕ))) (Set.Ioi (1 : ℝ)) := by
    -- Compare `(1 + x^3)⁻¹` with `x⁻³` on `x > 1`.
    change Integrable (fun x : ℝ ↦ 1 / (1 + x ^ (3 : ℕ))) (volume.restrict (Set.Ioi (1 : ℝ)))
    refine Integrable.mono' htailModel ?_ ?_
    · have hcont :
          ContinuousOn (fun x : ℝ ↦ 1 / (1 + x ^ (3 : ℕ))) (Set.Ioi (1 : ℝ)) := by
        refine ContinuousOn.div continuousOn_const ?_ ?_
        · fun_prop
        · intro x hx
          have hx_pos : 0 < x := lt_trans zero_lt_one hx
          have hpow_nonneg : 0 ≤ x ^ (3 : ℕ) := by
            exact pow_nonneg hx_pos.le _
          have hden_pos : 0 < 1 + x ^ (3 : ℕ) := by
            nlinarith
          exact hden_pos.ne'
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_gt_one : 1 < x := hx
      have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt_one
      have hpow_pos : 0 < x ^ (3 : ℕ) := by positivity
      have hden_ge : x ^ (3 : ℕ) ≤ 1 + x ^ (3 : ℕ) := by linarith
      have hle : 1 / (1 + x ^ (3 : ℕ)) ≤ 1 / x ^ (3 : ℕ) := by
        exact one_div_le_one_div_of_le hpow_pos hden_ge
      have hden_pos : 0 < 1 + x ^ (3 : ℕ) := by
        have hpow_nonneg : 0 ≤ x ^ (3 : ℕ) := by positivity
        nlinarith
      have hleft_nonneg : 0 ≤ 1 / (1 + x ^ (3 : ℕ)) := by
        exact one_div_nonneg.mpr hden_pos.le
      have hright_nonneg : 0 ≤ 1 / x ^ (3 : ℕ) := by positivity
      simpa [Real.norm_eq_abs, abs_of_nonneg hleft_nonneg, abs_of_nonneg hright_nonneg,
        abs_of_nonneg hden_pos.le] using hle
  have hsplit :
      Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext x
    constructor
    · intro hx
      by_cases hx1 : x ≤ 1
      · exact Or.inl ⟨hx, hx1⟩
      · exact Or.inr (lt_of_not_ge hx1)
    · intro hx
      rcases hx with hx | hx
      · exact hx.1
      · have hx_one : 1 < x := hx
        exact lt_trans zero_lt_one hx_one
  rw [hsplit]
  exact IntegrableOn.union hcore' htail

/-- The polynomial envelope `(1 + |x|^3)⁻¹` is integrable on `ℝ`. -/
private lemma integrable_cubicEnvelope :
    Integrable (fun x : ℝ ↦ 1 / (1 + |x| ^ (3 : ℕ))) := by
  -- First upgrade the positive-half-line estimate to `Ici 0`, then transport it
  -- across `x ↦ -x` using the invariance of Lebesgue measure under reflection.
  have hposIci :
      IntegrableOn (fun x : ℝ ↦ 1 / (1 + |x| ^ (3 : ℕ))) (Set.Ici (0 : ℝ)) := by
    -- Adding the single endpoint `0` does not change integrability.
    rw [integrableOn_Ici_iff_integrableOn_Ioi
      (f := fun x : ℝ ↦ 1 / (1 + |x| ^ (3 : ℕ))) (b := (0 : ℝ)) (by simp)]
    refine integrableOn_cubicEnvelope.congr_fun ?_ measurableSet_Ioi
    intro x hx
    have hx_pos : 0 < x := hx
    simp [abs_of_pos hx_pos]
  rw [← integrableOn_univ, ← Iic_union_Ioi, integrableOn_union]
  constructor
  · -- Reflect the positive-side `Ici 0` result to the negative side.
    have hnegIic :
        IntegrableOn (fun x : ℝ ↦ 1 / (1 + |x| ^ (3 : ℕ))) (Set.Iic (0 : ℝ)) := by
      rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      let m : MeasurableEmbedding (fun x : ℝ ↦ -x) := (Homeomorph.neg ℝ).measurableEmbedding
      rw [m.integrableOn_map_iff]
      have hpreimage :
          (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
        ext x
        simp
      rw [hpreimage]
      simpa only [Function.comp_def, abs_neg] using hposIci
    exact hnegIic
  · -- On the positive side, `|x| = x`.
    refine integrableOn_cubicEnvelope.congr_fun ?_ measurableSet_Ioi
    intro x hx
    have hx_pos : 0 < x := hx
    simp [abs_of_pos hx_pos]

/-- Every parameter with `|t| ≤ 1` belongs to the exponential
integrability domain. -/
lemma mem_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    t ∈ integrableExpSet id measure := by
  -- After transporting back to Lebesgue measure, `|t| ≤ 1` gives
  -- `exp (t x) exp (-|x|) ≤ 1`, so the exponential integrand is dominated by the fixed inverse
  -- cubic envelope.
  refine (mem_integrableExpSet_iff).2 ?_
  refine Integrable.mono' integrable_cubicEnvelope ?_ ?_
  · exact
      ((((continuous_const.mul continuous_id).rexp).mul
        continuous_profile)).aestronglyMeasurable
  · filter_upwards with x
    have htx_le_abs : t * x ≤ |x| := by
      calc
        t * x ≤ |t * x| := le_abs_self _
        _ = |t| * |x| := by rw [abs_mul]
        _ ≤ 1 * |x| := by gcongr
        _ = |x| := by ring
    have hExpBound :
        Real.exp (t * x) * Real.exp (-|x|) ≤ 1 := by
      have hExpLe : Real.exp (t * x) ≤ Real.exp |x| := Real.exp_le_exp.mpr htx_le_abs
      calc
        Real.exp (t * x) * Real.exp (-|x|)
            ≤ Real.exp |x| * Real.exp (-|x|) := by
              gcongr
        _ = 1 := by
              rw [← Real.exp_add]
              ring_nf
              simp
    have hdenom_nonneg : 0 ≤ ((1 + |x| ^ (3 : ℕ))⁻¹ : ℝ) := by positivity
    have hnonneg :
        0 ≤ Real.exp (t * x) * profile x := by
      exact mul_nonneg (by positivity) (div_nonneg (by positivity) (by positivity))
    calc
      |Real.exp (t * x) * profile x|
          = Real.exp (t * x) * profile x := abs_of_nonneg hnonneg
      _ = (Real.exp (t * x) * Real.exp (-|x|)) * (1 + |x| ^ (3 : ℕ))⁻¹ := by
            rw [profile, div_eq_mul_inv]
            ring
      _ ≤ 1 * (1 + |x| ^ (3 : ℕ))⁻¹ := by
            exact mul_le_mul_of_nonneg_right hExpBound hdenom_nonneg
      _ = 1 / (1 + |x| ^ (3 : ℕ)) := by
            rw [one_mul, one_div]

/-- The exponential-integrability domain is symmetric under
`t ↦ -t`. -/
lemma neg_mem_iff (t : ℝ) :
    (-t) ∈ integrableExpSet id measure ↔
      t ∈ integrableExpSet id measure := by
  -- Transport the integrability statement through the reflected measure, then use
  -- the invariance of `measure`.
  change Integrable (fun x : ℝ ↦ Real.exp ((-t) * x)) measure ↔
    Integrable (fun x : ℝ ↦ Real.exp (t * x)) measure
  constructor
  · intro ht
    have hmap :
        Integrable (fun x : ℝ ↦ Real.exp ((-t) * x))
          (measure.map (fun x : ℝ ↦ -x)) := by
      simpa [map_neg_measure] using ht
    have hcomp :
        Integrable (fun x : ℝ ↦ Real.exp ((-t) * (-x))) measure :=
      (integrable_map_equiv (μ := measure) (MeasurableEquiv.neg ℝ)
        (fun x : ℝ ↦ Real.exp ((-t) * x))).1 hmap
    simpa [neg_mul, mul_comm, mul_left_comm, mul_assoc] using hcomp
  · intro ht
    have hmap :
        Integrable (fun x : ℝ ↦ Real.exp (t * x))
          (measure.map (fun x : ℝ ↦ -x)) := by
      simpa [map_neg_measure] using ht
    have hcomp :
        Integrable (fun x : ℝ ↦ Real.exp (t * (-x))) measure :=
      (integrable_map_equiv (μ := measure) (MeasurableEquiv.neg ℝ)
        (fun x : ℝ ↦ Real.exp (t * x))).1 hmap
    simpa [neg_mul, mul_comm, mul_left_comm, mul_assoc] using hcomp

/-- When `t > 1`, the exponential factor
`exp ((t - 1) x) / x^2` is eventually at least `2` along the positive tail. -/
private lemma eventually_two_le_exp_div_sq {t : ℝ} (ht : 1 < t) :
    ∀ᶠ x in Filter.atTop, 2 ≤ Real.exp ((t - 1) * x) / x ^ (2 : ℝ) := by
  -- The standard exponential-vs-polynomial asymptotic tends to `+∞`, so any
  -- fixed lower bound such as `2` eventually holds.
  exact
    (tendsto_exp_mul_div_rpow_atTop 2 (t - 1) (sub_pos.mpr ht)).eventually_ge_atTop 2

/-- On a sufficiently far positive tail, the explicit transported
integrand dominates `x ↦ x⁻¹` whenever `t > 1`. -/
private lemma exists_tail_inv_le {t : ℝ} (ht : 1 < t) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ ⦃x : ℝ⦄, x ∈ Set.Ioi R →
      x⁻¹ ≤ Real.exp (t * x) * profile x := by
  -- Combine the eventual exponential lower bound with `1 + x^3 ≤ 2x^3`.
  rcases (eventually_atTop.1 (eventually_two_le_exp_div_sq ht)) with
    ⟨R, hR⟩
  refine ⟨max R 1, le_max_right _ _, ?_⟩
  intro x hx
  have hxR : R ≤ x := le_trans (le_max_left _ _) hx.le
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx.le
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hEvent : 2 ≤ Real.exp ((t - 1) * x) / (x ^ (2 : ℕ) : ℝ) := by
    simpa [Real.rpow_natCast] using hR x hxR
  have hExpLower : (2 : ℝ) * x ^ (2 : ℕ) ≤ Real.exp ((t - 1) * x) := by
    exact (le_div_iff₀ (by positivity : 0 < (x ^ (2 : ℕ) : ℝ))).1 hEvent
  have hx3_ge_one : (1 : ℝ) ≤ x ^ (3 : ℕ) := by
    exact one_le_pow₀ hx1
  have hDenUpper : 1 + x ^ (3 : ℕ) ≤ 2 * x ^ (3 : ℕ) := by
    nlinarith
  have hMulBound : (1 + x ^ (3 : ℕ)) * x⁻¹ ≤ Real.exp ((t - 1) * x) := by
    have hCore : (1 + x ^ (3 : ℕ)) * x⁻¹ ≤ 2 * x ^ (2 : ℕ) := by
      field_simp [ne_of_gt hx_pos]
      nlinarith
    exact le_trans hCore hExpLower
  have hQuot :
      x⁻¹ ≤ Real.exp ((t - 1) * x) / (1 + x ^ (3 : ℕ)) := by
    refine (le_div_iff₀ (by positivity : 0 < 1 + x ^ (3 : ℕ))).2 ?_
    simpa [mul_comm, mul_left_comm, mul_assoc] using hMulBound
  have hrewrite :
      Real.exp (t * x) * profile x =
        Real.exp ((t - 1) * x) / (1 + x ^ (3 : ℕ)) := by
    calc
      Real.exp (t * x) * profile x
          = (Real.exp (t * x) * Real.exp (-x)) / (1 + x ^ (3 : ℕ)) := by
              simp [profile, abs_of_pos hx_pos, div_eq_mul_inv, mul_assoc]
      _ = Real.exp ((t - 1) * x) / (1 + x ^ (3 : ℕ)) := by
            congr 1
            rw [← Real.exp_add]
            congr 1
            ring
  simpa [hrewrite] using hQuot

/-- No parameter `t > 1` belongs to the exponential-integrability
domain. -/
lemma not_mem_of_one_lt {t : ℝ} (ht : 1 < t) :
    t ∉ integrableExpSet id measure := by
  -- After transport to Lebesgue measure, the positive tail dominates `x ↦ x⁻¹`,
  -- whose integral over `Ioi R` diverges.
  intro ht_mem
  have hInt :
      Integrable (fun x : ℝ ↦ Real.exp (t * x) * profile x) volume :=
    (mem_integrableExpSet_iff).1 ht_mem
  rcases exists_tail_inv_le ht with ⟨R, hR_le, hR⟩
  have hInv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioi R) := by
    -- The tail lower bound upgrades integrability of the explicit density to
    -- integrability of the non-integrable comparison function.
    change Integrable (fun x : ℝ ↦ x⁻¹) (volume.restrict (Set.Ioi R))
    refine Integrable.mono' (hInt.restrict) measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hbound : x⁻¹ ≤ Real.exp (t * x) * profile x := hR hx
    have hx_nonneg : 0 ≤ x := by
      exact le_trans (by norm_num : (0 : ℝ) ≤ 1) (hR_le.trans hx.le)
    have hleft_nonneg : 0 ≤ x⁻¹ := inv_nonneg.mpr hx_nonneg
    have hright_nonneg : 0 ≤ Real.exp (t * x) * profile x := by
      exact mul_nonneg (by positivity) (div_nonneg (by positivity) (by positivity))
    simpa [Real.norm_eq_abs, abs_inv, abs_of_nonneg hx_nonneg,
      abs_of_nonneg hright_nonneg] using hbound
  exact not_integrableOn_Ioi_inv hInv

-- For this density, the positive tail of `exp (t x)` is controlled by
-- `exp ((t - 1) x) / x^3` and the negative tail by `exp (-(t + 1) x) / x^3`; both are integrable
-- exactly for `t ∈ [-1, 1]`, and the boundary values `t = ±1` remain integrable because
-- `x ↦ x⁻³` is integrable at infinity.
/-- The exponential-integrability domain for the cubic-weighted Laplace law is exactly `[-1, 1]`. -/
theorem integrableExpSet_eq_Icc :
    integrableExpSet id measure = Icc (-1 : ℝ) 1 := by
  ext t
  constructor
  · intro ht
    -- The inner inclusion is already known, so only the tail obstructions
    -- `t > 1` and `t < -1` need to be excluded.
    have ht_upper : t ≤ 1 := by
      by_contra hcontra
      exact not_mem_of_one_lt (lt_of_not_ge hcontra) ht
    have ht_lower : -1 ≤ t := by
      by_contra hcontra
      have hneg_mem : -t ∈ integrableExpSet id measure :=
        (neg_mem_iff t).2 ht
      have hneg_gt : 1 < -t := by linarith
      exact not_mem_of_one_lt hneg_gt hneg_mem
    simpa [Set.mem_Icc] using And.intro ht_lower ht_upper
  · intro ht
    -- The polynomial envelope lemma gives the whole inner inclusion at once.
    have ht_abs : |t| ≤ 1 := by
      simpa [abs_le, Set.mem_Icc] using ht
    exact mem_of_abs_le_one ht_abs

-- The density is even, so replacing `x` by `-x` leaves the law invariant and turns
-- the exponential moment at `t` into the exponential moment at `-t`. Taking logarithms preserves
-- the resulting symmetry.
/-- The logarithmic moment-generating function of the cubic-weighted Laplace law is even. -/
theorem extendedCgf_neg (t : ℝ) :
    Λ(id; measure) (-t) = Λ(id; measure) t := by
  by_cases ht : t ∈ integrableExpSet id measure
  · have hneg : (-t) ∈ integrableExpSet id measure :=
      (neg_mem_iff t).2 ht
    have hmgf :
        mgf id measure (-t) = mgf id measure t := by
      calc
        mgf id measure (-t)
            = mgf id (measure.map (fun x : ℝ ↦ -x)) (-t) := by
                rw [map_neg_measure]
        _ = mgf (fun x : ℝ ↦ -x) measure (-t) := by
              simpa using congrFun
                (ProbabilityTheory.mgf_id_map
                  (μ := measure)
                  (X := fun x : ℝ ↦ -x)
                  ((by fun_prop : AEMeasurable (fun x : ℝ ↦ -x) measure))) (-t)
        _ = mgf id measure t := by
              rw [show (fun x : ℝ ↦ -x) = -(id : ℝ → ℝ) by funext x; rfl]
              simpa using
                (ProbabilityTheory.mgf_neg
                  (X := (id : ℝ → ℝ))
                  (μ := measure)
                  (t := -t))
    rw [extendedLogMomentGeneratingFunction_eq_cgf_of_mem_integrableExpSet id measure hneg,
      extendedLogMomentGeneratingFunction_eq_cgf_of_mem_integrableExpSet id measure ht]
    simp [ProbabilityTheory.cgf, hmgf]
  · have hneg : (-t) ∉ integrableExpSet id measure := by
      intro hneg
      exact ht ((neg_mem_iff t).1 hneg)
    rw [extendedLogMomentGeneratingFunction_eq_top_of_not_mem_integrableExpSet id measure hneg,
      extendedLogMomentGeneratingFunction_eq_top_of_not_mem_integrableExpSet id measure ht]

-- Because `measure` is a probability measure, the moment-generating
-- function at `t = 0` is `1`; hence its logarithm is `0`.
/-- At the origin, the logarithmic moment-generating function of the cubic-weighted Laplace law equals `0`. -/
theorem extendedCgf_zero :
    Λ(id; measure) 0 = 0 := by
  have hzero_mem : (0 : ℝ) ∈ integrableExpSet id measure := by
    -- At `t = 0`, the exponential integrand is the constant function `1`.
    simp [integrableExpSet]
  -- On the effective domain, `Λ` agrees with `cgf`, and `cgf` vanishes at the
  -- origin for every probability measure.
  rw [extendedLogMomentGeneratingFunction_eq_cgf_of_mem_integrableExpSet id measure hzero_mem]
  simp

/-- The two endpoint exponential moments provide an integrable
dominator for parameters in `[-1, 1]`. -/
private lemma integrable_endpointDominator :
    Integrable (fun x : ℝ ↦ Real.exp x + Real.exp (-x)) measure := by
  -- The endpoint parameters `t = ±1` are already known to lie in the effective
  -- domain, so their integrands add to the desired dominator.
  have hpos : (1 : ℝ) ∈ integrableExpSet id measure :=
    mem_of_abs_le_one (by simp)
  have hneg : (-1 : ℝ) ∈ integrableExpSet id measure :=
    mem_of_abs_le_one (by simp)
  have hExpPos : Integrable (fun x : ℝ ↦ Real.exp x) measure := by
    simpa [integrableExpSet] using hpos
  have hExpNeg : Integrable (fun x : ℝ ↦ Real.exp (-x)) measure := by
    simpa [integrableExpSet] using hneg
  exact hExpPos.add hExpNeg

/-- The moment-generating function tends to its endpoint values along
the one-sided filters `𝓝[≤] 1` and `𝓝[≥] (-1)`. -/
lemma tendsto_mgf_endpoints :
    Tendsto (fun t : ℝ ↦ mgf id measure t) (𝓝[≤] (1 : ℝ))
      (𝓝 (mgf id measure 1)) ∧
    Tendsto (fun t : ℝ ↦ mgf id measure t) (𝓝[≥] (-1 : ℝ))
      (𝓝 (mgf id measure (-1))) := by
  -- Dominated convergence applies on both one-sided endpoint filters with the
  -- common majorant `exp x + exp (-x)`.
  have hPointwiseBound {t x : ℝ} (ht : |t| ≤ 1) :
      ‖Real.exp (t * x)‖ ≤ Real.exp x + Real.exp (-x) := by
    have htx_le_abs : t * x ≤ |x| := by
      calc
        t * x ≤ |t * x| := le_abs_self _
        _ = |t| * |x| := by rw [abs_mul]
        _ ≤ 1 * |x| := by gcongr
        _ = |x| := by ring
    have hExpLe : Real.exp (t * x) ≤ Real.exp |x| := Real.exp_le_exp.mpr htx_le_abs
    cases le_or_gt 0 x with
    | inl hx_nonneg =>
        calc
          ‖Real.exp (t * x)‖ = Real.exp (t * x) := by
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          _ ≤ Real.exp |x| := hExpLe
          _ = Real.exp x := by simp [abs_of_nonneg hx_nonneg]
          _ ≤ Real.exp x + Real.exp (-x) := by
              exact le_add_of_nonneg_right (by positivity)
    | inr hx_neg =>
        calc
          ‖Real.exp (t * x)‖ = Real.exp (t * x) := by
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          _ ≤ Real.exp |x| := hExpLe
          _ = Real.exp (-x) := by simp [abs_of_nonpos hx_neg.le]
          _ ≤ Real.exp x + Real.exp (-x) := by
              exact le_add_of_nonneg_left (by positivity)
  constructor
  · -- Near `1` inside `Iic 1`, the parameter stays in `[-1,1]`.
    have hMeas :
        ∀ᶠ t in 𝓝[≤] (1 : ℝ),
          AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * x)) measure := by
      exact Eventually.of_forall fun t =>
        ((((continuous_const.mul continuous_id).rexp) :
          Continuous (fun x : ℝ ↦ Real.exp (t * x))).aestronglyMeasurable)
    have hBound :
        ∀ᶠ t in 𝓝[≤] (1 : ℝ),
          ∀ᵐ x ∂measure, ‖Real.exp (t * x)‖ ≤ Real.exp x + Real.exp (-x) := by
      have hIcc :
          ∀ᶠ t in 𝓝[≤] (1 : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 := by
        exact Icc_mem_nhdsLE (a := (-1 : ℝ)) (b := (1 : ℝ)) (by norm_num)
      filter_upwards [hIcc] with t htIcc
      have ht_abs : |t| ≤ 1 := by
        simpa [abs_le, Set.mem_Icc] using htIcc
      filter_upwards with x
      exact hPointwiseBound ht_abs
    have hLim :
        ∀ᵐ x ∂measure,
          Tendsto (fun t : ℝ ↦ Real.exp (t * x)) (𝓝[≤] (1 : ℝ)) (𝓝 (Real.exp (1 * x))) := by
      filter_upwards with x
      have hCont : Continuous (fun t : ℝ ↦ Real.exp (t * x)) := by
        fun_prop
      exact (hCont.continuousAt.tendsto).mono_left inf_le_left
    simpa [ProbabilityTheory.mgf, one_mul] using
      (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (μ := measure)
        (bound := fun x : ℝ ↦ Real.exp x + Real.exp (-x))
        hMeas hBound integrable_endpointDominator hLim)
  · -- The left endpoint is the mirrored dominated-convergence argument.
    have hMeas :
        ∀ᶠ t in 𝓝[≥] (-1 : ℝ),
          AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (t * x)) measure := by
      exact Eventually.of_forall fun t =>
        ((((continuous_const.mul continuous_id).rexp) :
          Continuous (fun x : ℝ ↦ Real.exp (t * x))).aestronglyMeasurable)
    have hBound :
        ∀ᶠ t in 𝓝[≥] (-1 : ℝ),
          ∀ᵐ x ∂measure, ‖Real.exp (t * x)‖ ≤ Real.exp x + Real.exp (-x) := by
      have hIcc :
          ∀ᶠ t in 𝓝[≥] (-1 : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 := by
        exact Icc_mem_nhdsGE (by norm_num : (-1 : ℝ) < 1)
      filter_upwards [hIcc] with t htIcc
      have ht_abs : |t| ≤ 1 := by
        simpa [abs_le, Set.mem_Icc] using htIcc
      filter_upwards with x
      exact hPointwiseBound ht_abs
    have hLim :
        ∀ᵐ x ∂measure,
          Tendsto (fun t : ℝ ↦ Real.exp (t * x)) (𝓝[≥] (-1 : ℝ)) (𝓝 (Real.exp ((-1) * x))) := by
      filter_upwards with x
      have hCont : Continuous (fun t : ℝ ↦ Real.exp (t * x)) := by
        fun_prop
      exact (hCont.continuousAt.tendsto).mono_left inf_le_left
    simpa [ProbabilityTheory.mgf] using
      (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (μ := measure)
        (bound := fun x : ℝ ↦ Real.exp x + Real.exp (-x))
        hMeas hBound integrable_endpointDominator hLim)

/-- The moment-generating function is left-continuous at the right
endpoint `t = 1`. -/
lemma continuousWithinAt_mgf_one :
    ContinuousWithinAt (fun t : ℝ ↦ mgf id measure t) (Set.Iic (1 : ℝ)) 1 := by
  -- `ContinuousWithinAt` is exactly the one-sided `Tendsto` statement.
  simpa only [ContinuousWithinAt] using tendsto_mgf_endpoints.1

/-- The moment-generating function is right-continuous at the left
endpoint `t = -1`. -/
lemma continuousWithinAt_mgf_neg_one :
    ContinuousWithinAt (fun t : ℝ ↦ mgf id measure t) (Set.Ici (-1 : ℝ)) (-1) := by
  -- This is the second component of the one-sided endpoint `Tendsto` lemma.
  simpa only [ContinuousWithinAt] using tendsto_mgf_endpoints.2

-- On `[-1, 1]`, identify `Λ` with `cgf id measure` and use the tail
-- bounds above plus dominated convergence to obtain continuity up to the endpoints. Global
-- continuity fails because `Λ (±1)` is finite while `Λ t = ⊤` immediately outside the interval.
/-- The logarithmic moment-generating function for the density
`x ↦ c⁻¹ exp (-|x|) / (1 + |x|^3)` is continuous on its effective domain `[-1, 1]`, but it is not
continuous on all of `ℝ` because it jumps to `⊤` outside that interval. -/
theorem continuousOn_extendedCgf_and_not_continuous :
    ContinuousOn (Λ(id; measure)) (integrableExpSet id measure) ∧
      ¬ Continuous (Λ(id; measure)) := by
  constructor
  · -- After identifying the effective domain with `[-1,1]`, treat interior points
    -- analytically and the endpoints by one-sided continuity of `mgf` and `log`.
    rw [integrableExpSet_eq_Icc]
    intro t ht
    have hEqOn :
        ∀ y ∈ Set.Icc (-1 : ℝ) 1,
          Λ(id; measure) y = (cgf id measure y : EReal) := by
      intro y hy
      exact extendedLogMomentGeneratingFunction_eq_cgf_of_mem_integrableExpSet id measure
        (by simpa [integrableExpSet_eq_Icc] using hy)
    by_cases hRight : t = 1
    · subst hRight
      have hMem : (1 : ℝ) ∈ integrableExpSet id measure := by
        simpa [integrableExpSet_eq_Icc]
      have hInt :
          Integrable (fun x : ℝ ↦ Real.exp (1 * x)) measure := by
        simpa [integrableExpSet] using hMem
      have hMgf :
          ContinuousWithinAt (fun t : ℝ ↦ mgf id measure t)
            (Set.Icc (-1 : ℝ) 1) 1 := by
        simpa [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE
          (a := (-1 : ℝ)) (b := (1 : ℝ)) (by norm_num)] using
          continuousWithinAt_mgf_one
      have hCgf :
          ContinuousWithinAt (fun t : ℝ ↦ cgf id measure t)
            (Set.Icc (-1 : ℝ) 1) 1 := by
        -- `cgf = log ∘ mgf`, and `mgf` stays positive at the endpoint.
        simpa [ProbabilityTheory.cgf] using hMgf.log (ProbabilityTheory.mgf_pos hInt).ne'
      have hEReal :
          ContinuousWithinAt (fun t : ℝ ↦ (cgf id measure t : EReal))
            (Set.Icc (-1 : ℝ) 1) 1 := by
        exact continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt hCgf
      exact (continuousWithinAt_congr_of_mem hEqOn ht).2 hEReal
    · by_cases hLeft : t = -1
      · subst hLeft
        have hMem : (-1 : ℝ) ∈ integrableExpSet id measure := by
          simpa [integrableExpSet_eq_Icc]
        have hInt :
            Integrable (fun x : ℝ ↦ Real.exp ((-1) * x)) measure := by
          simpa [integrableExpSet] using hMem
        have hMgf :
            ContinuousWithinAt (fun t : ℝ ↦ mgf id measure t)
              (Set.Icc (-1 : ℝ) 1) (-1) := by
          exact continuousWithinAt_mgf_neg_one.mono fun _ hx ↦ hx.1
        have hCgf :
            ContinuousWithinAt (fun t : ℝ ↦ cgf id measure t)
              (Set.Icc (-1 : ℝ) 1) (-1) := by
          -- Apply the same `log ∘ mgf` argument at the left endpoint.
          simpa [ProbabilityTheory.cgf] using hMgf.log (ProbabilityTheory.mgf_pos hInt).ne'
        have hEReal :
            ContinuousWithinAt (fun t : ℝ ↦ (cgf id measure t : EReal))
              (Set.Icc (-1 : ℝ) 1) (-1) := by
          exact continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt hCgf
        exact (continuousWithinAt_congr_of_mem hEqOn ht).2 hEReal
      · have hInterior : t ∈ Set.Ioo (-1 : ℝ) 1 := by
          constructor
          · exact lt_of_le_of_ne ht.1 (Ne.symm hLeft)
          · exact lt_of_le_of_ne ht.2 hRight
        have hAnalytic :
            AnalyticAt ℝ (cgf id measure) t := by
          have hInteriorMem : t ∈ interior (integrableExpSet id measure) := by
            rw [integrableExpSet_eq_Icc, interior_Icc]
            exact hInterior
          exact ProbabilityTheory.analyticAt_cgf (X := id) (μ := measure) hInteriorMem
        have hEReal :
            ContinuousWithinAt (fun t : ℝ ↦ (cgf id measure t : EReal))
              (Set.Icc (-1 : ℝ) 1) t := by
          have hReal : ContinuousAt (cgf id measure) t := hAnalytic.continuousAt
          exact continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt
            hReal.continuousWithinAt
        exact (continuousWithinAt_congr_of_mem hEqOn ht).2 hEReal
  · -- Approaching `1` from the right forces `Λ` to stay equal to `⊤`, so global
    -- continuity would contradict the finite value at the endpoint.
    intro hcont
    let u : ℕ → ℝ := fun n ↦ 1 + ((n : ℝ) + 1)⁻¹
    have hu_tendsto : Tendsto u atTop (𝓝 (1 : ℝ)) := by
      have hNat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop := by
        exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hInv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp hNat
      simpa [u] using tendsto_const_nhds.add hInv
    have hSeqTop :
        (fun n : ℕ ↦ Λ(id; measure) (u n)) = fun _ : ℕ ↦ (⊤ : EReal) := by
      funext n
      apply extendedLogMomentGeneratingFunction_eq_top_of_not_mem_integrableExpSet id measure
      apply not_mem_of_one_lt
      have hInvPos : 0 < ((n : ℝ) + 1)⁻¹ := by
        positivity
      linarith
    have hTendstoTop :
        Tendsto (fun n : ℕ ↦ Λ(id; measure) (u n)) atTop (𝓝 (⊤ : EReal)) := by
      rw [hSeqTop]
      exact tendsto_const_nhds
    have hTendstoAtOne :
        Tendsto (fun n : ℕ ↦ Λ(id; measure) (u n)) atTop
          (𝓝 (Λ(id; measure) 1)) :=
      hcont.continuousAt.tendsto.comp hu_tendsto
    have hMem : (1 : ℝ) ∈ integrableExpSet id measure := by
      simpa [integrableExpSet_eq_Icc]
    have hFinite : Λ(id; measure) 1 ≠ (⊤ : EReal) := by
      rw [extendedLogMomentGeneratingFunction_eq_cgf_of_mem_integrableExpSet id measure hMem]
      simp
    exact hFinite (tendsto_nhds_unique hTendstoAtOne hTendstoTop)

end ProbabilityTheory.CubicWeightedLaplace
