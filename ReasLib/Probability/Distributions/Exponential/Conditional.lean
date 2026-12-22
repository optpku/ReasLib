/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.Exponential
public import ReasLib.Probability.HasCondDistrib
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Kernel.Integral
import ReasLib.Probability.Distributions.Uniform
import ReasLib.Probability.JointDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditioning independent exponential variables

For two independent exponential variables with a common rate `θ`,
conditioning on the first leaves the second's law exponential. The
conditional mean of their minimum, given the first value `x`, is
`(1 - exp (-θ * x)) / θ`. Conditional on their sum `s`, the first
variable is uniform on `[0, s]`, giving conditional mean `s / 2` and the
corresponding uniform cumulative distribution function.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 8.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- For independent variables `X₁` and `X₂` with the same exponential law, the conditional
distribution of `X₂` given `X₁` agrees with the constant exponential kernel almost everywhere
under the law of `X₁`. -/
theorem condDistrib_ae_eq_const_expMeasure_of_indepFun {X₁ X₂ : Ω → ℝ} {θ : ℝ}
    (hX₁_exp : HasLaw X₁ (expMeasure θ) P) (hX₂_exp : HasLaw X₂ (expMeasure θ) P)
    (h_indep : X₁ ⟂ᵢ[P] X₂) :
    condDistrib X₂ X₁ P =ᵐ[P.map X₁] Kernel.const ℝ (expMeasure θ) := by
  have hCond := (h_indep.hasCondDistrib_const hX₁_exp.aemeasurable
    hX₂_exp.aemeasurable).condDistrib_ae_eq
  rwa [hX₂_exp.map_eq] at hCond

/-- If `X₁` is measurable and `X₁` and `X₂` are independent with common exponential
rate `θ`, the conditional expectation of their minimum given `X₁` is almost surely
`(1 - exp (-(θ * X₁))) / θ`. The law hypotheses on the probability space force `θ > 0`. -/
theorem condExp_min_of_indep_exp_ae_eq {X₁ X₂ : Ω → ℝ} {θ : ℝ}
    (hX₁_meas : Measurable X₁)
    (hX₁_exp : HasLaw X₁ (expMeasure θ) P) (hX₂_exp : HasLaw X₂ (expMeasure θ) P)
    (h_indep : X₁ ⟂ᵢ[P] X₂) :
    P[fun ω ↦ X₁ ω ⊓ X₂ ω | MeasurableSpace.comap X₁ (borel ℝ)] =ᵐ[P]
      fun ω ↦ (1 - Real.exp (-(θ * X₁ ω))) / θ := by
  -- Proof comment: first rewrite the conditional expectation as an integral against the
  -- conditional law of `X₂` given `X₁`, then replace that kernel by the constant exponential law.
  have hθ : 0 < θ := hX₁_exp.expMeasure_rate_pos
  have hmin_meas : StronglyMeasurable fun z : ℝ × ℝ ↦ z.1 ⊓ z.2 := by
    fun_prop
  have hmin_int : Integrable (fun ω ↦ X₁ ω ⊓ X₂ ω) P :=
    integrable_min_of_hasLaw_expMeasure hX₁_exp hX₂_exp
  have hcond :
      P[fun ω ↦ X₁ ω ⊓ X₂ ω | MeasurableSpace.comap X₁ (borel ℝ)] =ᵐ[P]
        fun ω ↦ ∫ y, X₁ ω ⊓ y ∂condDistrib X₂ X₁ P (X₁ ω) := by
    rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact condExp_prod_ae_eq_integral_condDistrib
      hX₁_meas hX₂_exp.aemeasurable hmin_meas hmin_int
  have hkernel :
      (fun ω ↦ condDistrib X₂ X₁ P (X₁ ω)) =ᵐ[P]
        fun ω ↦ Kernel.const ℝ (expMeasure θ) (X₁ ω) :=
    (condDistrib_ae_eq_const_expMeasure_of_indepFun hX₁_exp hX₂_exp h_indep).comp_tendsto
      (Measure.tendsto_ae_map hX₁_exp.aemeasurable)
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ X₁ ω := hX₁_exp.ae_nonneg_of_expMeasure
  filter_upwards [hcond, hkernel, hnonneg] with ω hω_cond hω_kernel hω_nonneg
  rw [hω_cond, hω_kernel, Kernel.integral_const]
  exact integral_min_expMeasure_of_nonneg hθ hω_nonneg

/-- The exponential law is `volume.withDensity (exponentialPDF θ)`. -/
private lemma expMeasure_eq_withDensity_exponentialPDF (θ : ℝ) :
    expMeasure θ = (volume : Measure ℝ).withDensity (exponentialPDF θ) := by
  rfl

/-- Pushing a product `withDensity` measure through the shear
`(x, y) ↦ (x + y, x)` rewrites the density by the inverse map `(s, x) ↦ (x, s - x)`. -/
private lemma map_sumLeft_withDensity (f : ℝ → ℝ → ENNReal) :
    Measure.map (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.1))
      ((((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
        fun z : ℝ × ℝ ↦ f z.1 z.2))
      = (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
          fun z : ℝ × ℝ ↦ f z.2 (z.1 - z.2)) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.shearAddRight ℝ).trans MeasurableEquiv.prodComm
  have hshear : MeasurePreserving (MeasurableEquiv.shearAddRight ℝ) μ μ := by
    exact measurePreserving_prod_add (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
  have hswap : MeasurePreserving Prod.swap μ μ := by
    refine ⟨measurable_swap, ?_⟩
    simpa [μ] using (Measure.prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)))
  have hpres : MeasurePreserving e μ μ := by
    exact hswap.comp hshear
  ext s hs
  rw [show Measure.map (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.1))
      (μ.withDensity fun z : ℝ × ℝ ↦ f z.1 z.2) s
        = Measure.map e (μ.withDensity fun z : ℝ × ℝ ↦ f z.1 z.2) s by
      rfl]
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ hs,
    withDensity_apply _ (e.measurable hs)]
  -- Proof comment: rewrite the restricted integral on `e ⁻¹' s` as an unrestricted integral of
  -- an indicator, transport it across the measurable equivalence, then identify the inverse map.
  calc
    ∫⁻ z in e ⁻¹' s, f z.1 z.2 ∂μ
      = ∫⁻ z, Set.indicator (e ⁻¹' s) (fun z : ℝ × ℝ ↦ f z.1 z.2) z ∂μ := by
          rw [lintegral_indicator (e.measurable hs)]
    _ = ∫⁻ z, Set.indicator s (fun z : ℝ × ℝ ↦ f z.2 (z.1 - z.2)) (e z) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards with z
          have hsub : z.1 + z.2 - z.1 = z.2 := by ring
          by_cases hz : z ∈ e ⁻¹' s
          · have hz' : e z ∈ s := hz
            rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
            have hsnd : (e z).2 = z.1 := by
              rfl
            have hfstsub : (e z).1 - (e z).2 = z.2 := by
              change z.1 + z.2 - z.1 = z.2
              exact hsub
            have hfstsub' : (e z).1 - z.1 = z.2 := by
              simpa [hsnd] using hfstsub
            rw [hsnd, hfstsub']
          · have hz' : e z ∉ s := hz
            rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
    _ = ∫⁻ z, Set.indicator s (fun z : ℝ × ℝ ↦ f z.2 (z.1 - z.2)) z ∂Measure.map e μ := by
          symm
          simpa using
            (lintegral_map_equiv (μ := μ)
              (f := Set.indicator s (fun z : ℝ × ℝ ↦ f z.2 (z.1 - z.2))) e)
    _ = ∫⁻ z, Set.indicator s (fun z : ℝ × ℝ ↦ f z.2 (z.1 - z.2)) z ∂μ := by
          rw [hpres.map_eq]
    _ = ∫⁻ z in s, f z.2 (z.1 - z.2) ∂μ := by
          rw [lintegral_indicator hs]

/-- The shear image of the exponential product law has density
`θ ^ 2 * exp (-(θ * s))` on `0 ≤ x ≤ s`, with zero density outside this wedge. -/
private noncomputable def wedgeDensity (θ : ℝ) (s x : ℝ) : ℝ≥0∞ :=
  Set.indicator (Set.Icc 0 s)
    (fun _ : ℝ ↦ ENNReal.ofReal (θ ^ 2 * Real.exp (-(θ * s)))) x

/-- The wedge density is measurable on `ℝ × ℝ`. -/
private lemma measurable_wedgeDensity (θ : ℝ) :
    Measurable fun z : ℝ × ℝ ↦ wedgeDensity θ z.1 z.2 := by
  let A : Set (ℝ × ℝ) := {z | 0 ≤ z.2 ∧ z.2 ≤ z.1}
  have hA : MeasurableSet A := by
    change MeasurableSet {z : ℝ × ℝ | 0 ≤ z.2 ∧ z.2 ≤ z.1}
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have hconst : Measurable fun z : ℝ × ℝ ↦
      ENNReal.ofReal (θ ^ 2 * Real.exp (-(θ * z.1))) := by
    have : Measurable fun z : ℝ × ℝ ↦ θ ^ 2 * Real.exp (-(θ * z.1)) := by
      fun_prop
    exact this.ennreal_ofReal
  exact hconst.piecewise hA measurable_const

/-- After the shear `(x, y) ↦ (x + y, x)`, the exponential product
density becomes the wedge density on `{(s, x) | 0 ≤ x ≤ s}`. -/
private lemma expProdDensity_after_sumLeft_eq_wedgeDensity {θ : ℝ} (hθ : 0 < θ) :
    (fun z : ℝ × ℝ ↦ exponentialPDF θ z.2 * exponentialPDF θ (z.1 - z.2))
      = fun z ↦ wedgeDensity θ z.1 z.2 := by
  funext z
  by_cases hz : z.2 ∈ Set.Icc (0 : ℝ) z.1
  · rcases hz with ⟨hz0, hz1⟩
    have hzsub : 0 ≤ z.1 - z.2 := sub_nonneg.mpr hz1
    have hnonneg : 0 ≤ θ * Real.exp (-(θ * z.2)) :=
      mul_nonneg hθ.le (le_of_lt (Real.exp_pos _))
    have hmem : z.2 ∈ Set.Icc 0 z.1 := ⟨hz0, hz1⟩
    rw [wedgeDensity, Set.indicator_of_mem hmem,
      exponentialPDF_of_nonneg hz0, exponentialPDF_of_nonneg hzsub, ← ENNReal.ofReal_mul hnonneg]
    congr 1
    calc
      (θ * Real.exp (-(θ * z.2))) * (θ * Real.exp (-(θ * (z.1 - z.2))))
          = θ ^ 2 * (Real.exp (-(θ * z.2)) * Real.exp (-(θ * (z.1 - z.2)))) := by
              ring
      _ = θ ^ 2 * Real.exp (-(θ * z.1)) := by
            congr 1
            rw [← Real.exp_add]
            congr 1
            ring
  · rw [wedgeDensity, Set.indicator_of_notMem hz]
    by_cases hz0 : 0 ≤ z.2
    · have hzsub : z.1 - z.2 < 0 := by
        have hnot : ¬ z.2 ≤ z.1 := by
          intro hz1
          exact hz ⟨hz0, hz1⟩
        linarith
      rw [exponentialPDF_of_nonneg hz0, exponentialPDF_of_neg hzsub]
      simp
    · have hzneg : z.2 < 0 := by linarith
      rw [exponentialPDF_of_neg hzneg]
      simp

/-- The shear image of the exponential product law has the wedge
density with respect to `volume.prod volume`. -/
private lemma shearMapExpProd_eq_withDensityWedge {θ : ℝ} (hθ : 0 < θ) :
    Measure.map (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.1)) ((expMeasure θ).prod (expMeasure θ))
      = (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
          fun z : ℝ × ℝ ↦ wedgeDensity θ z.1 z.2) := by
  have hexp_meas : Measurable (exponentialPDF θ) := by
    exact (measurable_exponentialPDFReal θ).ennreal_ofReal
  calc
    Measure.map (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.1)) ((expMeasure θ).prod (expMeasure θ))
      = Measure.map (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.1))
          ((((volume : Measure ℝ).withDensity (exponentialPDF θ)).prod
            ((volume : Measure ℝ).withDensity (exponentialPDF θ)))) := by
              rw [expMeasure_eq_withDensity_exponentialPDF]
    _ = Measure.map (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.1))
          ((((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
            fun z : ℝ × ℝ ↦ exponentialPDF θ z.1 * exponentialPDF θ z.2)) := by
              rw [MeasureTheory.prod_withDensity hexp_meas hexp_meas]
    _ = (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
          fun z : ℝ × ℝ ↦ exponentialPDF θ z.2 * exponentialPDF θ (z.1 - z.2)) := by
            simpa using
              map_sumLeft_withDensity (fun x y ↦ exponentialPDF θ x * exponentialPDF θ y)
    _ = (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
          fun z : ℝ × ℝ ↦ wedgeDensity θ z.1 z.2) := by
            congr 1
            exact expProdDensity_after_sumLeft_eq_wedgeDensity hθ

/-- The first marginal of the wedge density is the Gamma(2)-type
density `s ↦ θ² s exp (-(θ s))` on `(0, ∞)`. -/
private lemma firstMarginalWedgeDensity_of_pos {θ s : ℝ} (hs : 0 < s) :
    fstMarginalDensity (wedgeDensity θ) s
      = ENNReal.ofReal (θ ^ 2 * Real.exp (-(θ * s)) * s) := by
  -- Proof comment: on the positive fiber, the wedge density is a constant on `Icc 0 s`.
  change (∫⁻ x, Set.indicator (Set.Icc 0 s)
    (fun _ : ℝ ↦ ENNReal.ofReal (θ ^ 2 * Real.exp (-(θ * s)))) x ∂(volume : Measure ℝ)) = _
  rw [lintegral_indicator measurableSet_Icc, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_mul' hs.le]

/-- On a positive fiber, the wedge density normalized by its first
marginal is the constant density `1 / s` on `Icc 0 s`. -/
private lemma wedgeDensityRatio_eq_indicator_of_pos {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) :
    (fun x : ℝ ↦ wedgeDensity θ s x / fstMarginalDensity (wedgeDensity θ) s)
      = Set.indicator (Set.Icc 0 s) (fun _ : ℝ ↦ ENNReal.ofReal (1 / s)) := by
  have hfm : fstMarginalDensity (wedgeDensity θ) s
      = ENNReal.ofReal (θ ^ 2 * Real.exp (-(θ * s)) * s) :=
    firstMarginalWedgeDensity_of_pos hs
  have hconst_pos : 0 < θ ^ 2 * Real.exp (-(θ * s)) := by
    exact mul_pos (sq_pos_of_pos hθ) (Real.exp_pos _)
  funext x
  by_cases hx : x ∈ Set.Icc (0 : ℝ) s
  · rw [wedgeDensity, Set.indicator_of_mem hx, hfm, Set.indicator_of_mem hx]
    rw [← ENNReal.ofReal_div_of_pos (mul_pos hconst_pos hs)]
    congr 1
    field_simp [hconst_pos.ne', hs.ne']
  · simp [wedgeDensity, hfm, hx]

/-- For `s > 0`, the density-ratio kernel of the wedge density is the
conditioned Lebesgue measure on `Set.Icc 0 s`. -/
private lemma wedgeKernel_eq_uniformIccZero_of_pos {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) :
    Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
      (fun s x ↦ wedgeDensity θ s x / fstMarginalDensity (wedgeDensity θ) s) s
      = volume[|Set.Icc 0 s] := by
  have hw_meas : Measurable fun z : ℝ × ℝ ↦ wedgeDensity θ z.1 z.2 :=
    measurable_wedgeDensity θ
  have hfm_meas : Measurable (fun s : ℝ ↦ fstMarginalDensity (wedgeDensity θ) s) := by
    simpa [fstMarginalDensity] using
      hw_meas.lintegral_prod_right'
  have hratio_meas :
      Measurable (Function.uncurry
        fun s x ↦ wedgeDensity θ s x / fstMarginalDensity (wedgeDensity θ) s) :=
    hw_meas.div (hfm_meas.comp measurable_fst)
  ext t ht
  rw [Kernel.withDensity_apply' (Kernel.const ℝ (volume : Measure ℝ)) hratio_meas,
    Kernel.const_apply, wedgeDensityRatio_eq_indicator_of_pos hθ hs,
    lintegral_indicator measurableSet_Icc]
  rw [ProbabilityTheory.cond_apply' ht (volume : Measure ℝ), Real.volume_Icc]
  simp [ENNReal.ofReal_inv_of_pos hs, Set.inter_comm]

omit [IsProbabilityMeasure P] in
/-- A variable with exponential law is almost surely strictly
positive. -/
private lemma aePosOfHasLawExp {X : Ω → ℝ} {θ : ℝ} (hX : HasLaw X (expMeasure θ) P) :
    ∀ᵐ ω ∂P, 0 < X ω := by
  have hnonneg : ∀ᵐ ω ∂P, 0 ≤ X ω := hX.ae_nonneg_of_expMeasure
  have hsingleton : expMeasure θ ({0} : Set ℝ) = 0 := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ (measurableSet_singleton 0)]
    simp
  have hne_zero_exp : ∀ᵐ x ∂expMeasure θ, x ≠ 0 := by
    rw [ae_iff]
    simp
  have hne_zero : ∀ᵐ ω ∂P, X ω ≠ 0 := by
    have hp : Measurable fun x : ℝ ↦ x ≠ 0 := by fun_prop
    exact (hX.ae_iff (p := fun x : ℝ ↦ x ≠ 0) hp).2 hne_zero_exp
  -- Proof comment: nonnegativity plus almost-sure avoidance of the singleton `{0}` gives strict
  -- positivity.
  filter_upwards [hnonneg, hne_zero] with ω hω_nonneg hω_ne
  exact lt_of_le_of_ne hω_nonneg (Ne.symm hω_ne)

/-- The mean of the conditioned Lebesgue measure on `Set.Icc 0 s` is
`s / 2`. -/
private lemma integralId_uniformIccZero {s : ℝ} (hs : 0 ≤ s) :
    ∫ t, t ∂(volume[|Set.Icc 0 s] : Measure ℝ) = s / 2 := by
  by_cases hs0 : s = 0
  · subst hs0
    simp [ProbabilityTheory.cond]
  have hs' : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  rw [ProbabilityTheory.cond, MeasureTheory.integral_smul_measure]
  -- Proof comment: after unfolding the conditioned measure, only the interval integral of `id`
  -- over `[0, s]` remains.
  rw [show (∫ t, t ∂(volume.restrict (Set.Icc 0 s) : Measure ℝ)) =
      ∫ t in Set.Icc 0 s, t ∂(volume : Measure ℝ) by
    rfl]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs, integral_id,
    Real.volume_Icc]
  have hsub : s - 0 = s := by ring
  rw [hsub]
  have hinv : ((ENNReal.ofReal s)⁻¹).toReal = 1 / s := by
    simp [ENNReal.toReal_inv, hs]
  rw [hinv, smul_eq_mul]
  field_simp [hs'.ne']
  ring

/-- On a positive interval `Set.Icc 0 s`, the conditioned Lebesgue
measure of `Set.Iic x` is `1` for `s ≤ x` and `x / s` otherwise. -/
private lemma uniformIccZero_real_Iic_of_pos {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    ((volume[|Set.Icc 0 s] : Measure ℝ).real (Set.Iic x)) = if s ≤ x then 1 else x / s := by
  have hne_zero : (volume : Measure ℝ) (Set.Icc 0 s) ≠ 0 := by
    rw [Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_ne_zero_iff.mpr hs
  have hne_top : (volume : Measure ℝ) (Set.Icc 0 s) ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hprob : IsProbabilityMeasure (volume[|Set.Icc 0 s] : Measure ℝ) :=
    cond_isProbabilityMeasure_of_finite hne_zero hne_top
  rw [← @cdf_eq_real (volume[|Set.Icc 0 s] : Measure ℝ) hprob x]
  by_cases hsx : s ≤ x
  · simp [cdf_cond_volume_Icc hs x, not_lt_of_ge hx, not_lt_of_ge hsx, hsx]
  · simp [cdf_cond_volume_Icc hs x, not_lt_of_ge hx, lt_of_not_ge hsx, hsx]

section

variable {X Y : Ω → ℝ} {θ : ℝ}

/-- For measurable independent variables `X` and `Y` of common exponential rate `θ`,
the regular conditional law of `X` given `X + Y = s` is Lebesgue measure conditioned
on `[0, s]` for almost every `s` under the law of the sum. -/
theorem condDistrib_left_given_sum_exp_ae_eq_cond_volume_Icc
    (hX : HasLaw X (expMeasure θ) P) (hY : HasLaw Y (expMeasure θ) P)
    (hX_meas : Measurable X) (hY_meas : Measurable Y) (hXY : X ⟂ᵢ[P] Y) :
    ∀ᵐ s ∂P.map (X + Y), condDistrib X (X + Y) P s = volume[|Set.Icc 0 s] := by
  have hθ : 0 < θ := hX.expMeasure_rate_pos
  have hpair_law :
      HasLaw (fun ω ↦ (X ω, Y ω)) ((expMeasure θ).prod (expMeasure θ)) P :=
    hXY.hasLaw_prod hX hY
  have hsum_left_law :
      HasLaw (fun ω ↦ (X ω + Y ω, X ω))
        (((volume : Measure ℝ).prod (volume : Measure ℝ)).withDensity
          fun z : ℝ × ℝ ↦ wedgeDensity θ z.1 z.2) P := by
    have hshear_law :
        HasLaw (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.1))
          (Measure.map (fun z : ℝ × ℝ ↦ (z.1 + z.2, z.1))
            ((expMeasure θ).prod (expMeasure θ)))
          ((expMeasure θ).prod (expMeasure θ)) := by
      exact ⟨((measurable_fst.add measurable_snd).prodMk measurable_fst).aemeasurable, rfl⟩
    -- Proof comment: transport the product exponential law through the shear `(x, y) ↦ (x + y, x)`.
    rw [← shearMapExpProd_eq_withDensityWedge hθ]
    exact hshear_law.comp hpair_law
  have hcondKernel :
      condDistrib X (X + Y) P =ᵐ[P.map (X + Y)]
        Kernel.withDensity (Kernel.const ℝ (volume : Measure ℝ))
          (fun s x ↦ wedgeDensity θ s x / fstMarginalDensity (wedgeDensity θ) s) := by
    simpa using
      (condDistrib_ae_eq_densityRatio
        (P := P) (X := X + Y) (Y := X) (f := wedgeDensity θ)
        (measurable_wedgeDensity θ) hsum_left_law)
  have hsum_pos :
      ∀ᵐ s ∂P.map (X + Y), 0 < s := by
    exact
      (MeasureTheory.ae_map_iff (μ := P) (f := fun ω ↦ X ω + Y ω)
        (hf := (hX_meas.add hY_meas).aemeasurable)
        (hp := measurableSet_Ioi)).2 <|
        by
          filter_upwards [aePosOfHasLawExp hX, aePosOfHasLawExp hY] with ω hωX hωY
          simpa [Set.mem_Ioi] using add_pos hωX hωY
  filter_upwards [hcondKernel, hsum_pos] with s hs_kernel hs_pos
  rw [hs_kernel]
  simpa using wedgeKernel_eq_uniformIccZero_of_pos hθ hs_pos

-- Proof sketch: the pair `(X, Y)` is exchangeable because `X` and `Y` are independent with the
-- same exponential law. Hence the conditional expectations of `X` and `Y` given `X + Y` agree
-- almost surely. Summing them and using that `X + Y` is measurable with respect to its own
-- generated σ-algebra yields `2 * E[X | X + Y] = X + Y`.
/-- If the measurable variables `X` and `Y` are independent
and both have exponential law with common rate `θ`, then the conditional expectation of `X` given
`X + Y` is almost surely half of the sum. -/
theorem condExp_left_given_sum_exp_ae_eq_half
    (hX : HasLaw X (expMeasure θ) P) (hY : HasLaw Y (expMeasure θ) P)
    (hX_meas : Measurable X) (hY_meas : Measurable Y) (hXY : X ⟂ᵢ[P] Y) :
    P[X | MeasurableSpace.comap (X + Y) (borel ℝ)] =ᵐ[P] (X + Y) / 2 := by
  have hkernel :
      (fun ω ↦ condDistrib X (X + Y) P (X ω + Y ω)) =ᵐ[P]
        fun ω ↦ volume[|Set.Icc 0 (X ω + Y ω)] := by
    exact ae_eq_comp (hX_meas.add hY_meas).aemeasurable
      (condDistrib_left_given_sum_exp_ae_eq_cond_volume_Icc hX hY hX_meas hY_meas hXY)
  have hsum_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω + Y ω := by
    filter_upwards [hX.ae_nonneg_of_expMeasure, hY.ae_nonneg_of_expMeasure] with ω hωX hωY
    linarith
  have hcondInt :
      P[X | MeasurableSpace.comap (X + Y) (borel ℝ)] =ᵐ[P]
        fun ω ↦ ∫ x, x ∂condDistrib X (X + Y) P (X ω + Y ω) := by
    -- Proof comment: rewrite the conditional expectation as the integral of `id` against the
    -- conditional distribution of `X` given `X + Y`.
    rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact condExp_ae_eq_integral_condDistrib
      (hX_meas.add hY_meas) hX_meas.aemeasurable stronglyMeasurable_id hX.integrable_of_expMeasure
  filter_upwards [hcondInt, hkernel, hsum_nonneg] with ω hω hκ hnonneg
  rw [hω, hκ]
  simpa using integralId_uniformIccZero hnonneg

-- Proof sketch: evaluate the conditional-distribution formula on the event `(-∞, x]`. The
-- conditioned Lebesgue measure on `[0, s]` gives mass `1` when `s ≤ x` and `x / s` when `s > x`.
/-- If the measurable variables `X` and `Y` are independent and both have exponential law
with common rate `θ`, then for every `x ≥ 0` the conditional probability of the event `X ≤ x`
given `X + Y` is almost surely the truncated-uniform cdf on the random interval `[0, X + Y]`. -/
theorem condProb_left_le_given_sum_exp_ae_eq {x : ℝ} (hx : 0 ≤ x)
    (hX : HasLaw X (expMeasure θ) P) (hY : HasLaw Y (expMeasure θ) P)
    (hX_meas : Measurable X) (hY_meas : Measurable Y) (hXY : X ⟂ᵢ[P] Y) :
    P⟦X ⁻¹' Set.Iic x | MeasurableSpace.comap (X + Y) (borel ℝ)⟧ =ᵐ[P]
      fun ω ↦ if X ω + Y ω ≤ x then 1 else x / (X ω + Y ω) := by
  have hkernel :
      (fun ω ↦ condDistrib X (X + Y) P (X ω + Y ω)) =ᵐ[P]
        fun ω ↦ volume[|Set.Icc 0 (X ω + Y ω)] := by
    exact ae_eq_comp (hX_meas.add hY_meas).aemeasurable
      (condDistrib_left_given_sum_exp_ae_eq_cond_volume_Icc hX hY hX_meas hY_meas hXY)
  have hsum_pos : ∀ᵐ ω ∂P, 0 < X ω + Y ω := by
    filter_upwards [aePosOfHasLawExp hX, aePosOfHasLawExp hY] with ω hωX hωY
    linarith
  have hcondProb :
      P⟦X ⁻¹' Set.Iic x | MeasurableSpace.comap (X + Y) (borel ℝ)⟧ =ᵐ[P]
        fun ω ↦ (condDistrib X (X + Y) P (X ω + Y ω)).real (Set.Iic x) := by
    rw [← BorelSpace.measurable_eq (α := ℝ)]
    exact (condDistrib_ae_eq_condExp
      (hX_meas.add hY_meas) hX_meas measurableSet_Iic).symm
  filter_upwards [hcondProb, hkernel, hsum_pos] with ω hω hκ hpos
  rw [hω, hκ]
  simpa using uniformIccZero_real_Iic_of_pos hx hpos

end

end ProbabilityTheory
