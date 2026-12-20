/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropy functional of a real-valued function

The integral entropy functional satisfies almost-everywhere congruence and vanishes on constants
under a probability measure. Jensen's inequality for the convex function `x ↦ x * log x`
implies nonnegativity under the corresponding integrability assumptions. For bounded continuous
tests, entropy is continuous in the weak topology on probability measures.
-/

@[expose] public section

open MeasureTheory Real Set Filter Topology

noncomputable section

namespace LogSobolev

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The entropy of a real-valued function `f` with respect to a measure `μ` is
`∫ f log f dμ - (∫ f dμ) log (∫ f dμ)`, with Bochner integrals.
For nonnegative `f` on a probability space, this measures its spread relative to the
constant function with the same integral. For a probability density with `∫ f dμ = 1`,
the formula reduces to `∫ f log f dμ`, the negative of the entropy of the density. -/
def entropy (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ ω, f ω * log (f ω) ∂μ - (∫ ω, f ω ∂μ) * log (∫ ω, f ω ∂μ)

/-- Alternative notation: Ent_μ(f) -/
notation "Ent[" f "; " μ "]" => entropy μ f

/-!
## Basic Properties
-/

/-- Every real constant function has zero entropy with respect to a probability measure. -/
theorem entropy_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) :
    entropy μ (fun _ => c) = 0 := by
  simp only [entropy, integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- If f = g a.e., then their entropies are equal. -/
theorem entropy_congr {f g : Ω → ℝ}
    (hfg : f =ᵐ[μ] g) : entropy μ f = entropy μ g := by
  unfold entropy
  have h1 : ∫ ω, f ω * log (f ω) ∂μ = ∫ ω, g ω * log (g ω) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hfg] with ω hω
    rw [hω]
  have h2 : ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ := integral_congr_ae hfg
  rw [h1, h2]

/-- An integrable, almost everywhere nonnegative function of mean zero
under a probability measure has zero entropy. -/
lemma entropy_eq_zero_of_mean_zero [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY_nn : 0 ≤ᵐ[μ] Y) (hY_int : Integrable Y μ)
    (hY_mean_zero : ∫ ω, Y ω ∂μ = 0) :
    entropy μ Y = 0 := by
  -- When E[Y] = 0 and Y ≥ 0 a.e., we have Y = 0 a.e.
  have hY_zero : Y =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hY_nn hY_int).mp hY_mean_zero
  -- Entropy of 0 is 0
  calc entropy μ Y = entropy μ (fun _ => 0) := entropy_congr hY_zero
    _ = 0 := entropy_const μ 0

/-- For a fixed bounded continuous real test `f`, its entropy is continuous as a
function of the probability measure in the weak topology. Both `f` and
`x ↦ f x * log (f x)` are bounded continuous tests. -/
theorem continuous_entropy_probabilityMeasure [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    (f : BoundedContinuousFunction Ω ℝ) :
    Continuous (fun μ : ProbabilityMeasure Ω ↦ entropy μ.toMeasure f) := by
  let g : BoundedContinuousFunction Ω ℝ :=
    { toFun := fun x ↦ f x * log (f x)
      continuous_toFun := Real.continuous_mul_log.comp f.continuous
      map_bounded' := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (Real.continuous_mul_log.continuousOn (s := Icc (-‖f‖) ‖f‖))
        refine ⟨2 * C, BoundedContinuousFunction.dist_le_two_norm' ?_⟩
        exact fun x ↦ hC (f x) ⟨f.neg_norm_le_apply x, f.apply_le_norm x⟩ }
  have hg := ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
  have hf := ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  exact hg.sub (Real.continuous_mul_log.comp hf)

/-!
## Nonnegativity of Entropy

The convexity of `x ↦ x * log x` on `[0, ∞)` gives the entropy inequality by Jensen's
inequality for an almost everywhere nonnegative function on a probability space when both
`f` and `f log f` are integrable.
-/

/-- For a probability measure `μ` and an almost everywhere nonnegative `f`, the value
of `x ↦ x * log x` at the integral of `f` is at most the integral of `f log f`,
provided both `f` and `f log f` are integrable. -/
theorem jensen_mul_log [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_nn : 0 ≤ᵐ[μ] f)
    (hf_int : Integrable f μ)
    (hf_log_int : Integrable (fun ω => f ω * log (f ω)) μ) :
    (∫ ω, f ω ∂μ) * log (∫ ω, f ω ∂μ) ≤ ∫ ω, f ω * log (f ω) ∂μ := by
  have hmem : ∀ᵐ x ∂μ, f x ∈ Ici (0 : ℝ) := hf_nn
  exact Real.convexOn_mul_log.map_integral_le Real.continuous_mul_log.continuousOn
    isClosed_Ici hmem hf_int hf_log_int

/-- On a probability space, the entropy of an almost everywhere nonnegative function
`f` is nonnegative when both `f` and `f log f` are integrable. -/
theorem entropy_nonneg [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_nn : 0 ≤ᵐ[μ] f)
    (hf_int : Integrable f μ)
    (hf_log_int : Integrable (fun ω => f ω * log (f ω)) μ) :
    0 ≤ entropy μ f := by
  unfold entropy
  linarith [jensen_mul_log hf_nn hf_int hf_log_int]

/-!
## Entropy bounds under almost-everywhere convergence
-/

/-- On the nonnegative reals, the entropy density `t * log t` is bounded below by
`-1 / exp 1`, its value at `1 / exp 1`. -/
private lemma mul_log_ge_neg_inv_exp (t : ℝ) (ht : 0 ≤ t) : -(1 / Real.exp 1) ≤ t * Real.log t := by
  by_cases ht0 : t = 0
  · simp only [ht0, zero_mul]
    exact Left.neg_nonpos_iff.mpr (div_nonneg one_pos.le (Real.exp_pos 1).le)
  · have ht_pos : 0 < t := ht.lt_of_ne' ht0
    have hexp_pos : Real.exp 1 > 0 := Real.exp_pos 1
    by_cases ht1 : t > 1
    · have hlog_pos : Real.log t > 0 := Real.log_pos ht1
      have hprod_pos : t * Real.log t > 0 := mul_pos ht_pos hlog_pos
      have hexp_inv_pos : 1 / Real.exp 1 > 0 := div_pos one_pos hexp_pos
      linarith
    · push Not at ht1
      let u := Real.log t
      have ht_eq : t = Real.exp u := (Real.exp_log ht_pos).symm
      have hkey : u * Real.exp u ≥ -Real.exp (-1) := by
        have h : u + Real.exp (-1 - u) ≥ 0 := by
          have hbound : -1 - u + 1 ≤ Real.exp (-1 - u) := Real.add_one_le_exp (-1 - u)
          linarith
        have h_exp_div : Real.exp (-1) / Real.exp u = Real.exp (-1 - u) := by
          rw [← Real.exp_sub]
        have h_prod : u * Real.exp u + Real.exp (-1) ≥ 0 := by
          have h1 : u * Real.exp u + Real.exp (-1) =
              Real.exp u * (u + Real.exp (-1) / Real.exp u) := by field_simp
          rw [h1, h_exp_div]
          have h2 : Real.exp u * (u + Real.exp (-1 - u)) ≥ Real.exp u * 0 :=
            mul_le_mul_of_nonneg_left h (le_of_lt (Real.exp_pos u))
          simp at h2
          exact h2
        linarith
      have hinv_eq : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have hinv_eq' : (Real.exp 1)⁻¹ = 1 / Real.exp 1 := (one_div _).symm
      calc t * Real.log t = Real.exp u * Real.log (Real.exp u) := by rw [ht_eq]
        _ = Real.exp u * u := by rw [Real.log_exp u]
        _ = u * Real.exp u := by ring
        _ ≥ -Real.exp (-1) := hkey
        _ = -(Real.exp 1)⁻¹ := by rw [hinv_eq]
        _ = -(1 / Real.exp 1) := by rw [hinv_eq']

/-- On a probability space, let integrable, almost everywhere nonnegative functions
`qk k` converge almost everywhere to an integrable, almost everywhere nonnegative `q`,
with their integrals converging to the integral of `q`. If each density
`qk k * log (qk k)` is integrable and the entropies are eventually bounded above
by a sequence tending to `B`, then the limiting density is integrable and its
entropy is at most `B`. -/
theorem integrable_mul_log_and_entropy_le_of_tendsto_ae [IsProbabilityMeasure μ]
    {q : Ω → ℝ} {qk : ℕ → Ω → ℝ} {b : ℕ → ℝ} {B : ℝ}
    (hq : Integrable q μ) (hqk : ∀ k, Integrable (qk k) μ)
    (hq_nonneg : 0 ≤ᵐ[μ] q) (hqk_nonneg : ∀ k, 0 ≤ᵐ[μ] qk k)
    (h_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ qk k x) atTop (𝓝 (q x)))
    (h_mass : Tendsto (fun k ↦ ∫ x, qk k x ∂μ) atTop (𝓝 (∫ x, q x ∂μ)))
    (h_density : ∀ k, Integrable (fun x ↦ qk k x * Real.log (qk k x)) μ)
    (h_bound : ∀ᶠ k in atTop, entropy μ (qk k) ≤ b k)
    (hb : Tendsto b atTop (𝓝 B)) :
    Integrable (fun x ↦ q x * Real.log (q x)) μ ∧ entropy μ q ≤ B := by
  let c : ℝ := 1 / Real.exp 1
  let shift : ℝ → ℝ := fun t ↦ t * Real.log t + c
  let h : Ω → ℝ := shift ∘ q
  let hk : ℕ → Ω → ℝ := fun k ↦ shift ∘ qk k
  have h_shift_cont : Continuous shift := Real.continuous_mul_log.add continuous_const
  have h_shift_nonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ shift t := by
    have := mul_log_ge_neg_inv_exp t ht
    dsimp [shift, c]
    linarith
  have h_nonneg : 0 ≤ᵐ[μ] h := hq_nonneg.mono fun x hx ↦ h_shift_nonneg (q x) hx
  have hk_nonneg (k : ℕ) : 0 ≤ᵐ[μ] hk k :=
    (hqk_nonneg k).mono fun x hx ↦ h_shift_nonneg (qk k x) hx
  have hk_int (k : ℕ) : Integrable (hk k) μ := (h_density k).add (integrable_const c)
  have h_const : (∫ _ : Ω, c ∂μ) = c := by simp
  let massLog (f : Ω → ℝ) : ℝ := (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ)
  let upper (k : ℕ) : ℝ := b k + massLog (qk k) + c
  have h_upper_tend : Tendsto upper atTop (𝓝 (B + massLog q + c)) :=
    (hb.add ((Real.continuous_mul_log.tendsto _).comp h_mass)).add_const c
  have h_upper : ∀ᶠ k in atTop, ∫ x, hk k x ∂μ ≤ upper k := by
    filter_upwards [h_bound] with k hk_bound
    change ∫ x, qk k x * Real.log (qk k x) + c ∂μ ≤ upper k
    rw [integral_add (h_density k) (integrable_const c), h_const]
    dsimp [entropy] at hk_bound
    dsimp [upper, massLog]
    linarith
  have h_upper_nonneg : 0 ≤ B + massLog q + c := by
    apply ge_of_tendsto h_upper_tend
    filter_upwards [h_upper] with k hk_bound
    exact (integral_nonneg_of_ae (hk_nonneg k)).trans hk_bound
  have h_liminf :
      (fun x ↦ liminf (fun k ↦ ENNReal.ofReal (hk k x)) atTop) =ᵐ[μ]
        fun x ↦ ENNReal.ofReal (h x) := by
    filter_upwards [h_ae] with x hx
    exact (ENNReal.tendsto_ofReal ((h_shift_cont.tendsto _).comp hx)).liminf_eq
  have hk_meas (k : ℕ) : AEMeasurable (fun x ↦ ENNReal.ofReal (hk k x)) μ :=
    (ENNReal.measurable_ofReal.comp h_shift_cont.measurable).comp_aemeasurable
      (hqk k).aemeasurable
  have h_lintegral :
      ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤ ENNReal.ofReal (B + massLog q + c) := by
    calc
      _ = ∫⁻ x, liminf (fun k ↦ ENNReal.ofReal (hk k x)) atTop ∂μ :=
        lintegral_congr_ae h_liminf.symm
      _ ≤ liminf (fun k ↦ ∫⁻ x, ENNReal.ofReal (hk k x) ∂μ) atTop :=
        lintegral_liminf_le' hk_meas
      _ ≤ liminf (fun k ↦ ENNReal.ofReal (upper k)) atTop := by
        refine liminf_le_liminf ?_
          (isBoundedUnder_of_eventually_ge (a := 0) (Eventually.of_forall fun _ ↦ bot_le))
          (ENNReal.tendsto_ofReal h_upper_tend).isCoboundedUnder_ge
        filter_upwards [h_upper] with k hk_bound
        rw [← ofReal_integral_eq_lintegral_ofReal (hk_int k) (hk_nonneg k)]
        exact ENNReal.ofReal_le_ofReal hk_bound
      _ = _ := (ENNReal.tendsto_ofReal h_upper_tend).liminf_eq
  have h_int : Integrable h μ :=
    (lintegral_ofReal_ne_top_iff_integrable
      (h_shift_cont.measurable.comp_aemeasurable hq.aemeasurable).aestronglyMeasurable
      h_nonneg).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_lintegral)
  have h_int_le : ∫ x, h x ∂μ ≤ B + massLog q + c := by
    rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nonneg] at h_lintegral
    exact (ENNReal.ofReal_le_ofReal_iff h_upper_nonneg).mp h_lintegral
  have h_sub : (fun x ↦ h x - c) = fun x ↦ q x * Real.log (q x) := by
    funext x
    exact add_sub_cancel_right _ _
  rw [← h_sub]
  refine ⟨h_int.sub (integrable_const c), ?_⟩
  have h_integral_sub : (∫ x, q x * Real.log (q x) ∂μ) = (∫ x, h x ∂μ) - c := by
    rw [← h_sub, integral_sub h_int (integrable_const c), h_const]
  rw [entropy, h_integral_sub]
  change (∫ x, h x ∂μ) - c - massLog q ≤ B
  linarith

end LogSobolev

end
