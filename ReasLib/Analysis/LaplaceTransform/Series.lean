/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.LaplaceTransform.Bilateral
public import ReasLib.MeasureTheory.Integral.Countable
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Bilateral inversion against a Dirichlet series

Summability at a single height controls the series on the entire vertical line.
Termwise integration at finite height and a uniform inversion bound then suffice
for the limit. The untruncated integrand need not be absolutely integrable.
-/

@[expose] public section
noncomputable section

open Real Complex Set MeasureTheory Filter Topology

namespace LaplaceTransform

variable {ι E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {σ : ℝ} {c : ι → ℂ} {x : ι → ℝ} {F : ℂ → ℂ} {f : ℝ → E}

private theorem norm_term (hx : ∀ i, c i ≠ 0 → 0 < x i) (i : ι) (t : ℝ) :
    ‖c i * (x i : ℂ) ^ ((σ : ℂ) + t * I)‖ = ‖c i‖ * x i ^ σ := by
  by_cases hi : c i = 0
  · simp [hi]
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hx i hi)]
  simp

private theorem summable_terms (hx : ∀ i, c i ≠ 0 → 0 < x i)
    (h : ∀ s : ℂ, s.re = σ → HasSum (fun i ↦ c i * (x i : ℂ) ^ s) (F s)) :
    Summable fun i ↦ ‖c i‖ * x i ^ σ :=
  (h (σ + (0 : ℝ) * I) (by simp)).summable.norm.congr fun i ↦ norm_term hx i 0

variable [Countable ι]

/-- Termwise inversion at finite height. A zero coefficient allows a dummy
argument, in particular the zeroth term of a series indexed by naturals. -/
theorem hasSum_truncated (hx : ∀ i, c i ≠ 0 → 0 < x i)
    (h : ∀ s : ℂ, s.re = σ → HasSum (fun i ↦ c i * (x i : ℂ) ^ s) (F s))
    (hg : Integrable (weight σ f)) {T : ℝ} (hT : 0 ≤ T) :
    HasSum (fun i ↦ c i • truncated f σ (x i) T)
      ((1 / (2 * π) : ℝ) • ∫ t in (-T)..T,
        F (σ + t * I) • bilateral f (σ + t * I)) := by
  let s := fun t : ℝ ↦ (σ : ℂ) + t * I
  let g := fun t : ℝ ↦ bilateral f (s t)
  let u := fun i t ↦ (c i * (x i : ℂ) ^ s t) • g t
  have hc : Continuous g := continuous_vertical hg
  have hu (i) : Continuous (u i) := by
    by_cases hi : c i = 0
    · simpa only [u, hi, zero_mul, zero_smul] using (continuous_const : Continuous (fun _ : ℝ ↦ (0 : E)))
    have hn := ofReal_ne_zero.mpr (hx i hi).ne'
    unfold u s
    fun_prop (disch := simp [hn])
  have hl : -T ≤ T := by linarith
  have hs := hasSum_integral_of_norm_le_mul (f := u) (μ := volume.restrict (Ioc (-T) T))
    (fun i ↦ (hu i).aestronglyMeasurable) (summable_terms hx h)
    (hc.norm.integrableOn_Icc (a := -T) (b := T) |>.mono_set Ioc_subset_Icc_self)
    (by
      intro i
      filter_upwards with t
      simp only [u, s, norm_smul, norm_term hx, le_refl])
  have he (t) : ∑' i, u i t = F (s t) • g t :=
    ((h (s t) (by simp [s])).smul_const (g t)).tsum_eq
  simp_rw [he] at hs
  rw [intervalIntegral.integral_of_le hl]
  refine (hs.const_smul (1 / (2 * π) : ℝ)).congr_fun fun i ↦ ?_
  rw [truncated, intervalIntegral.integral_of_le hl, smul_comm (c i), ← integral_smul]
  simp only [u, mul_smul, g, s]

/-- Invert a product of the transform and an absolutely convergent Dirichlet
series. For a Lipschitz weighted source the bound is uniform in the evaluation
point, so no uniformity assumption on the frequencies is needed. -/
theorem tendsto_integral_series (hx : ∀ i, c i ≠ 0 → 0 < x i)
    (h : ∀ s : ℂ, s.re = σ → HasSum (fun i ↦ c i * (x i : ℂ) ^ s) (F s))
    (hg : Integrable (weight σ f)) (hf : Differentiable ℝ f)
    {B D : ℝ} (hb : ∀ y, ‖weight σ f y‖ ≤ B) (hD : ∀ y, ‖deriv (weight σ f) y‖ ≤ D) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * π) : ℝ) • ∫ t in (-T)..T,
      F (σ + t * I) • bilateral f (σ + t * I)) atTop
      (𝓝 (∑' i, c i • f (Real.log (x i)))) := by
  have hd : Differentiable ℝ (weight σ f) := by unfold weight; fun_prop
  obtain ⟨C, _, hC⟩ := eventually_norm_truncated_le hg hd hb hD
  have he : (fun T : ℝ ↦ ∑' i, c i • truncated f σ (x i) T) =ᶠ[atTop]
      fun T ↦ (1 / (2 * π) : ℝ) • ∫ t in (-T)..T,
        F (σ + t * I) • bilateral f (σ + t * I) := by
    filter_upwards [eventually_ge_atTop 0] with T hT using (hasSum_truncated hx h hg hT).tsum_eq
  refine Tendsto.congr' he (tendsto_tsum_of_dominated_convergence
    ((summable_terms hx h).mul_left C) ?_ ?_)
  · intro i
    by_cases hi : c i = 0
    · simpa only [hi, zero_smul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : E)) atTop (𝓝 0))
    exact (tendsto_truncated (hx i hi) hg hf.continuous (hf _)).const_smul (c i)
  · filter_upwards [hC] with T hT i
    by_cases hi : c i = 0
    · simp [hi]
    rw [norm_smul, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hT _ (hx i hi)) (norm_nonneg _)

/-- Pair a multiplier on the line of real part σ with the transform on
the opposite line. The height is measured in angular frequency. -/
def pairing (F : ℂ → ℂ) (f : ℝ → ℂ) (σ T : ℝ) : ℂ :=
  (1 / (2 * (π : ℂ))) * ∫ t in Ioo (-T) T,
    F (σ + t * I) * bilateral f (-(σ + t * I))

variable {φ : ℝ → ℂ}

theorem pairing_eq_integral (F : ℂ → ℂ) (φ : ℝ → ℂ) (σ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    pairing F φ σ T =
      (1 / (2 * (π : ℂ))) * ∫ t in (-T)..T,
        F (-(((-σ : ℝ) : ℂ) + t * I)) * bilateral φ (((-σ : ℝ) : ℂ) + t * I) := by
  rw [pairing, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  congr 1
  simpa only [ofReal_neg, neg_add, neg_mul, neg_neg] using
    intervalIntegral.integral_comp_neg
      (fun t : ℝ ↦ F (-(((-σ : ℝ) : ℂ) + t * I)) * bilateral φ (((-σ : ℝ) : ℂ) + t * I))
      (a := -T) (b := T)

/-- The constant term is evaluation at the origin. -/
theorem tendsto_pairing_const (a : ℂ) (hg : Integrable (weight (-σ) φ))
    (hc : Continuous φ) (hd : DifferentiableAt ℝ φ 0) :
    Tendsto (pairing (fun _ ↦ a) φ σ) atTop (𝓝 (a * φ 0)) := by
  have h := tendsto_truncated zero_lt_one hg hc (by simpa using hd)
  rw [Real.log_one] at h
  refine (h.const_mul a).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [pairing_eq_integral _ _ _ hT, truncated_eq_integral, intervalIntegral.integral_const_mul]
  simp only [ofReal_one, one_cpow, mul_one, mul_left_comm a]

/-- Pair a Dirichlet series with the transform. Both the direct and the
reflected prime sums follow by changing just the frequencies and coefficients. -/
theorem pairing_series (hx : ∀ i, c i ≠ 0 → 0 < x i)
    (h : ∀ s : ℂ, s.re = σ → HasSum (fun i ↦ c i * (x i : ℂ) ^ (-s)) (F s))
    (hg : Integrable (weight (-σ) φ)) (hf : Differentiable ℝ φ)
    {B D : ℝ} (hb : ∀ y, ‖weight (-σ) φ y‖ ≤ B) (hD : ∀ y, ‖deriv (weight (-σ) φ) y‖ ≤ D) :
    Summable (fun i ↦ c i * φ (Real.log (x i))) ∧
    Tendsto (pairing F φ σ) atTop (𝓝 (∑' i, c i * φ (Real.log (x i)))) := by
  have hs (s : ℂ) (hs : s.re = -σ) : HasSum (fun i ↦ c i * (x i : ℂ) ^ s) (F (-s)) := by
    simpa only [neg_neg] using h (-s) (by simp [hs])
  constructor
  · refine Summable.of_norm_bounded ((summable_terms (F := fun s ↦ F (-s)) hx hs).mul_right B)
      fun i ↦ ?_
    by_cases hi : c i = 0
    · simp [hi]
    have hp := hx i hi
    have hφ := hb (Real.log (x i))
    simp only [weight, norm_smul, Complex.norm_exp, mul_re, ofReal_re, ofReal_im,
      mul_zero, sub_zero, ofReal_neg, neg_mul, neg_neg] at hφ
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.rpow_neg hp.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hp _),
      Real.rpow_def_of_pos hp, mul_comm, mul_comm (Real.log _)]
    exact hφ
  refine (tendsto_integral_series (F := fun s ↦ F (-s)) hx hs hg hf hb hD).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [pairing_eq_integral _ _ _ hT, Complex.real_smul]
  push_cast
  rfl

end LaplaceTransform
