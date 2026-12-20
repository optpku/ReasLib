/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import ReasLib.StatisticalLearning.LeastSquares.Defs
import ReasLib.StatisticalLearning.LeastSquares.SubGaussianity

/-!
# Localization and Gaussian Complexity Monotonicity

The empirical sphere and outer region restrict a function class to a fixed sample
at exactly a given radius and at or above that radius, respectively.

Scaling a star-shaped function class by the ratio of two positive radii contracts the
larger empirical ball into the smaller ball. The resulting pointwise supremum comparison
implies that the local Gaussian complexity divided by its radius is non-increasing when
the two integrands are integrable and the larger ball's correlations are bounded above.
Sample evaluation maps each localized ball into the empirical closed ball of the same radius.
-/

open MeasureTheory Finset BigOperators Real GaussianMeasure

namespace LeastSquares

variable {n : ℕ} {X : Type*}

/-- The empirical sphere consists of functions in `H` whose empirical norm on
the sample `x` equals `u`. -/
def empiricalSphere (n : ℕ) (H : Set (X → ℝ)) (u : ℝ) (x : Fin n → X) : Set (X → ℝ) :=
  {g ∈ H | empiricalNorm n (fun i => g (x i)) = u}

/-- The empirical outer region consists of functions in `H` whose empirical norm
on the sample `x` is at least `u`. -/
def empiricalOuterRegion (n : ℕ) (H : Set (X → ℝ)) (u : ℝ) (x : Fin n → X) : Set (X → ℝ) :=
  {g ∈ H | u ≤ empiricalNorm n (fun i => g (x i))}

/-- The empirical sphere is contained in the localized ball for the same class,
sample, and radius. -/
lemma empiricalSphere_subset_localizedBall (H : Set (X → ℝ)) (u : ℝ) (x : Fin n → X) :
    empiricalSphere n H u x ⊆ localizedBall H u x := by
  intro g hg
  constructor
  · exact hg.1
  · rw [hg.2]

/-!
## Localized Ball Scaling

Scaling by δ/t maps B_n(t; H) into B_n(δ; H) for star-shaped H.
-/

/-- A star-shaped class contains `(δ / t) • h` for `h ∈ H` and `0 < δ ≤ t`. -/
private lemma IsStarShaped.smul_ratio_mem {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {h : X → ℝ} (hh : h ∈ H) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t) :
    (δ / t) • h ∈ H :=
  hH.smul_mem hh (div_nonneg hδ.le ht.le) (div_le_one_of_le₀ hδt ht.le)

/-- If the empirical norm of `f` is at most `t`, scaling by `δ / t` bounds it by `δ`
for positive radii. -/
private lemma smul_ratio_empiricalNorm_le {f : Fin n → ℝ} {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t)
    (hf : empiricalNorm n f ≤ t) :
    empiricalNorm n ((δ / t) • f) ≤ δ := by
  have hratio : 0 ≤ δ / t := div_nonneg hδ.le ht.le
  rw [empiricalNorm_smul_of_nonneg hratio]
  calc (δ / t) * empiricalNorm n f
      ≤ (δ / t) * t := mul_le_mul_of_nonneg_left hf hratio
    _ = δ := div_mul_cancel₀ δ (ne_of_gt ht)

/-- Scaling by `δ / t` sends the empirical ball of radius `t` in a star-shaped class
into the ball of radius `δ` on the same sample when `0 < δ ≤ t`. -/
lemma localizedBall_smul_mem {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {x : Fin n → X} {h : X → ℝ} {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t)
    (hh : h ∈ localizedBall H t x) :
    (δ / t) • h ∈ localizedBall H δ x := by
  constructor
  · exact hH.smul_ratio_mem hh.1 hδ ht hδt
  · change empiricalNorm n ((δ / t) • (fun i => h (x i))) ≤ δ
    exact smul_ratio_empiricalNorm_le hδ ht hh.2

/-!
## Localized Ball Membership and Suprema
-/

/-- The zero function belongs to the localized ball of a star-shaped class at every
nonnegative radius. -/
lemma zero_mem_localizedBall_of_starShaped (n : ℕ) (H : Set (X → ℝ)) (δ : ℝ) (hδ : 0 ≤ δ)
    (x : Fin n → X) (hH : IsStarShaped H) :
    (0 : X → ℝ) ∈ localizedBall H δ x := by
  constructor
  · exact hH.zero_mem
  · change empiricalNorm n (0 : Fin n → ℝ) ≤ δ
    simpa only [empiricalNorm_zero] using hδ

/-- The localized ball is nonempty for star-shaped H and positive radius -/
lemma localizedBall_nonempty {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {δ : ℝ} (hδ : 0 < δ) {x : Fin n → X} :
    (localizedBall H δ x).Nonempty :=
  ⟨0, zero_mem_localizedBall_of_starShaped n H δ hδ.le x hH⟩

/-- Localized balls are monotone in radius: B_n(δ; H) ⊆ B_n(t; H) when δ ≤ t -/
lemma localizedBall_mono {H : Set (X → ℝ)} {δ t : ℝ} (hδt : δ ≤ t) {x : Fin n → X} :
    localizedBall H δ x ⊆ localizedBall H t x := by
  intro _ hh
  exact ⟨hh.1, le_trans hh.2 hδt⟩

/-- A function in a localized ball of radius zero has empirical norm zero. -/
lemma empiricalNorm_eq_zero_of_mem_localizedBall {H : Set (X → ℝ)}
    {x : Fin n → X} {h : X → ℝ} (hh : h ∈ localizedBall H 0 x) :
    empiricalNorm n (fun i => h (x i)) = 0 :=
  le_antisymm (mem_localizedBall.mp hh).2 (empiricalNorm_nonneg n _)

/-- The distance from the sample evaluation of a function to zero is its empirical norm. -/
lemma dist_empiricalMetricImage_zero (n : ℕ) (x : Fin n → X) (h : X → ℝ) :
    dist (empiricalMetricImage n x h) (0 : EmpiricalSpace n) =
      empiricalNorm n (fun i => h (x i)) := by
  have hzero : empiricalMetricImage n x (0 : X → ℝ) = (0 : EmpiricalSpace n) := rfl
  simpa only [hzero, Pi.zero_apply, sub_zero] using dist_empiricalMetricImage n x h 0

/-- Sample evaluation sends the localized ball of radius `δ` into the closed ball of
radius `δ` centered at zero in empirical space. -/
lemma empiricalMetricImage_localizedBall_subset_closedBall
    {H : Set (X → ℝ)} {δ : ℝ} {x : Fin n → X} :
    empiricalMetricImage n x '' localizedBall H δ x ⊆
      Metric.closedBall (0 : EmpiricalSpace n) δ := by
  rintro _ ⟨h, hh, rfl⟩
  rw [Metric.mem_closedBall, dist_empiricalMetricImage_zero]
  exact (mem_localizedBall.mp hh).2

/-- The empirical image of a localized ball of nonnegative radius `δ`
has diameter at most `2 * δ`. -/
lemma localizedBall_diam (n : ℕ) (H : Set (X → ℝ)) (δ : ℝ) (hδ : 0 ≤ δ) (x : Fin n → X) :
    Metric.diam (empiricalMetricImage n x '' localizedBall H δ x) ≤ 2 * δ :=
  Metric.diam_le_of_subset_closedBall hδ empiricalMetricImage_localizedBall_subset_closedBall

/-- At every nonnegative radius, the empirical localized ball of a star-shaped class
is star-shaped. -/
lemma localizedBall_isStarShaped (n : ℕ) (H : Set (X → ℝ)) (δ : ℝ) (hδ : 0 ≤ δ) (x : Fin n → X)
    (hH : IsStarShaped H) : IsStarShaped (localizedBall H δ x) := by
  refine ⟨zero_mem_localizedBall_of_starShaped n H δ hδ x hH, ?_⟩
  intro h ⟨hh_mem, hh_norm⟩ α hα_nonneg hα_le
  refine ⟨hH.smul_mem hh_mem hα_nonneg hα_le, ?_⟩
  change empiricalNorm n (α • (fun i => h (x i))) ≤ δ
  rw [empiricalNorm_smul_of_nonneg hα_nonneg]
  calc
    α * empiricalNorm n (fun i => h (x i)) ≤ 1 * empiricalNorm n (fun i => h (x i)) :=
      mul_le_mul_of_nonneg_right hα_le (empiricalNorm_nonneg n _)
    _ ≤ δ := by simpa only [one_mul] using hh_norm

/-- The empirical distance between any two functions in a localized ball is at most twice its radius.

For g₁, g₂ ∈ B_n(δ), we have:
‖g₁ - g₂‖_n ≤ ‖g₁‖_n + ‖g₂‖_n ≤ δ + δ = 2δ -/
lemma localizedBall_diam_bound (n : ℕ) (H : Set (X → ℝ)) (δ : ℝ) (x : Fin n → X)
    (g₁ g₂ : X → ℝ) (hg₁ : g₁ ∈ localizedBall H δ x) (hg₂ : g₂ ∈ localizedBall H δ x) :
    empiricalDist n x g₁ g₂ ≤ 2 * δ := by
  -- g₁ ∈ B_n(δ) means ‖g₁‖_n ≤ δ
  -- g₂ ∈ B_n(δ) means ‖g₂‖_n ≤ δ
  have hg₁_norm : empiricalNorm n (fun i => g₁ (x i)) ≤ δ := hg₁.2
  have hg₂_norm : empiricalNorm n (fun i => g₂ (x i)) ≤ δ := hg₂.2
  -- By triangle inequality: ‖g₁ - g₂‖_n ≤ ‖g₁‖_n + ‖g₂‖_n ≤ 2δ
  unfold empiricalDist
  calc empiricalNorm n (fun i => g₁ (x i) - g₂ (x i))
      ≤ empiricalNorm n (fun i => g₁ (x i)) + empiricalNorm n (fun i => g₂ (x i)) :=
        empiricalNorm_sub_le n (fun i => g₁ (x i)) (fun i => g₂ (x i))
    _ ≤ δ + δ := add_le_add hg₁_norm hg₂_norm
    _ = 2 * δ := by ring

/-- For a fixed weight vector, scaling by `δ / t` bounds the supremum of absolute
correlations on the larger localized ball by the supremum on the smaller one,
provided the larger ball's correlations are bounded above. -/
private lemma scaled_biSup_le {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {x : Fin n → X} {w : Fin n → ℝ} {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t)
    (hbdd : BddAbove {y | ∃ h ∈ localizedBall H t x, y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|}) :
    (δ / t) * (⨆ h ∈ localizedBall H t x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) ≤
    ⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| := by
  let Z (h : X → ℝ) : ℝ := |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|
  change BddAbove {y | ∃ h ∈ localizedBall H t x, y = Z h} at hbdd
  change (δ / t) * (⨆ h ∈ localizedBall H t x, Z h) ≤ ⨆ g ∈ localizedBall H δ x, Z g
  have hratio : 0 ≤ δ / t := div_nonneg hδ.le ht.le
  have hsup : 0 ≤ ⨆ g ∈ localizedBall H δ x, Z g :=
    Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _
  have hbdd_small : BddAbove (Set.range fun g => ⨆ _ : g ∈ localizedBall H δ x, Z g) := by
    obtain ⟨M, hM⟩ := hbdd
    have hM_nonneg : 0 ≤ M := by
      have hzero : Z 0 = 0 := by simp [Z]
      rw [← hzero]
      exact hM ⟨0, zero_mem_localizedBall_of_starShaped n H t ht.le x hH, rfl⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨g, rfl⟩
    change (⨆ _ : g ∈ localizedBall H δ x, Z g) ≤ M
    by_cases hg : g ∈ localizedBall H δ x
    · rw [ciSup_pos hg]
      exact hM ⟨g, localizedBall_mono hδt hg, rfl⟩
    · rwa [ciSup_neg hg, Real.sSup_empty]
  rw [mul_comm (δ / t), Real.iSup_mul_of_nonneg hratio]
  refine Real.iSup_le (fun h => ?_) hsup
  by_cases hh : h ∈ localizedBall H t x
  · rw [ciSup_pos hh, mul_comm]
    have hg := localizedBall_smul_mem hH hδ ht hδt hh
    have hscale : (δ / t) * Z h = Z ((δ / t) • h) := by
      change (δ / t) * |empiricalProcess n x h w| = |empiricalProcess n x ((δ / t) • h) w|
      rw [empiricalProcess_smul, abs_mul (δ / t), abs_of_nonneg hratio]
    rw [hscale, ← ciSup_pos hg (f := fun _ => Z ((δ / t) • h))]
    exact le_ciSup hbdd_small ((δ / t) • h)
  · simpa only [ciSup_neg hh, Real.sSup_empty, zero_mul] using hsup

/-!
## Main Monotonicity Theorem

The Gaussian complexity ratio G_n(δ)/δ is non-increasing for star-shaped H.
-/

/-- For a star-shaped class and positive radii `δ ≤ t`, the local Gaussian complexity
divided by its radius is no larger at `t` than at `δ`. The absolute-correlation
suprema must be integrable at both radii, and the correlations on the larger ball
must be bounded above for each weight vector. The comparison follows by contracting
the larger ball by `δ / t` before integrating. -/
theorem gaussian_complexity_monotone {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {x : Fin n → X} {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t)
    -- Integrability hypotheses (required for measure-theoretic argument)
    (hint_t : Integrable (fun w => ⨆ h ∈ localizedBall H t x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n))
    (hint_δ : Integrable (fun w => ⨆ h ∈ localizedBall H δ x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n))
    -- Boundedness hypothesis (for supremum to be well-defined)
    (hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall H t x,
        y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|}) :
    LocalGaussianComplexity n H t x / t ≤ LocalGaussianComplexity n H δ x / δ := by
  unfold LocalGaussianComplexity
  rw [div_le_div_iff₀ ht hδ]

  -- Goal: (∫ sup_t) * δ ≤ (∫ sup_δ) * t
  -- Equivalently: (δ/t) * ∫ sup_t ≤ ∫ sup_δ

  -- Rewrite LHS using scalar multiplication
  have h_lhs : (∫ w, ⨆ h ∈ localizedBall H t x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|
      ∂(stdGaussianPi n)) * δ =
      t * ((δ / t) * ∫ w, ⨆ h ∈ localizedBall H t x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|
      ∂(stdGaussianPi n)) := by
    field_simp

  rw [h_lhs]

  -- Rewrite RHS to have t on the left: (∫ sup_δ) * t = t * (∫ sup_δ)
  rw [mul_comm (∫ w, ⨆ h ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)| ∂(stdGaussianPi n)) t]

  -- It suffices to show (δ/t) * ∫ sup_t ≤ ∫ sup_δ, then multiply by t
  apply mul_le_mul_of_nonneg_left _ (le_of_lt ht)

  -- Pull scalar into the integral: c * ∫ f = ∫ c • f
  have h_smul_eq : δ / t * (∫ w, ⨆ h ∈ localizedBall H t x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|
      ∂(stdGaussianPi n)) =
      ∫ w, (δ / t) * (⨆ h ∈ localizedBall H t x, |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) ∂(stdGaussianPi n) := by
    rw [← smul_eq_mul, ← integral_smul]
    simp only [smul_eq_mul]
  rw [h_smul_eq]

  -- Apply integral monotonicity
  apply integral_mono (hint_t.const_mul (δ / t)) hint_δ
  intro w

  -- Apply pointwise bound
  exact scaled_biSup_le hH hδ ht hδt (hbdd w)

/-! ## Gaussian integrability and the complexity ratio -/

/-- For positive sample size and positive radius `δ`, the absolute empirical
correlation of a function in the localized ball is at most `δ / √n` times the
unscaled Euclidean length of the weight vector. -/
lemma empiricalProcess_le_delta_norm (n : ℕ) (hn : 0 < n) (x : Fin n → X) (H : Set (X → ℝ))
    (δ : ℝ) (hδ : 0 < δ) (g : X → ℝ) (hg : g ∈ localizedBall H δ x) (w : Fin n → ℝ) :
    |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| ≤ δ / Real.sqrt n * euclideanNorm n w := by
  change |empiricalProcess n x g w| ≤ _
  rw [empiricalProcess_eq_innerProductProcess]
  calc
    |innerProductProcess n (empiricalMetricImage n x g) w|
        ≤ empiricalNorm n w * empiricalNorm n (empiricalMetricImage n x g) :=
      abs_innerProductProcess_le n (empiricalMetricImage n x g) w
    _ ≤ empiricalNorm n w * δ := mul_le_mul_of_nonneg_left hg.2 (empiricalNorm_nonneg n w)
    _ = δ / Real.sqrt n * euclideanNorm n w := by
      rw [empiricalNorm_eq_scaled_euclideanNorm, ← euclideanNorm_eq_norm, Real.sqrt_inv, div_eq_mul_inv]
      ring

private lemma localizedEmpiricalProcess_innerSup_le (hn : 0 < n)
    (x : Fin n → X) (H : Set (X → ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (transform : ℝ → ℝ) (h_transform : ∀ y, transform y ≤ |y|)
    (g : X → ℝ) (w : Fin n → ℝ) :
    (⨆ _ : g ∈ localizedBall H δ x, transform (empiricalProcess n x g w)) ≤
      δ / Real.sqrt n * euclideanNorm n w := by
  by_cases hg : g ∈ localizedBall H δ x
  · rw [ciSup_pos hg]
    exact (h_transform _).trans (empiricalProcess_le_delta_norm n hn x H δ hδ g hg w)
  · rw [ciSup_neg hg, Real.sSup_empty]
    exact mul_nonneg (div_nonneg hδ.le (Real.sqrt_nonneg _)) (euclideanNorm_nonneg n w)

/-- For a nonempty sample and positive radius, the conditional suprema of transformed
empirical correlations over the localized ball are bounded above at each weight vector
when the transform is bounded above by absolute value. -/
lemma localizedEmpiricalProcess_bddAbove (hn : 0 < n)
    (x : Fin n → X) (H : Set (X → ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (transform : ℝ → ℝ) (h_transform : ∀ y, transform y ≤ |y|) (w : Fin n → ℝ) :
    BddAbove (Set.range fun g => ⨆ _ : g ∈ localizedBall H δ x,
      transform (empiricalProcess n x g w)) := by
  refine ⟨δ / Real.sqrt n * euclideanNorm n w, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact localizedEmpiricalProcess_innerSup_le hn x H hδ transform h_transform g w

/-- For a nonempty sample and positive radius, the supremum of transformed empirical
correlations over the localized ball is lower semicontinuous in the weights when the
transform is continuous and bounded above by absolute value. -/
lemma localizedEmpiricalProcess_sup_lowerSemicontinuous (hn : 0 < n)
    (x : Fin n → X) (H : Set (X → ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (transform : ℝ → ℝ) (h_transform : ∀ y, transform y ≤ |y|)
    (h_cont : Continuous transform) :
    LowerSemicontinuous (fun w => ⨆ g ∈ localizedBall H δ x,
      transform (empiricalProcess n x g w)) := by
  refine lowerSemicontinuous_ciSup
    (fun w => localizedEmpiricalProcess_bddAbove hn x H hδ transform h_transform w) ?_
  intro g
  by_cases hg : g ∈ localizedBall H δ x
  · have h_eq : (fun w => ⨆ _ : g ∈ localizedBall H δ x,
        transform (empiricalProcess n x g w)) =
        (fun w => transform (empiricalProcess n x g w)) :=
      funext fun _ => ciSup_pos hg
    rw [h_eq]
    apply Continuous.lowerSemicontinuous
    apply h_cont.comp
    unfold empiricalProcess
    exact continuous_const.mul
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)
  · have h_eq : (fun w : Fin n → ℝ => ⨆ _ : g ∈ localizedBall H δ x,
        transform (empiricalProcess n x g w)) = fun _ => (0 : ℝ) := by
      funext w
      rw [ciSup_neg hg, Real.sSup_empty]
    rw [h_eq]
    exact lowerSemicontinuous_const

/-- For a nonempty sample and positive radius, the supremum of transformed empirical
correlations is integrable under standard Gaussian product measure if the localized
ball contains zero and the transform is continuous, fixes zero, and is bounded above
by absolute value. -/
lemma localizedEmpiricalProcess_sup_integrable_of_transform (hn : 0 < n)
    (x : Fin n → X) (H : Set (X → ℝ)) {δ : ℝ} (hδ : 0 < δ)
    (h_zero_mem : (0 : X → ℝ) ∈ localizedBall H δ x)
    (transform : ℝ → ℝ) (h_transform_zero : transform 0 = 0)
    (h_transform : ∀ y, transform y ≤ |y|) (h_cont : Continuous transform) :
    Integrable (fun w => ⨆ g ∈ localizedBall H δ x,
      transform (empiricalProcess n x g w)) (stdGaussianPi n) := by
  have h_envelope : Integrable (fun w => δ / Real.sqrt n * euclideanNorm n w)
      (stdGaussianPi n) :=
    (integrable_euclideanNorm_stdGaussianPi n).const_mul _
  refine h_envelope.mono'
    (localizedEmpiricalProcess_sup_lowerSemicontinuous hn x H hδ transform h_transform
      h_cont).measurable.aestronglyMeasurable ?_
  filter_upwards with w
  have h_nonneg : 0 ≤ ⨆ g ∈ localizedBall H δ x, transform (empiricalProcess n x g w) := by
    have h_le := le_ciSup
      (localizedEmpiricalProcess_bddAbove hn x H hδ transform h_transform w) (0 : X → ℝ)
    simpa only [ciSup_pos h_zero_mem, empiricalProcess_zero, h_transform_zero] using h_le
  rw [Real.norm_eq_abs, abs_of_nonneg h_nonneg]
  exact Real.iSup_le (fun g =>
    localizedEmpiricalProcess_innerSup_le hn x H hδ transform h_transform g w)
    (mul_nonneg (div_nonneg hδ.le (Real.sqrt_nonneg _)) (euclideanNorm_nonneg n w))

/-- At positive radius `δ`, the supremum of the absolute normalized empirical
correlations on the localized ball is integrable under the standard Gaussian product
measure. For `n > 0` it is bounded by `δ / √n` times the Euclidean norm of the weight
vector. For the empty sample the integrand is zero. -/
lemma localGaussianComplexity_integrand_integrable (n : ℕ) (H : Set (X → ℝ)) (δ : ℝ) (hδ : 0 < δ) (x : Fin n → X) :
    Integrable (fun w => ⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|) (stdGaussianPi n) := by
  by_cases hn : n = 0
  case pos =>
    subst hn
    have hfun :
        (fun w : Fin 0 → ℝ => ⨆ g ∈ localizedBall H δ x,
          |(((0 : ℕ) : ℝ))⁻¹ * ∑ i : Fin 0, w i * g (x i)|) = fun _ => 0 := by
      funext w
      simp only [Nat.cast_zero, inv_zero, zero_mul, abs_zero]
      conv_lhs => rw [show (fun g => ⨆ (_ : g ∈ localizedBall H δ x), (0 : ℝ)) = fun _ => 0 from by
        ext g; by_cases hg : g ∈ localizedBall H δ x <;> simp [ciSup_neg, *]]
      exact Real.iSup_const_zero
    rw [hfun]
    exact
      (integrable_const (0 : ℝ) :
        Integrable (0 : (Fin 0 → ℝ) → ℝ) (stdGaussianPi 0))
  case neg =>
    push Not at hn
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have h_bound_int : Integrable (fun w => δ / Real.sqrt n * euclideanNorm n w) (stdGaussianPi n) :=
      (integrable_euclideanNorm_stdGaussianPi n).const_mul _
    apply Integrable.mono' h_bound_int
    · set F : (Fin n → ℝ) → ℝ := fun w => ⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|
      set f : (X → ℝ) → (Fin n → ℝ) → ℝ := fun g w => ⨆ (_ : g ∈ localizedBall H δ x),
          |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)|
      have h_bdd : ∀ w, BddAbove (Set.range fun g => f g w) := fun w => by
        use δ / Real.sqrt n * euclideanNorm n w
        intro r hr
        obtain ⟨g, rfl⟩ := hr
        by_cases hg : g ∈ localizedBall H δ x
        · show f g w ≤ _
          simp only [f, ciSup_pos hg]
          exact empiricalProcess_le_delta_norm n hn_pos x H δ hδ g hg w
        · show f g w ≤ _
          simp only [f, ciSup_neg hg, Real.sSup_empty]
          apply mul_nonneg (div_nonneg (le_of_lt hδ) (Real.sqrt_nonneg _)) (euclideanNorm_nonneg _ _)
      have h_lsc : LowerSemicontinuous F := by
        have heq : F = fun w => ⨆ g, f g w := by ext w; rfl
        rw [heq]; apply lowerSemicontinuous_ciSup h_bdd; intro g
        by_cases hg : g ∈ localizedBall H δ x
        · have heq2 : f g = (fun w => |(n : ℝ)⁻¹ * ∑ i : Fin n, w i * (g (x i))|) := by
            ext w; simp only [f, ciSup_pos hg]
          rw [heq2]; apply Continuous.lowerSemicontinuous; apply Continuous.abs
          apply continuous_const.mul; apply continuous_finsetSum _ (fun i _ => ?_)
          exact continuous_apply i |>.mul continuous_const
        · have heq2 : f g = (fun _ => (0 : ℝ)) := by
            ext w; simp only [f, ciSup_neg hg, Real.sSup_empty]
          rw [heq2]; exact lowerSemicontinuous_const
      exact h_lsc.measurable.aestronglyMeasurable
    · filter_upwards with w
      rw [Real.norm_eq_abs]
      have h_sup_nonneg : 0 ≤ ⨆ g ∈ localizedBall H δ x, |(n : ℝ)⁻¹ * ∑ i, w i * g (x i)| := by
        apply Real.iSup_nonneg; intro g
        by_cases hg : g ∈ localizedBall H δ x
        · simp only [ciSup_pos hg]; exact abs_nonneg _
        · rw [ciSup_neg hg, Real.sSup_empty]
      rw [abs_of_nonneg h_sup_nonneg]
      apply Real.iSup_le
      · intro g; by_cases hg : g ∈ localizedBall H δ x
        · simp only [ciSup_pos hg]; exact empiricalProcess_le_delta_norm n hn_pos x H δ hδ g hg w
        · rw [ciSup_neg hg, Real.sSup_empty]
          apply mul_nonneg (div_nonneg (le_of_lt hδ) (Real.sqrt_nonneg _)) (euclideanNorm_nonneg _ _)
      · apply mul_nonneg (div_nonneg (le_of_lt hδ) (Real.sqrt_nonneg _)) (euclideanNorm_nonneg _ _)

/-- For star-shaped H, the function δ ↦ G_n(δ;H)/δ is non-increasing.

**Proof sketch**: Scaling h ↦ (δ/t)h maps B_n(t) into B_n(δ) and Z scales linearly. -/
lemma gaussian_complexity_ratio_antitone (n : ℕ) (H : Set (X → ℝ)) (x : Fin n → X)
    (hH : IsStarShaped H) (δ t : ℝ) (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t) :
    LocalGaussianComplexity n H t x / t ≤ LocalGaussianComplexity n H δ x / δ := by
  refine gaussian_complexity_monotone hH hδ ht hδt
    (localGaussianComplexity_integrand_integrable n H t ht x)
    (localGaussianComplexity_integrand_integrable n H δ hδ x) ?_
  intro w
  by_cases hn : n = 0
  · subst n
    refine ⟨0, ?_⟩
    rintro _ ⟨h, _, rfl⟩
    simp
  · refine ⟨t / Real.sqrt n * euclideanNorm n w, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    exact empiricalProcess_le_delta_norm n (Nat.pos_of_ne_zero hn) x H t ht h hh w

end LeastSquares
