/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/
import Mathlib
import ReasLib.StatisticalLearning.LeastSquares.Defs
import ReasLib.StatisticalLearning.GaussianMeasure
import ReasLib.StatisticalLearning.SubGaussian

/-!
# Sub-Gaussianity of the Empirical Process

For the normalized empirical process Z_g = (1/n) Σᵢ wᵢ g(xᵢ) with standard Gaussian
product weights, the exact moment-generating function of Z_{g₁} - Z_{g₂} gives a
sub-Gaussian increment bound with scale ‖g₁ - g₂‖_n / √n.

-/

open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure

namespace LeastSquares

variable {X : Type*}

/-! ## Empirical Process -/

/-- The normalized sum Z_g = (1/n) Σᵢ wᵢ g(xᵢ) of the sampled function values. -/
noncomputable def empiricalProcess (n : ℕ) (x : Fin n → X) (g : X → ℝ) (w : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, w i * g (x i)

/-- The empirical process is linear in the weights, with coefficients `(n : ℝ)⁻¹ * g (x i)`. -/
lemma empiricalProcess_eq_sum (n : ℕ) (x : Fin n → X) (g : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x g w = ∑ i, (n : ℝ)⁻¹ * g (x i) * w i := by
  unfold empiricalProcess
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- The empirical process sends pointwise function differences to differences of evaluations. -/
lemma empiricalProcess_sub (n : ℕ) (x : Fin n → X) (g₁ g₂ : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x g₁ w - empiricalProcess n x g₂ w =
    empiricalProcess n x (fun y => g₁ y - g₂ y) w := by
  simp only [empiricalProcess, ← Finset.sum_sub_distrib, ← mul_sub, mul_comm (w _), sub_mul]

/-- The empirical process at the regression error Δ̂ = f̂ - f* is the normalized weighted
sum of the differences between the estimate and the true regression function at the sample points. -/
lemma empiricalProcess_error_eq {n : ℕ} {X : Type*} (M : RegressionModel n X)
    (f_hat : X → ℝ) (w : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i, w i * (f_hat (M.x i) - M.f_star (M.x i)) =
    empiricalProcess n M.x (fun y => f_hat y - M.f_star y) w := by
  rfl

/-- Negating the weight vector negates the empirical process. -/
lemma empiricalProcess_neg_w (n : ℕ) (x : Fin n → X) (g : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x g (fun i => -(w i)) = -empiricalProcess n x g w := by
  unfold empiricalProcess
  simp only [neg_mul, Finset.sum_neg_distrib, mul_neg]


/-! ## Empirical Process Increment Distribution

The increment Z_{g₁} - Z_{g₂} has MGF matching a centered Gaussian with variance ‖g₁ - g₂‖_n²/n.
-/

/-- The signed differences `g₁ (x i) - g₂ (x i)` at the sample points. -/
def diffValues (n : ℕ) (x : Fin n → X) (g₁ g₂ : X → ℝ) : Fin n → ℝ :=
  empiricalMetricImage n x (fun y => g₁ y - g₂ y)

/-- The increment Z_{g₁} - Z_{g₂} equals the weighted sum (1/n) Σᵢ wᵢ dᵢ
where dᵢ = g₁(xᵢ) - g₂(xᵢ). -/
private lemma empiricalProcess_increment_eq_weighted_sum (n : ℕ) (x : Fin n → X)
    (g₁ g₂ : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x g₁ w - empiricalProcess n x g₂ w =
    ∑ i, (n : ℝ)⁻¹ * (diffValues n x g₁ g₂ i) * w i := by
  rw [empiricalProcess_sub, empiricalProcess_eq_sum]
  rfl

/-- The squared increment coefficients sum to the squared empirical norm of the sample
differences divided by the sample size. -/
private lemma empiricalProcess_increment_variance (n : ℕ) (x : Fin n → X)
    (g₁ g₂ : X → ℝ) :
    ∑ i, ((n : ℝ)⁻¹ * (diffValues n x g₁ g₂ i))^2 =
    (empiricalNorm n (diffValues n x g₁ g₂))^2 / n := by
  rw [empiricalNorm_sq n (diffValues n x g₁ g₂)]
  -- Expand LHS: ∑ (n⁻¹ * d_i)² = ∑ n⁻² * d_i² = n⁻² * ∑ d_i²
  have h_lhs : ∑ i, ((n : ℝ)⁻¹ * diffValues n x g₁ g₂ i)^2 =
      (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ i, (diffValues n x g₁ g₂ i)^2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
    ring
  rw [h_lhs, div_eq_mul_inv]
  ring

/-! ## MGF Bound for Empirical Process

We show E[exp(t (Z_{g₁} - Z_{g₂}))] = exp(t² ‖g₁-g₂‖_n² / (2n))
which is exactly exp(t² τ² ‖g₁-g₂‖_n² / 2) with τ = 1/√n.
-/

/-- Under standard Gaussian product weights and for nonzero sample size, the increment has
moment-generating function `exp (t^2 * ‖g₁ - g₂‖_n² / (2 * n))`, where the norm is
taken on the sampled difference values. -/
lemma empiricalProcess_increment_mgf (n : ℕ) [_hn : NeZero n] (x : Fin n → X)
    (g₁ g₂ : X → ℝ) (t : ℝ) :
    ∫ w, Real.exp (t * (empiricalProcess n x g₁ w - empiricalProcess n x g₂ w))
      ∂(stdGaussianPi n) =
    Real.exp (t^2 * (empiricalNorm n (diffValues n x g₁ g₂))^2 / (2 * n)) := by
  simp only [empiricalProcess_increment_eq_weighted_sum]
  change mgf (fun w => ∑ i, (n : ℝ)⁻¹ * diffValues n x g₁ g₂ i * w i) (stdGaussianPi n) t = _
  rw [mgf_linear_sum_stdGaussianPi, empiricalProcess_increment_variance]
  congr 1
  ring

/-- The sub-Gaussian increment scale per unit of empirical distance is `1 / Real.sqrt n`. -/
noncomputable def subGaussianParam (n : ℕ) : ℝ := 1 / Real.sqrt n

/-- For positive `n`, dividing `d^2` by `2 * n` equals scaling it by `(1 / √n)^2 / 2`. -/
private lemma subGaussian_exponent_eq (n : ℕ) (hn : 0 < n) (d : ℝ) :
    d^2 / (2 * n) = (subGaussianParam n)^2 * d^2 / 2 := by
  unfold subGaussianParam
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (1 / Real.sqrt n)^2 = 1 / n := by
    rw [div_pow, one_pow, sq_sqrt (le_of_lt hn_pos)]
  rw [h1]
  ring

/-- For positive sample size and standard Gaussian product weights, the exponential moment of
each empirical process increment at tilt `t` is at most `exp (t² τ² ‖g₁ - g₂‖_n² / 2)`.
Here `τ = 1/√n` and `‖g₁ - g₂‖_n` is the empirical distance of the sampled values.
The Gaussian increment attains this bound. -/
theorem empiricalProcess_isSubGaussian (n : ℕ) (hn : 0 < n) (x : Fin n → X) :
    let μ := stdGaussianPi n
    let τ := subGaussianParam n
    ∀ g₁ g₂ : X → ℝ, ∀ t : ℝ,
      ∫ w, Real.exp (t * (empiricalProcess n x g₁ w - empiricalProcess n x g₂ w)) ∂μ ≤
      Real.exp (t^2 * τ^2 * (empiricalNorm n (diffValues n x g₁ g₂))^2 / 2) := by
  intro μ τ g₁ g₂ t
  rw [empiricalProcess_increment_mgf n (_hn := ⟨hn.ne'⟩) x g₁ g₂ t]
  apply le_of_eq
  congr 1
  change t^2 * (empiricalNorm n (diffValues n x g₁ g₂))^2 / (2 * n) =
    t^2 * (subGaussianParam n)^2 * (empiricalNorm n (diffValues n x g₁ g₂))^2 / 2
  calc
    _ = t^2 * ((empiricalNorm n (diffValues n x g₁ g₂))^2 / (2 * n)) := by ring
    _ = _ := by rw [subGaussian_exponent_eq n hn]; ring

/-- For positive sample size, the exponential moment of an empirical process increment under
standard Gaussian product weights is bounded by `exp (t² ‖g₁ - g₂‖_n² / (2 * n))`,
where `‖g₁ - g₂‖_n` is the empirical distance between the sampled functions. -/
lemma empiricalProcess_subGaussian_bound (n : ℕ) (hn : 0 < n) (x : Fin n → X)
    (g₁ g₂ : X → ℝ) (t : ℝ) :
    ∫ w, Real.exp (t * (empiricalProcess n x g₁ w - empiricalProcess n x g₂ w))
      ∂(stdGaussianPi n) ≤
    Real.exp (t^2 * (1 / n) * (empiricalNorm n (diffValues n x g₁ g₂))^2 / 2) := by
  rw [empiricalProcess_increment_mgf n (_hn := ⟨hn.ne'⟩) x g₁ g₂ t]
  apply le_of_eq
  congr 1
  ring

/-! ## Normalized pairings on empirical vectors -/

/-- The process indexed by empirical vectors pairs `v` with the weights `w` using
the normalized inner product `Z_v(w) = (1/n) Σᵢ wᵢ vᵢ`. -/
noncomputable def innerProductProcess (n : ℕ) (v : EmpiricalSpace n) (w : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, w i * v i

/-- As a linear form in the weights, the normalized pairing has coefficients
`(n : ℝ)⁻¹ * v i`. -/
lemma innerProductProcess_eq_sum (n : ℕ) (v : EmpiricalSpace n) (w : Fin n → ℝ) :
    innerProductProcess n v w = ∑ i, (n : ℝ)⁻¹ * v i * w i :=
  empiricalProcess_eq_sum n id v w

/-- The absolute normalized pairing is bounded by the product of the empirical norms
of the weights and the index, including for the empty sample. -/
lemma abs_innerProductProcess_le (n : ℕ) (v : EmpiricalSpace n) (w : Fin n → ℝ) :
    |innerProductProcess n v w| ≤ empiricalNorm n w * empiricalNorm n v := by
  let w' := (EuclideanSpace.equiv (Fin n) ℝ).symm w
  let v' := (EuclideanSpace.equiv (Fin n) ℝ).symm v
  have hcs : |∑ i, w i * v i| ≤ ‖w'‖ * ‖v'‖ := by
    have h := abs_real_inner_le_norm w' v'
    simp only [PiLp.inner_apply, Real.inner_apply] at h
    exact h
  have hn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  calc
    |innerProductProcess n v w| = (n : ℝ)⁻¹ * |∑ i, w i * v i| := by
      rw [innerProductProcess, abs_mul, abs_of_nonneg hn]
    _ ≤ (n : ℝ)⁻¹ * (‖w'‖ * ‖v'‖) := mul_le_mul_of_nonneg_left hcs hn
    _ = empiricalNorm n w * empiricalNorm n v := by
      simp only [empiricalNorm_eq_scaled_euclideanNorm]
      change _ = (Real.sqrt ((n : ℝ)⁻¹) * ‖w'‖) * (Real.sqrt ((n : ℝ)⁻¹) * ‖v'‖)
      rw [mul_mul_mul_comm, Real.mul_self_sqrt hn]

/-- Subtracting two normalized pairings with the same weights pairs the difference of their indices with those weights. -/
lemma innerProductProcess_sub (n : ℕ) (v₁ v₂ : EmpiricalSpace n) (w : Fin n → ℝ) :
    innerProductProcess n v₁ w - innerProductProcess n v₂ w =
    innerProductProcess n (v₁ - v₂) w := by
  unfold innerProductProcess
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  -- (v₁ - v₂) i = v₁ i - v₂ i by definition of EmpiricalSpace.Sub
  have h_sub : (v₁ - v₂) i = v₁ i - v₂ i := rfl
  rw [h_sub]
  ring

/-- The empirical process at a function is the normalized pairing of its sampled values with the weights. -/
lemma empiricalProcess_eq_innerProductProcess (n : ℕ) (x : Fin n → X) (g : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x g w = innerProductProcess n (empiricalMetricImage n x g) w := by
  unfold empiricalProcess innerProductProcess empiricalMetricImage
  rfl

/-- The inner product process Z_v(w) = (1/n)Σᵢ wᵢvᵢ is sub-Gaussian with parameter σ = 1/√n.

The increment bound holds under the standard Gaussian product measure for positive sample size. -/
lemma innerProductProcess_isSubGaussianProcess (n : ℕ) (hn : 0 < n) :
    let μ := stdGaussianPi n
    let Z := fun (v : EmpiricalSpace n) (w : Fin n → ℝ) => innerProductProcess n v w
    let σ := subGaussianParam n
    IsSubGaussianProcess μ Z σ := by
  intro μ Z σ v₁ v₂ t
  have hdist : dist v₁ v₂ =
      dist (empiricalMetricImage n id v₁) (empiricalMetricImage n id v₂) := rfl
  rw [hdist, dist_empiricalMetricImage]
  exact empiricalProcess_isSubGaussian n hn (id : Fin n → Fin n) v₁ v₂ t

/-- For fixed weights, the normalized pairing is continuous in its empirical index. -/
lemma innerProductProcess_continuous_v (n : ℕ) (w : Fin n → ℝ) :
    Continuous (fun v : EmpiricalSpace n => innerProductProcess n v w) := by
  unfold innerProductProcess
  refine Continuous.mul continuous_const ?_
  refine continuous_finsetSum _ (fun i _ => ?_)
  exact Continuous.mul continuous_const (EmpiricalSpace.continuous_coord n i)

/-- Each increment of the normalized pairing is integrable under the standard Gaussian product measure. -/
lemma innerProductProcess_diff_integrable (n : ℕ) (v₁ v₂ : EmpiricalSpace n) :
    Integrable (fun w => innerProductProcess n v₁ w - innerProductProcess n v₂ w)
      (stdGaussianPi n) := by
  have h_eq : ∀ w, innerProductProcess n v₁ w - innerProductProcess n v₂ w =
      innerProductProcess n (v₁ - v₂) w := innerProductProcess_sub n v₁ v₂
  simp_rw [h_eq]
  unfold innerProductProcess
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro i _
  -- ∫ wᵢ * (v₁ - v₂)ᵢ dμ: linear in wᵢ, which has finite second moment
  apply Integrable.mul_const
  exact integrable_eval_stdGaussianPi i

/-- Each increment of the normalized pairing has mean zero under the standard Gaussian product measure. -/
lemma innerProductProcess_increment_centered (n : ℕ) (v₁ v₂ : EmpiricalSpace n) :
    ∫ w, (innerProductProcess n v₁ w - innerProductProcess n v₂ w) ∂(stdGaussianPi n) = 0 := by
  simp_rw [innerProductProcess_sub, innerProductProcess_eq_sum]
  exact integral_linear_stdGaussianPi_eq_zero (fun i => (n : ℝ)⁻¹ * (v₁ - v₂) i)

/-- Every real exponential tilt of a normalized pairing increment is integrable
under the standard Gaussian product measure. -/
lemma innerProductProcess_exp_integrable (n : ℕ) (v₁ v₂ : EmpiricalSpace n) (l : ℝ) :
    Integrable (fun w => Real.exp (l * (innerProductProcess n v₁ w - innerProductProcess n v₂ w)))
      (stdGaussianPi n) := by
  simp_rw [innerProductProcess_sub, innerProductProcess_eq_sum]
  exact integrable_exp_mul_linear_stdGaussianPi (fun i => (n : ℝ)⁻¹ * (v₁ - v₂) i) l

/-- For a fixed empirical index, the normalized pairing is measurable in the weights. -/
lemma innerProductProcess_measurable (n : ℕ) (v : EmpiricalSpace n) :
    Measurable (fun w => innerProductProcess n v w) := by
  unfold innerProductProcess
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul
  · exact measurable_pi_apply i
  · exact measurable_const

/-! ## Scaling and Gaussian sign symmetry -/

/-- Scaling a function by a real scalar scales its empirical process by that scalar. -/
lemma empiricalProcess_smul (n : ℕ) (x : Fin n → X) (α : ℝ) (g : X → ℝ) (w : Fin n → ℝ) :
    empiricalProcess n x (α • g) w = α * empiricalProcess n x g w := by
  unfold empiricalProcess
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  ring_nf
  congr 1
  ext i
  ring

/-- The empirical process vanishes on the zero function for every weight vector. -/
lemma empiricalProcess_zero (n : ℕ) (x : Fin n → X) (w : Fin n → ℝ) :
    empiricalProcess n x 0 w = 0 := by
  unfold empiricalProcess
  simp

/-- For a star-shaped class, the Gaussian expectation of the supremum of absolute empirical
correlations is at most twice the expected signed supremum, provided both signed
suprema are integrable.

The two signed suprema have equal integrals by Gaussian negation symmetry. -/
lemma integral_abs_sup_le_two_mul_integral_sup_of_starShaped (n : ℕ) (H : Set (X → ℝ)) (x : Fin n → X)
    (hH : IsStarShaped H)
    (hint_pos : Integrable (fun w => ⨆ g ∈ H, empiricalProcess n x g w) (stdGaussianPi n))
    (hint_neg : Integrable (fun w => ⨆ g ∈ H, -empiricalProcess n x g w) (stdGaussianPi n)) :
    ∫ w, ⨆ g ∈ H, |empiricalProcess n x g w| ∂(stdGaussianPi n) ≤
    2 * ∫ w, ⨆ g ∈ H, empiricalProcess n x g w ∂(stdGaussianPi n) := by
  let μ := stdGaussianPi n
  let Z := fun (g : X → ℝ) (w : Fin n → ℝ) => empiricalProcess n x g w
  have h0_mem : (0 : X → ℝ) ∈ H := hH.1
  have hZ0 : ∀ w, Z 0 w = 0 := fun w => empiricalProcess_zero n x w

  have h_nonneg_sup : ∀ (f : (X → ℝ) → ℝ), f 0 = 0 →
      (∀ hbdd : BddAbove (Set.range fun g => ⨆ (_ : g ∈ H), f g), 0 ≤ ⨆ g ∈ H, f g) := by
    intro f hf0 hbdd
    have : f 0 ≤ ⨆ g ∈ H, f g := by
      calc f 0 = ⨆ (_ : (0 : X → ℝ) ∈ H), f 0 := by simp [h0_mem]
        _ ≤ ⨆ g ∈ H, f g := le_ciSup hbdd 0
    linarith [hf0]

  have h_pointwise : ∀ w, ⨆ g ∈ H, |Z g w| ≤ (⨆ g ∈ H, Z g w) + (⨆ g ∈ H, -Z g w) := by
    intro w
    by_cases hbdd_abs : BddAbove (Set.range fun g => ⨆ (_ : g ∈ H), |Z g w|)
    case neg =>
      rw [Real.iSup_of_not_bddAbove hbdd_abs]
      apply add_nonneg
      · by_cases hbdd_pos : BddAbove (Set.range fun g => ⨆ (_ : g ∈ H), Z g w)
        · exact h_nonneg_sup (fun g => Z g w) (hZ0 w) hbdd_pos
        · rw [Real.iSup_of_not_bddAbove hbdd_pos]
      · by_cases hbdd_neg : BddAbove (Set.range fun g => ⨆ (_ : g ∈ H), -Z g w)
        · exact h_nonneg_sup (fun g => -Z g w) (by simp [hZ0 w]) hbdd_neg
        · rw [Real.iSup_of_not_bddAbove hbdd_neg]
    case pos =>
      have hbdd_pos : BddAbove (Set.range fun g => ⨆ (_ : g ∈ H), Z g w) := by
        obtain ⟨M, hM⟩ := hbdd_abs
        refine ⟨M, ?_⟩
        rintro _ ⟨g, rfl⟩
        by_cases hg : g ∈ H
        · simp only [ciSup_pos hg]
          have := hM ⟨g, rfl⟩
          simp only [ciSup_pos hg] at this
          exact (le_abs_self _).trans this
        · simp only [ciSup_neg hg, Real.sSup_empty]
          have := hM ⟨0, rfl⟩
          simp only [ciSup_pos h0_mem, abs_zero, hZ0] at this
          linarith
      have hbdd_neg : BddAbove (Set.range fun g => ⨆ (_ : g ∈ H), -Z g w) := by
        obtain ⟨M, hM⟩ := hbdd_abs
        refine ⟨M, ?_⟩
        rintro _ ⟨g, rfl⟩
        by_cases hg : g ∈ H
        · simp only [ciSup_pos hg]
          have := hM ⟨g, rfl⟩
          simp only [ciSup_pos hg] at this
          calc -Z g w ≤ |-Z g w| := le_abs_self _
            _ = |Z g w| := abs_neg _
            _ ≤ M := this
        · simp only [ciSup_neg hg, Real.sSup_empty]
          have := hM ⟨0, rfl⟩
          simp only [ciSup_pos h0_mem, abs_zero, hZ0] at this
          linarith

      have h_nonneg_pos : 0 ≤ ⨆ g ∈ H, Z g w := h_nonneg_sup (fun g => Z g w) (hZ0 w) hbdd_pos
      have h_nonneg_neg : 0 ≤ ⨆ g ∈ H, -Z g w := h_nonneg_sup (fun g => -Z g w) (by simp [hZ0 w]) hbdd_neg

      apply ciSup_le
      intro g
      by_cases hg : g ∈ H
      case neg =>
        simp only [ciSup_neg hg, Real.sSup_empty]
        exact add_nonneg h_nonneg_pos h_nonneg_neg
      case pos =>
        simp only [ciSup_pos hg]
        cases' abs_cases (Z g w) with h h
        · rw [h.1]
          have h1 : Z g w ≤ ⨆ h ∈ H, Z h w := by
            have : Z g w ≤ ⨆ (_ : g ∈ H), Z g w := by rw [ciSup_pos hg]
            exact le_ciSup_of_le hbdd_pos g this
          linarith
        · rw [h.1]
          have h1 : -Z g w ≤ ⨆ h ∈ H, -Z h w := by
            have : -Z g w ≤ ⨆ (_ : g ∈ H), -Z g w := by rw [ciSup_pos hg]
            exact le_ciSup_of_le hbdd_neg g this
          linarith

  calc ∫ w, ⨆ g ∈ H, |Z g w| ∂μ
      ≤ ∫ w, ((⨆ g ∈ H, Z g w) + (⨆ g ∈ H, -Z g w)) ∂μ := by
        apply integral_mono_of_nonneg
        · apply Filter.Eventually.of_forall
          intro w
          apply Real.iSup_nonneg
          intro g
          by_cases hg : g ∈ H
          · simp only [ciSup_pos hg]; exact abs_nonneg _
          · simp only [ciSup_neg hg, Real.sSup_empty]; exact le_refl 0
        · exact hint_pos.add hint_neg
        · exact Filter.Eventually.of_forall h_pointwise
    _ = ∫ w, (⨆ g ∈ H, Z g w) ∂μ + ∫ w, (⨆ g ∈ H, -Z g w) ∂μ := integral_add hint_pos hint_neg
    _ = ∫ w, (⨆ g ∈ H, Z g w) ∂μ + ∫ w, (⨆ g ∈ H, Z g w) ∂μ := by
        -- Gaussian symmetry: ∫ sup(-Z(w)) dμ = ∫ sup(Z(w)) dμ
        congr 1
        have h_neg_eq : ∀ g w, -Z g w = Z g (-w) := fun g w => by
          simp only [Z]; exact (empiricalProcess_neg_w n x g w).symm
        conv_lhs =>
          arg 2; ext w
          rw [show (⨆ g ∈ H, -Z g w) = (⨆ g ∈ H, Z g (-w)) by
            congr 1; ext g; congr 1; ext _; exact h_neg_eq g w]
        have h_map_eq : μ.map (fun w => -w) = μ := stdGaussianPi_neg_symm n
        have hmeas_neg : Measurable (fun w : Fin n → ℝ => -w) := measurable_neg
        have hf_aes : AEStronglyMeasurable (fun w => ⨆ g ∈ H, Z g w) μ :=
          hint_pos.aestronglyMeasurable
        have hf_aes' : AEStronglyMeasurable (fun w => ⨆ g ∈ H, Z g w) (μ.map (fun w => -w)) := by
          rw [h_map_eq]; exact hf_aes
        calc ∫ w, ⨆ g ∈ H, Z g (-w) ∂μ
            = ∫ w, ⨆ g ∈ H, Z g w ∂(μ.map (fun w => -w)) := by
              symm
              exact integral_map hmeas_neg.aemeasurable hf_aes'
          _ = ∫ w, ⨆ g ∈ H, Z g w ∂μ := by rw [h_map_eq]
    _ = 2 * ∫ w, (⨆ g ∈ H, Z g w) ∂μ := by ring

end LeastSquares

