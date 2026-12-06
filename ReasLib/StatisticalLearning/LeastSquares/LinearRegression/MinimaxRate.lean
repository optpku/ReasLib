/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/
import ReasLib.StatisticalLearning.LeastSquares.MasterErrorBound
import ReasLib.StatisticalLearning.LeastSquares.LinearRegression.GaussianComplexity
import ReasLib.StatisticalLearning.LeastSquares.DudleyApplication

/-!
# Gaussian least-squares prediction error for linear regression

For a fixed design and standard Gaussian noise, the squared empirical prediction error is
bounded with high probability at rate O(σ² d / n) for an injective design of dimension d,
or O(σ² r / n) for a design of positive rank r.

For size s (the dimension or the rank), the local Gaussian complexity is bounded by
(96 · √2) · δ · √s / √n. At the critical radius δ_star = 192 · √2 · σ · √s / √n,
this gives G_n(δ_star) / δ_star ≤ δ_star / (2σ). The master error bound then
controls the squared empirical prediction error by 16 · δ_star².
-/

open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure

namespace LeastSquares

variable {n d : ℕ}

/-! ### Critical radius and localization -/

/-- The factor 96 · √2 in the local Gaussian complexity bound for linear predictors. -/
noncomputable def linear_C1 : ℝ := 96 * Real.sqrt 2

/-- The linear regression critical radius is 2 · σ · (96 · √2) · √d / √n,
where d can be the feature dimension or the design rank. -/
noncomputable def linear_δ_star (σ : ℝ) (d n : ℕ) : ℝ :=
  2 * σ * linear_C1 * Real.sqrt d / Real.sqrt n

/-- The critical radius has the closed form 192 · √2 · σ · √d / √n. -/
lemma linear_δ_star_eq (σ : ℝ) (d n : ℕ) :
    linear_δ_star σ d n = 192 * Real.sqrt 2 * σ * Real.sqrt d / Real.sqrt n := by
  unfold linear_δ_star linear_C1
  ring

/-- The critical radius is positive for positive noise scale, size, and sample count. -/
lemma linear_δ_star_pos {σ : ℝ} (hσ : 0 < σ) (hd : 0 < d) (hn : 0 < n) :
    0 < linear_δ_star σ d n := by
  unfold linear_δ_star linear_C1
  positivity

/-- For an injective design with positive sample size and dimension and positive noise scale σ,
the shifted linear class satisfies the critical inequality at the dimension-based radius.
The local Gaussian complexity bound gives G_n(δ) / δ ≤ (96 · √2) · √d / √n, which
equals δ / (2σ) at this radius. -/
lemma linear_critical_inequality (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (hσ : 0 < σ)
    (hinj : Function.Injective (designMatrixMul x))
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf_star : f_star ∈ linearPredictorClass d) :
    satisfiesCriticalInequality n σ (linear_δ_star σ d n)
      (shiftedClass (linearPredictorClass d) f_star) x := by
  -- Use shiftedClass_eq_self_of_linear to simplify
  rw [shiftedClass_eq_self_of_linear hf_star]
  -- Unfold the critical inequality
  unfold satisfiesCriticalInequality
  -- Get the local Gaussian complexity bound
  have h_bound := linear_local_gaussian_complexity_bound n d hn hd x
    (linear_δ_star_pos hσ hd hn) hinj
  -- Setup positivity facts
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrtn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hδ_pos := linear_δ_star_pos hσ hd hn
  have hδ_ne : linear_δ_star σ d n ≠ 0 := ne_of_gt hδ_pos
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hsqrtn_ne : Real.sqrt n ≠ 0 := ne_of_gt hsqrtn
  -- LHS: G_n(δ_star) / δ_star ≤ C₁ * √d / √n
  have h_lhs : LocalGaussianComplexity n (linearPredictorClass d) (linear_δ_star σ d n) x /
      (linear_δ_star σ d n) ≤ linear_C1 * Real.sqrt d / Real.sqrt n := by
    calc LocalGaussianComplexity n (linearPredictorClass d) (linear_δ_star σ d n) x /
          (linear_δ_star σ d n)
        ≤ ((96 * Real.sqrt 2) * (linear_δ_star σ d n) * Real.sqrt d / Real.sqrt n) /
            (linear_δ_star σ d n) := by
          apply div_le_div_of_nonneg_right h_bound (le_of_lt hδ_pos)
      _ = (96 * Real.sqrt 2) * Real.sqrt d / Real.sqrt n := by
          field_simp
      _ = linear_C1 * Real.sqrt d / Real.sqrt n := rfl
  -- RHS: δ_star / (2σ) = C₁ * √d / √n
  have h_rhs : linear_δ_star σ d n / (2 * σ) = linear_C1 * Real.sqrt d / Real.sqrt n := by
    unfold linear_δ_star
    field_simp
  -- Combine
  calc LocalGaussianComplexity n (linearPredictorClass d) (linear_δ_star σ d n) x /
        (linear_δ_star σ d n)
      ≤ linear_C1 * Real.sqrt d / Real.sqrt n := h_lhs
    _ = linear_δ_star σ d n / (2 * σ) := h_rhs.symm

/-- The empirical sphere at any positive radius is nonempty for linear predictors
    when the design matrix is injective. -/
lemma linear_empiricalSphere_nonempty (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ} (hu : 0 < u)
    (hinj : Function.Injective (designMatrixMul x))
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf_star : f_star ∈ linearPredictorClass d) :
    (empiricalSphere n (shiftedClass (linearPredictorClass d) f_star) u x).Nonempty := by
  rw [shiftedClass_eq_self_of_linear hf_star]
  -- We need to find θ such that empiricalNorm(⟨θ,·⟩) = u
  -- Strategy: Find any θ₀ with nonzero empirical norm, then scale
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- Get a nonzero vector: the first standard basis vector
  let j₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j₀ 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    rw [PiLp.single_eq_zero_iff] at h
    exact one_ne_zero h
  -- Since hinj is injective, designMatrixMul x e₀ ≠ 0
  have hXe₀_ne : designMatrixMul x e₀ ≠ 0 := by
    intro h
    apply he₀_ne
    have h0 : designMatrixMul x 0 = 0 := by
      have : (0 : EuclideanSpace ℝ (Fin d)) = (0 : ℝ) • e₀ := by simp
      rw [this, designMatrixMul_smul, zero_smul]
    exact hinj (h.trans h0.symm)
  -- Thus ‖designMatrixMul x e₀‖ > 0
  have hXe₀_norm_pos : 0 < ‖designMatrixMul x e₀‖ := norm_pos_iff.mpr hXe₀_ne
  -- The linear function has positive empirical norm
  have h_emp_norm_pos : 0 < empiricalNorm n (fun i => @inner ℝ _ _ e₀ (x i)) := by
    rw [empiricalNorm_linear x e₀]
    apply mul_pos
    · exact Real.sqrt_pos.mpr (inv_pos.mpr hn_pos)
    · exact hXe₀_norm_pos
  -- Scale to get exact norm u
  let r := empiricalNorm n (fun i => @inner ℝ _ _ e₀ (x i))
  let c := u / r
  have hc_pos : 0 < c := div_pos hu h_emp_norm_pos
  let θ := c • e₀
  -- The function f(z) = ⟨θ, z⟩ is in linearPredictorClass
  use fun z => @inner ℝ _ _ θ z
  constructor
  · -- f ∈ linearPredictorClass d
    have he₀_mem : (fun z => @inner ℝ _ _ e₀ z) ∈ linearPredictorClass d := ⟨e₀, rfl⟩
    have h_smul : (fun z => @inner ℝ _ _ θ z) = c • (fun z => @inner ℝ _ _ e₀ z) := by
      ext z
      simp only [θ, Pi.smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    rw [h_smul]
    exact smul_mem_linearPredictorClass he₀_mem
  · -- empiricalNorm = u
    show empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)) = u
    have h_inner_smul : ∀ z, @inner ℝ _ _ θ z = c * @inner ℝ _ _ e₀ z := by
      intro z
      simp only [θ, inner_smul_left, RCLike.conj_to_real]
    simp_rw [h_inner_smul]
    have h_sample : (fun i => c * @inner ℝ _ _ e₀ (x i)) =
        c • (fun i => @inner ℝ _ _ e₀ (x i)) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
    rw [h_sample, empiricalNorm_smul_of_nonneg hc_pos.le]
    simp only [c, r]
    rw [div_mul_cancel₀]
    exact ne_of_gt h_emp_norm_pos

/-- For positive sample size and radius u, the absolute empirical correlations on the
localized shifted linear class are bounded above by u / √n times the Euclidean norm of w. -/
private lemma linear_bddAbove_at_radius (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ} (hu : 0 < u)
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} :
    ∀ w : Fin n → ℝ,
      BddAbove {y | ∃ h ∈ localizedBall (shiftedClass (linearPredictorClass d) f_star) u x,
        y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|} := by
  intro w
  refine ⟨u / Real.sqrt n * euclideanNorm n w, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact empiricalProcess_le_delta_norm n hn x (shiftedClass (linearPredictorClass d) f_star)
    u hu h hh w

/-! ### Dimension-based prediction bounds -/

/-- The factor 16 · (192 · √2)² multiplying the squared prediction-error rate. -/
noncomputable def linear_C₁ : ℝ := 16 * (192 * Real.sqrt 2)^2

/-- The common squared prediction-error prefactor is positive. -/
lemma linear_C₁_pos : 0 < linear_C₁ := by
  unfold linear_C₁
  positivity

/-- The factor (192 · √2)² / 2 multiplying the dimension or rank in the exponential tail. -/
noncomputable def linear_C₂ : ℝ := (192 * Real.sqrt 2)^2 / 2

/-- The common exponential tail coefficient is positive. -/
lemma linear_C₂_pos : 0 < linear_C₂ := by
  unfold linear_C₂
  positivity

/-- For a fixed injective design with positive sample size n and dimension d, a linear
true predictor and a pointwise least-squares estimator satisfy a squared empirical
prediction-error bound. There are positive constants C₁ and C₂ such that the error
is at most C₁ · σ² · d / n with probability at least 1 − exp(−C₂ · d) under the
standard Gaussian product measure on the noise vector. -/
theorem linear_minimax_rate (hn : 0 < n) (hd : 0 < d)
    (M : RegressionModel n (EuclideanSpace ℝ (Fin d)))
    (hf_star : M.f_star ∈ linearPredictorClass d)
    (hinj : Function.Injective (designMatrixMul M.x))
    (f_hat : (Fin n → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_hat : ∀ w, isLeastSquaresEstimator (M.response w) (linearPredictorClass d) M.x (f_hat w)) :
    ∃ C₁ C₂ : ℝ, C₁ > 0 ∧ C₂ > 0 ∧
      (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
          C₁ * M.σ^2 * d / n}).toReal ≥ 1 - exp (-C₂ * d) := by
  refine ⟨linear_C₁, linear_C₂, linear_C₁_pos, linear_C₂_pos, ?_⟩
  -- Define δ_star and t
  set δ_star := linear_δ_star M.σ d n with hδ_star_def
  have hδ_star_pos := linear_δ_star_pos M.hσ_pos hd hn
  -- For the main theorem, we take t = δ_star (simplest case of master error bound)
  -- Step 1: Verify all hypotheses of master_error_bound
  have hCI := linear_critical_inequality hn hd M.x M.σ M.hσ_pos hinj hf_star
  have hH_star := shiftedClass_isStarShaped_of_linear hf_star
  -- For t = δ_star, √(t·δ_star) = √(δ_star²) = δ_star
  have h_sqrt_eq : Real.sqrt (δ_star * δ_star) = δ_star := by
    rw [← sq]
    exact Real.sqrt_sq (le_of_lt hδ_star_pos)
  -- Nonemptiness of empirical sphere at √(δ_star²) = δ_star
  have hne : (empiricalSphere n (shiftedClass (linearPredictorClass d) M.f_star) (Real.sqrt (δ_star * δ_star)) M.x).Nonempty := by
    rw [h_sqrt_eq]
    exact linear_empiricalSphere_nonempty hn hd M.x hδ_star_pos hinj hf_star
  -- Integrability at √(t·δ_star) = δ_star
  have hint_u : Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass (linearPredictorClass d) M.f_star)
      (Real.sqrt (δ_star * δ_star)) M.x, |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|) (stdGaussianPi n) := by
    rw [h_sqrt_eq]
    exact localGaussianComplexity_integrand_integrable n
      (shiftedClass (linearPredictorClass d) M.f_star) δ_star hδ_star_pos M.x
  -- Integrability at δ_star
  have hint_δ : Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass (linearPredictorClass d) M.f_star)
      δ_star M.x, |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|) (stdGaussianPi n) :=
    localGaussianComplexity_integrand_integrable n
      (shiftedClass (linearPredictorClass d) M.f_star) δ_star hδ_star_pos M.x
  -- Boundedness at √(t·δ_star) = δ_star
  have hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall (shiftedClass (linearPredictorClass d) M.f_star)
      (Real.sqrt (δ_star * δ_star)) M.x, y = |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|} := by
    rw [h_sqrt_eq]
    exact linear_bddAbove_at_radius hn M.x hδ_star_pos
  -- Step 2: Apply master_error_bound with t = δ_star
  have h_master := master_error_bound hn M (linearPredictorClass d) hf_star δ_star hδ_star_pos
    hCI hH_star δ_star (le_refl δ_star) f_hat hf_hat hne hint_u hint_δ hbdd
  -- Step 3: Show the bound 16·δ_star² = linear_C₁ · σ² · d / n
  have h_bound_eq : 16 * δ_star * δ_star = linear_C₁ * M.σ^2 * d / n := by
    rw [hδ_star_def, linear_δ_star_eq]
    unfold linear_C₁
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_n_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hsqrt_d_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    have hsqrt_n_ne : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    field_simp
    -- After field_simp, simplify sqrt terms and use ring
    rw [hsqrt_d_sq, hsqrt_n_sq]
    ring
  -- Step 4: Show the exponent n·δ_star²/(2σ²) = linear_C₂ · d
  have h_exp_eq : -n * δ_star * δ_star / (2 * M.σ^2) = -linear_C₂ * d := by
    rw [hδ_star_def, linear_δ_star_eq]
    unfold linear_C₂
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_n_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hsqrt_d_sq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
    have hsqrt_n_ne : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    have hσ_ne : M.σ ≠ 0 := ne_of_gt M.hσ_pos
    field_simp
    -- After field_simp, simplify sqrt terms
    rw [hsqrt_d_sq, hsqrt_n_sq]
  -- Step 5: Apply the result
  calc (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
          linear_C₁ * M.σ^2 * d / n}).toReal
      ≥ (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
          16 * δ_star * δ_star}).toReal := by
        apply ENNReal.toReal_mono
        · apply ne_of_lt
          exact measure_lt_top _ _
        · apply MeasureTheory.measure_mono
          intro w hw
          simp only [Set.mem_setOf_eq] at hw ⊢
          calc (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2
              ≤ 16 * δ_star * δ_star := hw
            _ = linear_C₁ * M.σ^2 * d / n := h_bound_eq
    _ ≥ 1 - exp (-n * δ_star * δ_star / (2 * M.σ^2)) := h_master
    _ = 1 - exp (-linear_C₂ * d) := by rw [h_exp_eq]

/-- For a fixed injective design with positive sample size and dimension, a linear true
predictor and a pointwise least-squares estimator have squared empirical prediction error at
most 16 · δ_star² with probability at least 1 − exp(−n · δ_star² / (2 · σ²)) under the
standard Gaussian product measure. Here δ_star is the dimension-based critical radius. -/
theorem linear_minimax_rate_explicit (hn : 0 < n) (hd : 0 < d)
    (M : RegressionModel n (EuclideanSpace ℝ (Fin d)))
    (hf_star : M.f_star ∈ linearPredictorClass d)
    (hinj : Function.Injective (designMatrixMul M.x))
    (f_hat : (Fin n → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_hat : ∀ w, isLeastSquaresEstimator (M.response w) (linearPredictorClass d) M.x (f_hat w)) :
    (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
        16 * (linear_δ_star M.σ d n)^2}).toReal ≥
      1 - exp (-n * (linear_δ_star M.σ d n)^2 / (2 * M.σ^2)) := by
  have hδ_pos := linear_δ_star_pos M.hσ_pos hd hn
  -- Apply master_error_bound
  set δ_star := linear_δ_star M.σ d n
  have hCI := linear_critical_inequality hn hd M.x M.σ M.hσ_pos hinj hf_star
  have hH_star := shiftedClass_isStarShaped_of_linear hf_star
  have h_sqrt_eq : Real.sqrt (δ_star * δ_star) = δ_star := by
    rw [← sq]
    exact Real.sqrt_sq (le_of_lt hδ_pos)
  have hne : (empiricalSphere n (shiftedClass (linearPredictorClass d) M.f_star) (Real.sqrt (δ_star * δ_star)) M.x).Nonempty := by
    rw [h_sqrt_eq]
    exact linear_empiricalSphere_nonempty hn hd M.x hδ_pos hinj hf_star
  have hint_u : Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass (linearPredictorClass d) M.f_star)
      (Real.sqrt (δ_star * δ_star)) M.x, |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|) (stdGaussianPi n) := by
    rw [h_sqrt_eq]
    exact localGaussianComplexity_integrand_integrable n
      (shiftedClass (linearPredictorClass d) M.f_star) δ_star hδ_pos M.x
  have hint_δ : Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass (linearPredictorClass d) M.f_star)
      δ_star M.x, |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|) (stdGaussianPi n) :=
    localGaussianComplexity_integrand_integrable n
      (shiftedClass (linearPredictorClass d) M.f_star) δ_star hδ_pos M.x
  have hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall (shiftedClass (linearPredictorClass d) M.f_star)
      (Real.sqrt (δ_star * δ_star)) M.x, y = |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|} := by
    rw [h_sqrt_eq]
    exact linear_bddAbove_at_radius hn M.x hδ_pos
  have h_master := master_error_bound hn M (linearPredictorClass d) hf_star δ_star hδ_pos
    hCI hH_star δ_star (le_refl δ_star) f_hat hf_hat hne hint_u hint_δ hbdd
  -- Convert using sq = mul self
  have h_sq_eq : δ_star^2 = δ_star * δ_star := sq δ_star
  have h_bound_eq : 16 * δ_star^2 = 16 * δ_star * δ_star := by rw [h_sq_eq]; ring
  have h_exp_eq : -n * δ_star^2 / (2 * M.σ^2) = -n * δ_star * δ_star / (2 * M.σ^2) := by
    rw [h_sq_eq]; ring
  rw [h_bound_eq, h_exp_eq]
  exact h_master

/-! ### Rank-based prediction bounds

For a design of positive rank r, the squared empirical prediction-error rate is O(σ² · r / n).
For injective designs, the rank equals the feature dimension.
-/

/-- For a design with positive sample size and rank and positive noise scale, the shifted
linear class satisfies the critical inequality at the radius based on the design rank.
This uses the local Gaussian complexity bound in terms of the design rank. -/
lemma linear_critical_inequality_rank (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (σ : ℝ) (hσ : 0 < σ)
    (hr : 0 < designMatrixRank x)
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf_star : f_star ∈ linearPredictorClass d) :
    satisfiesCriticalInequality n σ (linear_δ_star σ (designMatrixRank x) n)
      (shiftedClass (linearPredictorClass d) f_star) x := by
  rw [shiftedClass_eq_self_of_linear hf_star]
  unfold satisfiesCriticalInequality
  -- Get the local Gaussian complexity bound using rank
  have h_bound := linear_local_gaussian_complexity_bound_rank n d hn x
    (linear_δ_star_pos hσ hr hn) hr
  -- Setup positivity facts
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrtn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hδ_pos := linear_δ_star_pos hσ hr hn
  have hδ_ne : linear_δ_star σ (designMatrixRank x) n ≠ 0 := ne_of_gt hδ_pos
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hsqrtn_ne : Real.sqrt n ≠ 0 := ne_of_gt hsqrtn
  -- LHS: G_n(δ_star) / δ_star ≤ C₁ * √r / √n
  have h_lhs : LocalGaussianComplexity n (linearPredictorClass d)
      (linear_δ_star σ (designMatrixRank x) n) x /
      (linear_δ_star σ (designMatrixRank x) n) ≤
      linear_C1 * Real.sqrt (designMatrixRank x) / Real.sqrt n := by
    calc LocalGaussianComplexity n (linearPredictorClass d)
          (linear_δ_star σ (designMatrixRank x) n) x /
          (linear_δ_star σ (designMatrixRank x) n)
        ≤ ((96 * Real.sqrt 2) * (linear_δ_star σ (designMatrixRank x) n) *
            Real.sqrt (designMatrixRank x) / Real.sqrt n) /
            (linear_δ_star σ (designMatrixRank x) n) := by
          apply div_le_div_of_nonneg_right h_bound (le_of_lt hδ_pos)
      _ = (96 * Real.sqrt 2) * Real.sqrt (designMatrixRank x) / Real.sqrt n := by
          field_simp
      _ = linear_C1 * Real.sqrt (designMatrixRank x) / Real.sqrt n := rfl
  -- RHS: δ_star / (2σ) = C₁ * √r / √n
  have h_rhs : linear_δ_star σ (designMatrixRank x) n / (2 * σ) =
      linear_C1 * Real.sqrt (designMatrixRank x) / Real.sqrt n := by
    unfold linear_δ_star
    field_simp
  -- Combine
  calc LocalGaussianComplexity n (linearPredictorClass d)
        (linear_δ_star σ (designMatrixRank x) n) x /
        (linear_δ_star σ (designMatrixRank x) n)
      ≤ linear_C1 * Real.sqrt (designMatrixRank x) / Real.sqrt n := h_lhs
    _ = linear_δ_star σ (designMatrixRank x) n / (2 * σ) := h_rhs.symm

/-- The empirical sphere of the shifted linear class is nonempty at every positive radius
for a nonempty sample whose design matrix has positive rank. -/
lemma linear_empiricalSphere_nonempty_rank (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ} (hu : 0 < u)
    (hr : 0 < designMatrixRank x)
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf_star : f_star ∈ linearPredictorClass d) :
    (empiricalSphere n (shiftedClass (linearPredictorClass d) f_star) u x).Nonempty := by
  rw [shiftedClass_eq_self_of_linear hf_star]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- From positive rank, get θ₀ with designMatrixMul x θ₀ ≠ 0
  rw [designMatrixRank_pos_iff] at hr
  obtain ⟨θ₀, hθ₀_ne⟩ := hr
  -- Thus ‖designMatrixMul x θ₀‖ > 0
  have hXθ₀_norm_pos : 0 < ‖designMatrixMul x θ₀‖ := norm_pos_iff.mpr hθ₀_ne
  -- The linear function has positive empirical norm
  have h_emp_norm_pos : 0 < empiricalNorm n (fun i => @inner ℝ _ _ θ₀ (x i)) := by
    rw [empiricalNorm_linear x θ₀]
    apply mul_pos
    · exact Real.sqrt_pos.mpr (inv_pos.mpr hn_pos)
    · exact hXθ₀_norm_pos
  -- Scale to get exact norm u
  let r := empiricalNorm n (fun i => @inner ℝ _ _ θ₀ (x i))
  let c := u / r
  have hc_pos : 0 < c := div_pos hu h_emp_norm_pos
  let θ := c • θ₀
  -- The function f(z) = ⟨θ, z⟩ is in linearPredictorClass
  use fun z => @inner ℝ _ _ θ z
  constructor
  · -- f ∈ linearPredictorClass d
    have hθ₀_mem : (fun z => @inner ℝ _ _ θ₀ z) ∈ linearPredictorClass d := ⟨θ₀, rfl⟩
    have h_smul : (fun z => @inner ℝ _ _ θ z) = c • (fun z => @inner ℝ _ _ θ₀ z) := by
      ext z
      simp only [θ, Pi.smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    rw [h_smul]
    exact smul_mem_linearPredictorClass hθ₀_mem
  · -- empiricalNorm = u
    show empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)) = u
    have h_inner_smul : ∀ z, @inner ℝ _ _ θ z = c * @inner ℝ _ _ θ₀ z := by
      intro z
      simp only [θ, inner_smul_left, RCLike.conj_to_real]
    simp_rw [h_inner_smul]
    have h_sample : (fun i => c * @inner ℝ _ _ θ₀ (x i)) =
        c • (fun i => @inner ℝ _ _ θ₀ (x i)) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
    rw [h_sample, empiricalNorm_smul_of_nonneg hc_pos.le]
    simp only [c, r]
    rw [div_mul_cancel₀]
    exact ne_of_gt h_emp_norm_pos

/-- For a nonempty fixed design of positive rank r, a linear true predictor and a pointwise
least-squares estimator satisfy a squared empirical prediction-error bound.
There are positive constants C₁ and C₂ such that the error is at most C₁ · σ² · r / n
with probability at least 1 − exp(−C₂ · r) under the standard Gaussian product measure. -/
theorem linear_minimax_rate_rank (hn : 0 < n)
    (M : RegressionModel n (EuclideanSpace ℝ (Fin d)))
    (hf_star : M.f_star ∈ linearPredictorClass d)
    (hr : 0 < designMatrixRank M.x)
    (f_hat : (Fin n → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (hf_hat : ∀ w, isLeastSquaresEstimator (M.response w) (linearPredictorClass d) M.x (f_hat w)) :
    ∃ C₁ C₂ : ℝ, C₁ > 0 ∧ C₂ > 0 ∧
      (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
          C₁ * M.σ^2 * (designMatrixRank M.x) / n}).toReal ≥
        1 - exp (-C₂ * (designMatrixRank M.x)) := by
  refine ⟨linear_C₁, linear_C₂, linear_C₁_pos, linear_C₂_pos, ?_⟩
  -- Define δ_star using rank
  set r := designMatrixRank M.x
  set δ_star := linear_δ_star M.σ r n with hδ_star_def
  have hδ_star_pos := linear_δ_star_pos M.hσ_pos hr hn
  -- Step 1: Verify all hypotheses of master_error_bound
  have hCI := linear_critical_inequality_rank hn M.x M.σ M.hσ_pos hr hf_star
  have hH_star := shiftedClass_isStarShaped_of_linear hf_star
  -- For t = δ_star, √(t·δ_star) = √(δ_star²) = δ_star
  have h_sqrt_eq : Real.sqrt (δ_star * δ_star) = δ_star := by
    rw [← sq]
    exact Real.sqrt_sq (le_of_lt hδ_star_pos)
  -- Nonemptiness of empirical sphere at √(δ_star²) = δ_star
  have hne : (empiricalSphere n (shiftedClass (linearPredictorClass d) M.f_star)
      (Real.sqrt (δ_star * δ_star)) M.x).Nonempty := by
    rw [h_sqrt_eq]
    exact linear_empiricalSphere_nonempty_rank hn M.x hδ_star_pos hr hf_star
  -- Integrability at √(t·δ_star) = δ_star
  have hint_u : Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass (linearPredictorClass d) M.f_star)
      (Real.sqrt (δ_star * δ_star)) M.x, |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|) (stdGaussianPi n) := by
    rw [h_sqrt_eq]
    exact localGaussianComplexity_integrand_integrable n
      (shiftedClass (linearPredictorClass d) M.f_star) δ_star hδ_star_pos M.x
  -- Integrability at δ_star
  have hint_δ : Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass (linearPredictorClass d) M.f_star)
      δ_star M.x, |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|) (stdGaussianPi n) :=
    localGaussianComplexity_integrand_integrable n
      (shiftedClass (linearPredictorClass d) M.f_star) δ_star hδ_star_pos M.x
  -- Boundedness at √(t·δ_star) = δ_star
  have hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall (shiftedClass (linearPredictorClass d) M.f_star)
      (Real.sqrt (δ_star * δ_star)) M.x, y = |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|} := by
    rw [h_sqrt_eq]
    exact linear_bddAbove_at_radius hn M.x hδ_star_pos
  -- Step 2: Apply master_error_bound with t = δ_star
  have h_master := master_error_bound hn M (linearPredictorClass d) hf_star δ_star hδ_star_pos
    hCI hH_star δ_star (le_refl δ_star) f_hat hf_hat hne hint_u hint_δ hbdd
  -- Step 3: Show the bound 16·δ_star² = linear_C₁ · σ² · r / n
  have h_bound_eq : 16 * δ_star * δ_star = linear_C₁ * M.σ^2 * r / n := by
    rw [hδ_star_def, linear_δ_star_eq]
    unfold linear_C₁
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_n_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hsqrt_r_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (Nat.cast_nonneg r)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    have hsqrt_n_ne : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    field_simp
    rw [hsqrt_r_sq, hsqrt_n_sq]
    ring
  -- Step 4: Show the exponent n·δ_star²/(2σ²) = linear_C₂ · r
  have h_exp_eq : -n * δ_star * δ_star / (2 * M.σ^2) = -linear_C₂ * r := by
    rw [hδ_star_def, linear_δ_star_eq]
    unfold linear_C₂
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqrt_n_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hsqrt_r_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (Nat.cast_nonneg r)
    have hsqrt_n_ne : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    have hσ_ne : M.σ ≠ 0 := ne_of_gt M.hσ_pos
    field_simp
    rw [hsqrt_r_sq, hsqrt_n_sq]
  -- Step 5: Apply the result
  calc (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
          linear_C₁ * M.σ^2 * r / n}).toReal
      ≥ (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
          16 * δ_star * δ_star}).toReal := by
        apply ENNReal.toReal_mono
        · apply ne_of_lt
          exact measure_lt_top _ _
        · apply MeasureTheory.measure_mono
          intro w hw
          simp only [Set.mem_setOf_eq] at hw ⊢
          calc (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2
              ≤ 16 * δ_star * δ_star := hw
            _ = linear_C₁ * M.σ^2 * r / n := h_bound_eq
    _ ≥ 1 - exp (-n * δ_star * δ_star / (2 * M.σ^2)) := h_master
    _ = 1 - exp (-linear_C₂ * r) := by rw [h_exp_eq]

end LeastSquares
