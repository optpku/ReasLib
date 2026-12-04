/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Uniform limits and differentiation

Two scaled sine sequences converge uniformly to zero while exhibiting different
failures of convergence of their derivatives. The positive-index functions
`sqrt(1/n^2 + x^2)` are differentiable and converge uniformly to absolute value,
which is nondifferentiable at zero. The quadratic reciprocal sequence
`1 / (1 + (n + 1) * x^2)` converges pointwise to a spike at zero. Its derivatives
converge pointwise to zero and fail to converge uniformly on any nondegenerate
closed interval containing zero.
-/

@[expose] public section

/-- The sequence of functions `f_n(x) = n^{-1/2} sin(n x)` on `ℝ`. -/
noncomputable def sinScaledSeq (n : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * Real.sin ((n : ℝ) * x)

/-- The reciprocal square root of the natural index is eventually less than any positive real. -/
private lemma eventually_inv_sqrt_natCast_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (Real.sqrt (n : ℝ))⁻¹ < ε := by
  have hposinv : 0 < ε⁻¹ := inv_pos.mpr hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (ε⁻¹) ^ 2 < (N : ℝ) := by
    exact exists_nat_gt ((ε⁻¹) ^ 2)
  refine Filter.eventually_atTop.2 ?_
  refine ⟨N, ?_⟩
  intro n hn
  have hN' : (ε⁻¹) ^ 2 < (n : ℝ) := by
    have hNle : (N : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn
    exact lt_of_lt_of_le hN hNle
  have hsqrt : ε⁻¹ < Real.sqrt (n : ℝ) := by
    have hsqrt' : Real.sqrt ((ε⁻¹) ^ 2) < Real.sqrt (n : ℝ) := by
      exact Real.sqrt_lt_sqrt (sq_nonneg (ε⁻¹)) hN'
    have hsqrt'' : |ε⁻¹| < Real.sqrt (n : ℝ) := by
      calc
        |ε⁻¹| = Real.sqrt ((ε⁻¹) ^ 2) := by
          symm
          exact Real.sqrt_sq_eq_abs (ε⁻¹)
        _ < Real.sqrt (n : ℝ) := hsqrt'
    simpa [abs_of_pos hposinv] using hsqrt''
  have hpossqrt : 0 < Real.sqrt (n : ℝ) := by
    have hnpos : 0 < (n : ℝ) := by
      exact lt_of_le_of_lt (sq_nonneg (ε⁻¹)) hN'
    exact (Real.sqrt_pos).2 hnpos
  exact (inv_lt_comm₀ hpossqrt hε).2 hsqrt

/-- The scaled sine sequence has distance from zero at most the reciprocal square root of its index. -/
lemma norm_sinScaledSeq_le_inv_sqrt (n : ℕ) (x : ℝ) :
    ‖sinScaledSeq n x - (0 : ℝ)‖ ≤ (Real.sqrt (n : ℝ))⁻¹ := by
  have hsin : ‖Real.sin ((n : ℝ) * x)‖ ≤ (1 : ℝ) := by
    simpa [Real.norm_eq_abs] using (Real.abs_sin_le_one ((n : ℝ) * x))
  have hnonneg : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by
    exact (inv_nonneg).2 (Real.sqrt_nonneg _)
  calc
    ‖sinScaledSeq n x - (0 : ℝ)‖ = ‖sinScaledSeq n x‖ := by
      simp 
    _ = ‖(Real.sqrt (n : ℝ))⁻¹ * Real.sin ((n : ℝ) * x)‖ := by
      simp [sinScaledSeq]
    _ = ‖(Real.sqrt (n : ℝ))⁻¹‖ * ‖Real.sin ((n : ℝ) * x)‖ := by
      simpa [norm_mul]
    _ ≤ ‖(Real.sqrt (n : ℝ))⁻¹‖ * 1 := by
      exact mul_le_mul_of_nonneg_left hsin (norm_nonneg _)
    _ = ‖(Real.sqrt (n : ℝ))⁻¹‖ := by simp
    _ = (Real.sqrt (n : ℝ))⁻¹ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg]

/-- The derivative of the scaled sine sequence is the corresponding scaled cosine. -/
lemma deriv_sinScaledSeq (n : ℕ) (x : ℝ) :
    deriv (sinScaledSeq n) x =
      (Real.sqrt (n : ℝ))⁻¹ * (Real.cos ((n : ℝ) * x) * (n : ℝ)) := by
  have hmul : HasDerivAt (fun y : ℝ => (n : ℝ) * y) (n : ℝ) x := by
    simpa using (hasDerivAt_const_mul (n : ℝ) : HasDerivAt (fun y : ℝ => (n : ℝ) * y) (n : ℝ) x)
  have hsin :
      HasDerivAt (fun y : ℝ => Real.sin ((n : ℝ) * y))
        (Real.cos ((n : ℝ) * x) * (n : ℝ)) x := by
    exact (Real.hasDerivAt_sin ((n : ℝ) * x)).comp x hmul
  have hconst :
      HasDerivAt
        (fun y : ℝ => (Real.sqrt (n : ℝ))⁻¹ * Real.sin ((n : ℝ) * y))
        ((Real.sqrt (n : ℝ))⁻¹ * (Real.cos ((n : ℝ) * x) * (n : ℝ))) x := by
    exact hsin.const_mul (Real.sqrt (n : ℝ))⁻¹
  change
      deriv (fun y : ℝ => (Real.sqrt (n : ℝ))⁻¹ * Real.sin ((n : ℝ) * y)) x =
        (Real.sqrt (n : ℝ))⁻¹ * (Real.cos ((n : ℝ) * x) * (n : ℝ))
  exact hconst.deriv

/-- The derivatives of the scaled sine sequence at zero do not converge to zero. -/
lemma not_tendsto_deriv_sinScaledSeq_zero :
    ¬ Filter.Tendsto (fun n : ℕ => deriv (sinScaledSeq n) 0) Filter.atTop
        (nhds ((0 : ℝ))) := by
  intro h
  have hball :
      ∀ᶠ n in Filter.atTop,
        deriv (sinScaledSeq n) 0 ∈ Metric.ball ((0 : ℝ)) 1 := by
    have hone_pos : (0 : ℝ) < 1 := by
      norm_num
    have hmem : Metric.ball ((0 : ℝ)) 1 ∈ nhds ((0 : ℝ)) := by
      simpa using (Metric.ball_mem_nhds ((0 : ℝ)) hone_pos)
    exact Filter.Tendsto.eventually_mem h hmem
  rcases Filter.eventually_atTop.1 hball with ⟨N, hN⟩
  have hnorm_ge : ∀ n : ℕ, 1 ≤ n → (1 : ℝ) ≤ ‖deriv (sinScaledSeq n) 0‖ := by
    intro n hn
    have hderiv0 : deriv (sinScaledSeq n) 0 = (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) := by
      simp [deriv_sinScaledSeq, mul_comm]
    have hnonneg : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) := by
      have h1 : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by
        exact (inv_nonneg).2 (Real.sqrt_nonneg _)
      have h2 : 0 ≤ (n : ℝ) := by
        exact_mod_cast (Nat.zero_le n)
      exact mul_nonneg h1 h2
    have hnpos_nat : 0 < n := by
      exact lt_of_lt_of_le (Nat.succ_pos 0) hn
    have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast hnpos_nat
    have hne : Real.sqrt (n : ℝ) ≠ 0 := by
      exact ne_of_gt (Real.sqrt_pos.2 hnpos)
    have hmul : (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) = Real.sqrt (n : ℝ) := by
      have hnnonneg : 0 ≤ (n : ℝ) := by
        exact_mod_cast (Nat.zero_le n)
      calc
        (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) =
            (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
              nth_rewrite 2 [← Real.mul_self_sqrt hnnonneg]
              rfl
        _ = ((Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
              ring
        _ = (1 : ℝ) * Real.sqrt (n : ℝ) := by
              simp [hne]
        _ = Real.sqrt (n : ℝ) := by simp
    have hnorm : ‖deriv (sinScaledSeq n) 0‖ = Real.sqrt (n : ℝ) := by
      calc
        ‖deriv (sinScaledSeq n) 0‖ = ‖(Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)‖ := by
          simpa [hderiv0]
        _ = (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ) := by
          simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        _ = Real.sqrt (n : ℝ) := hmul
    have hle : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have hle' : (1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hn
      have hle'' : Real.sqrt 1 ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hle'
      simpa [Real.sqrt_one] using hle''
    simpa [hnorm] using hle
  have hmemN :
      deriv (sinScaledSeq (max N 1)) 0 ∈ Metric.ball ((0 : ℝ)) 1 := by
    exact hN (max N 1) (le_max_left _ _)
  have hnot :
      deriv (sinScaledSeq (max N 1)) 0 ∉ Metric.ball ((0 : ℝ)) 1 := by
    intro hmem
    have hdist : dist (deriv (sinScaledSeq (max N 1)) 0) ((0 : ℝ)) < 1 := by
      simpa [Metric.mem_ball] using hmem
    have hge : (1 : ℝ) ≤ dist (deriv (sinScaledSeq (max N 1)) 0) ((0 : ℝ)) := by
      have hle :
          (1 : ℝ) ≤ ‖deriv (sinScaledSeq (max N 1)) 0‖ := by
        have hmax : 1 ≤ max N 1 := by
          exact le_max_right _ _
        exact hnorm_ge (max N 1) hmax
      have hdist_eq :
          dist (deriv (sinScaledSeq (max N 1)) 0) ((0 : ℝ)) =
            ‖deriv (sinScaledSeq (max N 1)) 0‖ := by
        rw [dist_eq_norm, sub_zero]
      calc
        (1 : ℝ) ≤ ‖deriv (sinScaledSeq (max N 1)) 0‖ := hle
        _ = dist (deriv (sinScaledSeq (max N 1)) 0) ((0 : ℝ)) := by
          symm
          exact hdist_eq
    exact (not_lt_of_ge hge) hdist
  exact hnot hmemN

/-- The scaled sine sequence converges uniformly on the real line to zero. -/
theorem tendstoUniformly_sinScaledSeq :
    TendstoUniformly sinScaledSeq (fun _ => (0 : ℝ)) Filter.atTop := by
  intro u hu
  rcases Metric.mem_uniformity_dist.1 hu with ⟨ε, hε, hεu⟩
  refine (eventually_inv_sqrt_natCast_lt hε).mono ?_
  intro n hn x
  apply hεu
  have hbound := norm_sinScaledSeq_le_inv_sqrt n x
  have hdist : dist (0 : ℝ) (sinScaledSeq n x) ≤ (Real.sqrt (n : ℝ))⁻¹ := by
    simpa [dist_eq_norm, norm_sub_rev] using hbound
  exact lt_of_le_of_lt hdist hn

/-- On `[0, 2π]`, the scaled sine sequence `n^{-1/2} sin(n x)` converges uniformly to
zero, but its derivatives converge neither pointwise nor uniformly to the derivative of zero.
The failure of pointwise convergence to that derivative occurs at zero. -/
theorem sinScaledSeq_uniformLimit_deriv_counterexample :
    TendstoUniformlyOn sinScaledSeq (fun _ : ℝ => (0 : ℝ)) Filter.atTop
        (Set.Icc (0 : ℝ) (2 * Real.pi)) ∧
      ¬ (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        Filter.Tendsto (fun n => deriv (sinScaledSeq n) x) Filter.atTop
          (nhds (deriv (fun _ : ℝ => (0 : ℝ)) x))) ∧
      ¬ TendstoUniformlyOn (fun n x => deriv (sinScaledSeq n) x)
        (fun x => deriv (fun _ : ℝ => (0 : ℝ)) x) Filter.atTop
        (Set.Icc (0 : ℝ) (2 * Real.pi)) := by
  have hx0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_pos.le⟩
  refine ⟨tendstoUniformly_sinScaledSeq.tendstoUniformlyOn, ?_, ?_⟩
  · intro h
    exact not_tendsto_deriv_sinScaledSeq_zero (by simpa only [deriv_const] using h 0 hx0)
  · intro h
    exact not_tendsto_deriv_sinScaledSeq_zero (by simpa only [deriv_const] using h.tendsto_at hx0)

/-- The sequence of functions `f_n(x) = sqrt(1/n^2 + x^2)` on `ℝ`. -/
noncomputable def sqrtShiftedSeq (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (1 / (n : ℝ) ^ 2 + x ^ 2)

/-- The zeroth shifted square-root function is absolute value. -/
lemma sqrtShiftedSeq_zero :
    sqrtShiftedSeq 0 = (abs : ℝ → ℝ) := by
  funext x
  simp [sqrtShiftedSeq, Real.sqrt_sq_eq_abs]

/-- Real absolute value fails to be differentiable on `[-1, 1]`. -/
private lemma UniformLimitExamples.not_differentiableOn_abs_Icc :
    ¬ DifferentiableOn ℝ (abs : ℝ → ℝ) (Set.Icc (-1 : ℝ) 1) := by
  intro h
  exact not_differentiableAt_abs_zero (h.differentiableAt (Icc_mem_nhds (by norm_num) (by norm_num)))

/-- The zeroth shifted square-root function fails to be differentiable on `[-1, 1]`. -/
private lemma UniformLimitExamples.not_differentiableOn_sqrtShiftedSeq_zero :
    ¬ DifferentiableOn ℝ (sqrtShiftedSeq 0) (Set.Icc (-1 : ℝ) 1) := by
  rw [sqrtShiftedSeq_zero]
  exact UniformLimitExamples.not_differentiableOn_abs_Icc

/-- The zeroth term rules out differentiability on `[-1, 1]` for the entire shifted square-root sequence. -/
private lemma UniformLimitExamples.not_forall_differentiableOn_sqrtShiftedSeq :
    ¬ (∀ n, DifferentiableOn ℝ (sqrtShiftedSeq n) (Set.Icc (-1 : ℝ) 1)) := by
  intro h
  exact UniformLimitExamples.not_differentiableOn_sqrtShiftedSeq_zero (h 0)

/-- The shifted square-root function approximates absolute value with error at most the reciprocal index. -/
lemma norm_sqrtShiftedSeq_sub_abs_le_inv (n : ℕ) (x : ℝ) :
    ‖sqrtShiftedSeq n x - |x|‖ ≤ (n : ℝ)⁻¹ := by
  have ha : 0 ≤ (1 / (n : ℝ) ^ 2) := by
    have hsq : 0 ≤ (n : ℝ) ^ 2 := by
      exact sq_nonneg (n : ℝ)
    exact (one_div_nonneg).2 hsq
  have hle_abs : |x| ≤ Real.sqrt (1 / (n : ℝ) ^ 2 + x ^ 2) := by
    have hle : x ^ 2 ≤ 1 / (n : ℝ) ^ 2 + x ^ 2 := by
      exact le_add_of_nonneg_left ha
    calc
      |x| = Real.sqrt (x ^ 2) := by
        symm
        exact Real.sqrt_sq_eq_abs x
      _ ≤ Real.sqrt (1 / (n : ℝ) ^ 2 + x ^ 2) := by
        exact Real.sqrt_le_sqrt hle
  have hnonneg : 0 ≤ Real.sqrt (1 / (n : ℝ) ^ 2 + x ^ 2) - |x| := by
    exact sub_nonneg.mpr hle_abs
  have hle_sqrt :
      Real.sqrt (1 / (n : ℝ) ^ 2 + x ^ 2) ≤ Real.sqrt (1 / (n : ℝ) ^ 2) + |x| := by
    have hpos : 0 ≤ Real.sqrt (1 / (n : ℝ) ^ 2) + |x| := by
      have h1 : 0 ≤ Real.sqrt (1 / (n : ℝ) ^ 2) := Real.sqrt_nonneg _
      have h2 : 0 ≤ |x| := abs_nonneg _
      linarith
    have hsq :
        1 / (n : ℝ) ^ 2 + x ^ 2 ≤ (Real.sqrt (1 / (n : ℝ) ^ 2) + |x|) ^ 2 := by
      have hnonneg_term : 0 ≤ 2 * Real.sqrt (1 / (n : ℝ) ^ 2) * |x| := by
        have h1 : 0 ≤ Real.sqrt (1 / (n : ℝ) ^ 2) := Real.sqrt_nonneg _
        have h2 : 0 ≤ |x| := abs_nonneg _
        nlinarith
      have hsq_expand :
          (Real.sqrt (1 / (n : ℝ) ^ 2) + |x|) ^ 2 =
            1 / (n : ℝ) ^ 2 + x ^ 2 + 2 * Real.sqrt (1 / (n : ℝ) ^ 2) * |x| := by
        calc
          (Real.sqrt (1 / (n : ℝ) ^ 2) + |x|) ^ 2 =
              (Real.sqrt (1 / (n : ℝ) ^ 2)) ^ 2 + |x| ^ 2 +
                2 * Real.sqrt (1 / (n : ℝ) ^ 2) * |x| := by
            ring
          _ = 1 / (n : ℝ) ^ 2 + x ^ 2 + 2 * Real.sqrt (1 / (n : ℝ) ^ 2) * |x| := by
            simp [sq_abs]
      calc
        1 / (n : ℝ) ^ 2 + x ^ 2 ≤
            1 / (n : ℝ) ^ 2 + x ^ 2 + 2 * Real.sqrt (1 / (n : ℝ) ^ 2) * |x| := by
          exact le_add_of_nonneg_right hnonneg_term
        _ = (Real.sqrt (1 / (n : ℝ) ^ 2) + |x|) ^ 2 := by
          symm
          exact hsq_expand
    exact (Real.sqrt_le_iff).2 ⟨hpos, hsq⟩
  have hsub :
      Real.sqrt (1 / (n : ℝ) ^ 2 + x ^ 2) - |x| ≤ Real.sqrt (1 / (n : ℝ) ^ 2) := by
    exact (sub_le_iff_le_add).2 hle_sqrt
  have hsqrt : Real.sqrt (1 / (n : ℝ) ^ 2) = (n : ℝ)⁻¹ := by
    have hpow' : 1 / (n : ℝ) ^ 2 = (1 / (n : ℝ)) ^ 2 := by
      symm
      simpa using (one_div_pow (n : ℝ) 2)
    have hnonneg_inv : 0 ≤ (1 / (n : ℝ)) := by
      have hnonneg : 0 ≤ (n : ℝ) := by
        exact_mod_cast (Nat.zero_le n)
      exact (one_div_nonneg).2 hnonneg
    calc
      Real.sqrt (1 / (n : ℝ) ^ 2) = Real.sqrt ((1 / (n : ℝ)) ^ 2) := by
        simp [hpow']
      _ = |1 / (n : ℝ)| := by
        exact Real.sqrt_sq_eq_abs (1 / (n : ℝ))
      _ = (1 / (n : ℝ)) := by
        simp
      _ = (n : ℝ)⁻¹ := by
        simp [one_div]
  calc
    ‖sqrtShiftedSeq n x - |x|‖ =
        abs (Real.sqrt (1 / (n : ℝ) ^ 2 + x ^ 2) - |x|) := by
      simp [sqrtShiftedSeq, Real.norm_eq_abs]
    _ = Real.sqrt (1 / (n : ℝ) ^ 2 + x ^ 2) - |x| := by
      exact abs_of_nonneg hnonneg
    _ ≤ Real.sqrt (1 / (n : ℝ) ^ 2) := hsub
    _ = (n : ℝ)⁻¹ := hsqrt

/-- The expression under the square root is nonzero at every positive natural index. -/
private lemma sqrtShiftedSeq_inner_ne_zero (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    (1 / (n : ℝ) ^ 2 + x ^ 2) ≠ 0 := by
  have hnpos_nat : 0 < n := by
    exact lt_of_lt_of_le (Nat.succ_pos 0) hn
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast hnpos_nat
  have hpowpos : 0 < (n : ℝ) ^ 2 := by
    have hpow : 0 < (n : ℝ) ^ (2 : ℕ) := pow_pos hnpos 2
    simpa using hpow
  have hpos : 0 < 1 / (n : ℝ) ^ 2 := by
    exact one_div_pos.mpr hpowpos
  have hxnonneg : 0 ≤ x ^ 2 := by
    exact sq_nonneg x
  have hsumpos : 0 < 1 / (n : ℝ) ^ 2 + x ^ 2 := by
    exact add_pos_of_pos_of_nonneg hpos hxnonneg
  exact ne_of_gt hsumpos

/-- Every positive-index shifted square-root function is differentiable at each real point. -/
lemma differentiableAt_sqrtShiftedSeq
    (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    DifferentiableAt ℝ (sqrtShiftedSeq n) x := by
  have hconst :
      DifferentiableAt ℝ (fun _ : ℝ => (1 / (n : ℝ) ^ 2)) x := by
    simpa using
      (differentiableAt_const :
        DifferentiableAt ℝ (fun _ : ℝ => (1 / (n : ℝ) ^ 2)) x)
  have hpow : DifferentiableAt ℝ (fun y : ℝ => y ^ 2) x := by
    simpa using (differentiableAt_pow (𝕜 := ℝ) (𝔸 := ℝ) 2 (x := x))
  have hinner :
      DifferentiableAt ℝ (fun y : ℝ => 1 / (n : ℝ) ^ 2 + y ^ 2) x := by
    simpa using hconst.add hpow
  have hne : (1 / (n : ℝ) ^ 2 + x ^ 2) ≠ 0 :=
    sqrtShiftedSeq_inner_ne_zero n hn x
  have hsqrt :
      DifferentiableAt ℝ (fun y : ℝ => Real.sqrt (1 / (n : ℝ) ^ 2 + y ^ 2)) x := by
    exact (DifferentiableAt.sqrt hinner hne)
  change DifferentiableAt ℝ (fun y : ℝ => Real.sqrt (1 / (n : ℝ) ^ 2 + y ^ 2)) x
  exact hsqrt

/-- Every positive-index shifted square-root function is differentiable on any set of real numbers. -/
theorem differentiableOn_sqrtShiftedSeq (n : ℕ) (hn : 1 ≤ n) {s : Set ℝ} :
    DifferentiableOn ℝ (sqrtShiftedSeq n) s := by
  intro x hx
  exact (differentiableAt_sqrtShiftedSeq n hn x).differentiableWithinAt

/-- The shifted square-root sequence converges uniformly on the real line to absolute value. -/
theorem tendstoUniformly_sqrtShiftedSeq :
    TendstoUniformly sqrtShiftedSeq (abs : ℝ → ℝ) Filter.atTop := by
  intro u hu
  rcases Metric.mem_uniformity_dist.1 hu with ⟨ε, hε, hεu⟩
  have hevent : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ)⁻¹ < ε :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
  refine hevent.mono ?_
  intro n hn x
  apply hεu
  have hbound := norm_sqrtShiftedSeq_sub_abs_le_inv n x
  have hdist : dist |x| (sqrtShiftedSeq n x) ≤ (n : ℝ)⁻¹ := by
    simpa [dist_eq_norm, norm_sub_rev] using hbound
  exact lt_of_le_of_lt hdist hn

/-- On `[-1, 1]`, the sequence `sqrt(1/n^2 + x^2)` converges uniformly to absolute value.
Every term with `1 ≤ n` is differentiable on the interval, while the limit is
not differentiable at zero. Thus a uniform limit of differentiable functions can fail
to be differentiable. -/
theorem sqrtShiftedSeq_uniformLimit_nondifferentiable_limit :
    TendstoUniformlyOn sqrtShiftedSeq (abs : ℝ → ℝ) Filter.atTop (Set.Icc (-1 : ℝ) 1) ∧
      (∀ n, 1 ≤ n → DifferentiableOn ℝ (sqrtShiftedSeq n) (Set.Icc (-1 : ℝ) 1)) ∧
        ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
  ⟨tendstoUniformly_sqrtShiftedSeq.tendstoUniformlyOn,
    fun n hn => differentiableOn_sqrtShiftedSeq n hn,
    not_differentiableAt_abs_zero⟩
