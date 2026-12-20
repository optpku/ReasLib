/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import ReasLib.Analysis.SpecificLimits.FunctionSequences
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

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

section

open Filter
open scoped Topology BigOperators

noncomputable section

namespace Real

/-- The sine sequence has frequency `n + 1` and amplitude `1 / (n + 1)` at stage `n`. -/
def sineDivSuccSeq (n : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((Nat.succ n : ℝ) * x) / (Nat.succ n : ℝ)

/-- The sine sequence has absolute value at most the reciprocal of its positive frequency. -/
lemma abs_sineDivSuccSeq_le (n : ℕ) (x : ℝ) :
    |sineDivSuccSeq n x| ≤ 1 / (Nat.succ n : ℝ) := by
  have hnpos : 0 < (Nat.succ n : ℝ) := by
    exact_mod_cast (Nat.succ_pos n)
  have hsinle :
      |Real.sin ((Nat.succ n : ℝ) * x)| ≤ (1 : ℝ) := by
    simpa using (Real.abs_sin_le_one ((Nat.succ n : ℝ) * x))
  have hinv_nonneg : 0 ≤ (Nat.succ n : ℝ)⁻¹ := by
    exact inv_nonneg.mpr (le_of_lt hnpos)
  have hmul :
      |Real.sin ((Nat.succ n : ℝ) * x)| * (Nat.succ n : ℝ)⁻¹ ≤
        (1 : ℝ) * (Nat.succ n : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right hsinle hinv_nonneg
  have hdiv :
      |Real.sin ((Nat.succ n : ℝ) * x)| / (Nat.succ n : ℝ) ≤
        1 / (Nat.succ n : ℝ) := by
    simpa [div_eq_mul_inv] using hmul
  calc
    |sineDivSuccSeq n x|
        = |Real.sin ((Nat.succ n : ℝ) * x) / (Nat.succ n : ℝ)| := by
          simp [sineDivSuccSeq]
    _ = |Real.sin ((Nat.succ n : ℝ) * x)| / (Nat.succ n : ℝ) := by
          have hnonneg : 0 ≤ (Nat.succ n : ℝ) := le_of_lt hnpos
          rw [abs_div, abs_of_nonneg hnonneg]
    _ ≤ 1 / (Nat.succ n : ℝ) := hdiv

/-- The sine sequence converges uniformly to zero on the real line. -/
lemma tendstoUniformly_sineDivSuccSeq_zero :
    TendstoUniformly (fun n : ℕ => fun x : ℝ => sineDivSuccSeq n x)
      (fun _ : ℝ => 0) atTop := by
  refine (Metric.tendstoUniformly_iff).2 ?_
  intro ε hε
  rcases (exists_nat_one_div_lt (K := ℝ) hε) with ⟨N, hN⟩
  refine (eventually_atTop.2 ?_)
  refine ⟨N, ?_⟩
  intro n hn x
  have hbound : |sineDivSuccSeq n x| ≤ 1 / (Nat.succ n : ℝ) :=
    abs_sineDivSuccSeq_le n x
  have hmono : 1 / (Nat.succ n : ℝ) ≤ 1 / (Nat.succ N : ℝ) := by
    have hle : (Nat.succ N : ℝ) ≤ (Nat.succ n : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ hn)
    have hNpos : 0 < (Nat.succ N : ℝ) := by
      exact_mod_cast (Nat.succ_pos N)
    exact one_div_le_one_div_of_le hNpos hle
  have hbound' :
      |sineDivSuccSeq n x| ≤ 1 / (Nat.succ N : ℝ) :=
    le_trans hbound hmono
  have hlt : |sineDivSuccSeq n x| < ε :=
    lt_of_le_of_lt hbound' (by simpa using hN)
  simpa [Real.dist_eq] using hlt

/-- The derivative of each reciprocal-amplitude sine is the cosine with the same frequency. -/
lemma deriv_sineDivSuccSeq (n : ℕ) (x : ℝ) :
    deriv (fun y : ℝ => sineDivSuccSeq n y) x =
      Real.cos ((Nat.succ n : ℝ) * x) := by
  have h_inner :
      HasDerivAt (fun y : ℝ => (Nat.succ n : ℝ) * y) (Nat.succ n : ℝ) x := by
    simpa using (hasDerivAt_const_mul (x := x) (c := (Nat.succ n : ℝ)))
  have h_sin :
      HasDerivAt (fun y : ℝ => Real.sin ((Nat.succ n : ℝ) * y))
        (Real.cos ((Nat.succ n : ℝ) * x) * (Nat.succ n : ℝ)) x := by
    exact (Real.hasDerivAt_sin ((Nat.succ n : ℝ) * x)).comp x h_inner
  have h_mul :
      HasDerivAt
        (fun y : ℝ => Real.sin ((Nat.succ n : ℝ) * y) * (Nat.succ n : ℝ)⁻¹)
        ((Real.cos ((Nat.succ n : ℝ) * x) * (Nat.succ n : ℝ)) *
          (Nat.succ n : ℝ)⁻¹) x := by
    simpa using h_sin.mul_const (Nat.succ n : ℝ)⁻¹
  have hne : (Nat.succ n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero n)
  calc
    deriv (fun y : ℝ => sineDivSuccSeq n y) x
        = deriv (fun y : ℝ =>
            Real.sin ((Nat.succ n : ℝ) * y) * (Nat.succ n : ℝ)⁻¹) x := by
          simp [sineDivSuccSeq, div_eq_mul_inv]
    _ = (Real.cos ((Nat.succ n : ℝ) * x) * (Nat.succ n : ℝ)) *
          (Nat.succ n : ℝ)⁻¹ := h_mul.deriv
    _ = Real.cos ((Nat.succ n : ℝ) * x) := by
          simpa [mul_assoc] using
            (mul_inv_cancel_right₀ hne (Real.cos ((Nat.succ n : ℝ) * x)))

/-- The cosine derivatives at π alternate between −1 and 1, so they have no real limit. -/
lemma not_exists_tendsto_deriv_sineDivSuccSeq_pi :
    ¬ ∃ l : ℝ, Tendsto (fun n : ℕ => deriv (sineDivSuccSeq n) π) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have he : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by simpa only [id_eq] using (show n ≤ 2 * n by omega))
      tendsto_id
  have ho : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simpa only [id_eq] using (show n ≤ 2 * n + 1 by omega))
      tendsto_id
  have hv (n : ℕ) : deriv (sineDivSuccSeq n) π = (-1 : ℝ) ^ (n + 1) := by
    rw [deriv_sineDivSuccSeq]
    exact cos_nat_mul_pi (n + 1)
  have h_even : Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (𝓝 l) := by
    refine (hl.comp he).congr fun n => ?_
    change deriv (sineDivSuccSeq (2 * n)) π = -1
    rw [hv, pow_add, pow_mul]
    simp
  have h_odd : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 l) := by
    refine (hl.comp ho).congr fun n => ?_
    change deriv (sineDivSuccSeq (2 * n + 1)) π = 1
    rw [hv, show 2 * n + 1 + 1 = 2 * (n + 1) by omega, pow_mul]
    simp
  have hn : (-1 : ℝ) = l := tendsto_const_nhds_iff.mp h_even
  have hp : (1 : ℝ) = l := tendsto_const_nhds_iff.mp h_odd
  linarith

/-- The derivatives of the reciprocal-amplitude sines at π do not converge to zero. -/
lemma not_tendsto_deriv_sineDivSuccSeq_pi_zero :
    ¬ Tendsto (fun n : ℕ => deriv (fun y : ℝ => sineDivSuccSeq n y) Real.pi)
      atTop (𝓝 0) := by
  exact fun h => not_exists_tendsto_deriv_sineDivSuccSeq_pi ⟨0, h⟩

/-- The derivatives of the reciprocal-amplitude sines at zero converge to one. -/
lemma tendsto_deriv_sineDivSuccSeq_zero_one :
    Tendsto (fun n : ℕ => deriv (fun y : ℝ => sineDivSuccSeq n y) 0) atTop (𝓝 1) := by
  have h_eq : ∀ n : ℕ, deriv (fun y : ℝ => sineDivSuccSeq n y) 0 = (1 : ℝ) := by
    intro n
    calc
      deriv (fun y : ℝ => sineDivSuccSeq n y) 0
          = Real.cos ((Nat.succ n : ℝ) * 0) := deriv_sineDivSuccSeq n 0
      _ = (1 : ℝ) := by simp
  refine (tendsto_congr h_eq).2 ?_
  simp

/-- The quadratic reciprocal sequence has terms `1 / (1 + (n + 1) * x ^ 2)`. -/
def quadraticReciprocalSeq (n : ℕ) (x : ℝ) : ℝ :=
  1 / (1 + (Nat.succ n : ℝ) * x ^ 2)

/-- At every nonzero real point the quadratic reciprocals converge to zero. -/
lemma tendsto_quadraticReciprocalSeq_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => quadraticReciprocalSeq n x) atTop (𝓝 0) := by
  have hx2pos : 0 < x ^ 2 := by
    simpa using (sq_pos_of_ne_zero (a := x) hx)
  have h_div :
      Tendsto (fun n : ℕ => (1 : ℝ) / (Nat.succ n : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h_mul :
      Tendsto (fun n : ℕ => (1 / x ^ 2) * (1 / (Nat.succ n : ℝ))) atTop (𝓝 (0 : ℝ)) := by
    have hconst : Tendsto (fun _ : ℕ => (1 / x ^ 2)) atTop (𝓝 (1 / x ^ 2)) :=
      tendsto_const_nhds
    have h := hconst.mul h_div
    simpa using h
  have hnonneg : ∀ n, 0 ≤ quadraticReciprocalSeq n x := by
    intro n
    have hx2nonneg : 0 ≤ x ^ 2 := by
      exact sq_nonneg x
    have hpos_n : 0 ≤ (Nat.succ n : ℝ) := by
      exact_mod_cast (Nat.succ_pos n).le
    have hnonneg' : 0 ≤ 1 + (Nat.succ n : ℝ) * x ^ 2 := by
      have hmul : 0 ≤ (Nat.succ n : ℝ) * x ^ 2 := by
        exact mul_nonneg hpos_n hx2nonneg
      linarith
    simpa [quadraticReciprocalSeq] using (one_div_nonneg.mpr hnonneg')
  have hle : ∀ n, quadraticReciprocalSeq n x ≤ (1 / x ^ 2) * (1 / (Nat.succ n : ℝ)) := by
    intro n
    have hx2pos' : 0 < x ^ 2 := hx2pos
    have hpos_n : 0 < (Nat.succ n : ℝ) := by
      exact_mod_cast (Nat.succ_pos n)
    have hpos_mul : 0 < (Nat.succ n : ℝ) * x ^ 2 := by
      exact mul_pos hpos_n hx2pos'
    have hle' :
        (Nat.succ n : ℝ) * x ^ 2 ≤ 1 + (Nat.succ n : ℝ) * x ^ 2 := by linarith
    have hdiv_le :
        1 / (1 + (Nat.succ n : ℝ) * x ^ 2) ≤ 1 / ((Nat.succ n : ℝ) * x ^ 2) :=
      one_div_le_one_div_of_le hpos_mul hle'
    have hrewrite :
        1 / ((Nat.succ n : ℝ) * x ^ 2) =
          (1 / (Nat.succ n : ℝ)) * (1 / x ^ 2) := by
      symm
      simpa using (one_div_mul_one_div (a := (Nat.succ n : ℝ)) (b := x ^ 2))
    calc
      quadraticReciprocalSeq n x
          = 1 / (1 + (Nat.succ n : ℝ) * x ^ 2) := by rfl
      _ ≤ 1 / ((Nat.succ n : ℝ) * x ^ 2) := hdiv_le
      _ = (1 / (Nat.succ n : ℝ)) * (1 / x ^ 2) := hrewrite
      _ = (1 / x ^ 2) * (1 / (Nat.succ n : ℝ)) := by
          simp [mul_comm]
  have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 h_mul ?_ ?_
  · intro n
    exact hnonneg n
  · intro n
    exact hle n

/-- At zero the quadratic reciprocals converge to one. -/
lemma tendsto_quadraticReciprocalSeq_zero :
    Tendsto (fun n : ℕ => quadraticReciprocalSeq n 0) atTop (𝓝 1) := by
  have h_eq : ∀ n : ℕ, quadraticReciprocalSeq n 0 = (1 : ℝ) := by
    intro n
    simp [quadraticReciprocalSeq]
  refine (tendsto_congr h_eq).2 ?_
  simp

/-- The derivative of each quadratic reciprocal is `-2 * (n + 1) * x / (1 + (n + 1) * x ^ 2)^2`. -/
lemma deriv_quadraticReciprocalSeq (n : ℕ) (x : ℝ) :
    deriv (fun y : ℝ => quadraticReciprocalSeq n y) x =
      (-2 * (Nat.succ n : ℝ) * x) / (1 + (Nat.succ n : ℝ) * x ^ 2) ^ 2 := by
  have h_pow :
      HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow (n := 2) (x := x))
  have h_mul :
      HasDerivAt (fun y : ℝ => (Nat.succ n : ℝ) * y ^ 2)
        ((Nat.succ n : ℝ) * (2 * x)) x := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using h_pow.const_mul (Nat.succ n : ℝ)
  have h_add :
      HasDerivAt (fun y : ℝ => 1 + (Nat.succ n : ℝ) * y ^ 2)
        ((Nat.succ n : ℝ) * (2 * x)) x := by
    simpa using h_mul.const_add (1 : ℝ)
  have hne : (1 + (Nat.succ n : ℝ) * x ^ 2) ≠ 0 := by
    have hx2nonneg : 0 ≤ x ^ 2 := by exact sq_nonneg x
    have hpos_n : 0 ≤ (Nat.succ n : ℝ) := by
      exact_mod_cast (Nat.succ_pos n).le
    have hpos : 0 < 1 + (Nat.succ n : ℝ) * x ^ 2 := by
      have hmul : 0 ≤ (Nat.succ n : ℝ) * x ^ 2 := by
        exact mul_nonneg hpos_n hx2nonneg
      linarith
    exact ne_of_gt hpos
  have h_inv :
      HasDerivAt (fun y : ℝ => (1 + (Nat.succ n : ℝ) * y ^ 2)⁻¹)
        (-((Nat.succ n : ℝ) * (2 * x)) / (1 + (Nat.succ n : ℝ) * x ^ 2) ^ 2) x := by
    simpa using (h_add.fun_inv hne)
  calc
    deriv (fun y : ℝ => quadraticReciprocalSeq n y) x
        = deriv (fun y : ℝ => (1 + (Nat.succ n : ℝ) * y ^ 2)⁻¹) x := by
          simp [quadraticReciprocalSeq, one_div]
    _ = -((Nat.succ n : ℝ) * (2 * x)) / (1 + (Nat.succ n : ℝ) * x ^ 2) ^ 2 := h_inv.deriv
    _ = (-2 * (Nat.succ n : ℝ) * x) / (1 + (Nat.succ n : ℝ) * x ^ 2) ^ 2 := by
          have hnum : -((↑n + 1 : ℝ) * (2 * x)) = -(2 * (↑n + 1 : ℝ) * x) := by
            ring
          simp [hnum]

/-- The derivatives of the quadratic reciprocals converge pointwise to zero on the real line. -/
lemma tendsto_deriv_quadraticReciprocalSeq_zero (x : ℝ) :
    Tendsto (fun n : ℕ => deriv (fun y : ℝ => quadraticReciprocalSeq n y) x) atTop (𝓝 0) := by
  by_cases hx : x = 0
  · subst hx
    have h_eq : ∀ n, deriv (fun y : ℝ => quadraticReciprocalSeq n y) 0 = 0 := by
      intro n
      simp [deriv_quadraticReciprocalSeq]
    refine (tendsto_congr h_eq).2 ?_
    simp
  · have hx2pos : 0 < x ^ 2 := by
      simpa using (sq_pos_of_ne_zero (a := x) hx)
    set C : ℝ := (2 * |x|) / (x ^ 2) ^ 2
    have h_div :
        Tendsto (fun n : ℕ => (1 : ℝ) / (Nat.succ n : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hC :
        Tendsto (fun n : ℕ => C * (1 / (Nat.succ n : ℝ))) atTop (𝓝 (0 : ℝ)) := by
      have hconst : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
      have h := hconst.mul h_div
      simpa using h
    have hbound :
        ∀ n, dist (deriv (fun y : ℝ => quadraticReciprocalSeq n y) x) 0
          ≤ C * (1 / (Nat.succ n : ℝ)) := by
      intro n
      have hA_pos : 0 < (Nat.succ n : ℝ) := by
        exact_mod_cast (Nat.succ_pos n)
      have hA_nonneg : 0 ≤ (Nat.succ n : ℝ) := le_of_lt hA_pos
      have hpos_den : 0 < (1 + (Nat.succ n : ℝ) * x ^ 2) := by
        have hmul : 0 ≤ (Nat.succ n : ℝ) * x ^ 2 := by
          exact mul_nonneg hA_nonneg (sq_nonneg x)
        linarith
      have hpos_den_sq : 0 < (1 + (Nat.succ n : ℝ) * x ^ 2) ^ 2 := by
        exact pow_pos hpos_den 2
      have habs_num :
          |(-2 * (Nat.succ n : ℝ) * x)| = 2 * (Nat.succ n : ℝ) * |x| := by
        calc
          |(-2 * (Nat.succ n : ℝ) * x)| = |(-2)| * |(Nat.succ n : ℝ)| * |x| := by
            simp [abs_mul, mul_assoc]
          _ = 2 * (Nat.succ n : ℝ) * |x| := by
            have h1 : |(-2 : ℝ)| = (2 : ℝ) := by simp
            have h2 : |(Nat.succ n : ℝ)| = (Nat.succ n : ℝ) := by
              exact abs_of_nonneg hA_nonneg
            rw [h1, h2]
      have hdist :
          dist (deriv (fun y : ℝ => quadraticReciprocalSeq n y) x) 0
            = (2 * (Nat.succ n : ℝ) * |x|) /
              (1 + (Nat.succ n : ℝ) * x ^ 2) ^ 2 := by
        calc
          dist (deriv (fun y : ℝ => quadraticReciprocalSeq n y) x) 0
              = |deriv (fun y : ℝ => quadraticReciprocalSeq n y) x| := by
                  simp
          _ = |(-2 * (Nat.succ n : ℝ) * x) /
              (1 + (Nat.succ n : ℝ) * x ^ 2) ^ 2| := by
                  simp [deriv_quadraticReciprocalSeq]
          _ = |(-2 * (Nat.succ n : ℝ) * x)| /
              (1 + (Nat.succ n : ℝ) * x ^ 2) ^ 2 := by
                  simp [abs_div]
          _ = (2 * (Nat.succ n : ℝ) * |x|) /
              (1 + (Nat.succ n : ℝ) * x ^ 2) ^ 2 := by
                  rw [habs_num]
      have hle_sq :
          ((Nat.succ n : ℝ) * x ^ 2) ^ 2 ≤
            (1 + (Nat.succ n : ℝ) * x ^ 2) ^ 2 := by
        have hle :
            (Nat.succ n : ℝ) * x ^ 2 ≤
              1 + (Nat.succ n : ℝ) * x ^ 2 := by linarith
        have hnonneg : 0 ≤ (Nat.succ n : ℝ) * x ^ 2 := by
          exact mul_nonneg hA_nonneg (sq_nonneg x)
        have h := mul_le_mul hle hle hnonneg (by linarith)
        simpa [pow_two] using h
      have hnum_nonneg : 0 ≤ 2 * (Nat.succ n : ℝ) * |x| := by
        have hxabs : 0 ≤ |x| := abs_nonneg x
        nlinarith [hA_nonneg, hxabs]
      have hpos_sq : 0 < ((Nat.succ n : ℝ) * x ^ 2) ^ 2 := by
        have hpos_mul : 0 < (Nat.succ n : ℝ) * x ^ 2 := by
          exact mul_pos hA_pos hx2pos
        exact pow_pos hpos_mul 2
      have hdiv_le :
          (2 * (Nat.succ n : ℝ) * |x|) /
              (1 + (Nat.succ n : ℝ) * x ^ 2) ^ 2
            ≤ (2 * (Nat.succ n : ℝ) * |x|) /
              ((Nat.succ n : ℝ) * x ^ 2) ^ 2 := by
        exact div_le_div_of_nonneg_left hnum_nonneg hpos_sq hle_sq
      have hrewrite :
          (2 * (Nat.succ n : ℝ) * |x|) /
              ((Nat.succ n : ℝ) * x ^ 2) ^ 2
            = C * (1 / (Nat.succ n : ℝ)) := by
        have hA_ne : (Nat.succ n : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.succ_ne_zero n)
        have hx2_ne : x ^ 2 ≠ 0 := by
          exact pow_ne_zero 2 hx
        simp [C]
        field_simp [hA_ne, hx2_ne, pow_two, mul_comm, mul_left_comm, mul_assoc]
      calc
        dist (deriv (fun y : ℝ => quadraticReciprocalSeq n y) x) 0
            = (2 * (Nat.succ n : ℝ) * |x|) /
              (1 + (Nat.succ n : ℝ) * x ^ 2) ^ 2 := hdist
        _ ≤ (2 * (Nat.succ n : ℝ) * |x|) /
              ((Nat.succ n : ℝ) * x ^ 2) ^ 2 := hdiv_le
        _ = C * (1 / (Nat.succ n : ℝ)) := hrewrite
    have hdist :
        Tendsto (fun n : ℕ => dist (deriv (fun y : ℝ => quadraticReciprocalSeq n y) x) 0)
          atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero ?_ ?_ hC
      · intro n; exact dist_nonneg
      · intro n; exact hbound n
    exact (tendsto_iff_dist_tendsto_zero).2 hdist

/-- The quadratic reciprocal derivatives fail to converge uniformly to zero on
every nondegenerate closed interval containing zero. -/
lemma not_tendstoUniformlyOn_deriv_quadraticReciprocalSeq_Icc {a b : ℝ}
    (hab : a < b) (hzero : (0 : ℝ) ∈ Set.Icc a b) :
    ¬ TendstoUniformlyOn (fun n x => deriv (quadraticReciprocalSeq n) x)
      (fun _ : ℝ => 0) atTop (Set.Icc a b) := by
  intro hu
  let t (n : ℕ) : ℝ := 1 / (Nat.succ n : ℝ)
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have hlim : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlarge (n : ℕ) (x : ℝ) (hx : |x| = t n) :
      (1 / 2 : ℝ) ≤ |deriv (quadraticReciprocalSeq n) x| := by
    have hn : (1 : ℝ) ≤ (Nat.succ n : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hp : (0 : ℝ) < (Nat.succ n : ℝ) := by positivity
    have hx2 : x ^ 2 = t n ^ 2 := by rw [← hx, sq_abs]
    have hprod : (Nat.succ n : ℝ) * t n = 1 := by
      dsimp [t]
      field_simp
    have ht1 : t n ≤ 1 := by
      dsimp [t]
      exact (div_le_one hp).2 hn
    have hd : (Nat.succ n : ℝ) * x ^ 2 = t n := by
      rw [hx2, pow_two, ← mul_assoc, hprod, one_mul]
    rw [deriv_quadraticReciprocalSeq, abs_div, hd, abs_of_pos (by positivity : 0 < (1 + t n)^2)]
    rw [abs_mul, abs_mul, abs_of_nonneg hp.le, hx, mul_assoc, hprod]
    norm_num
    exact (le_div_iff₀ (by positivity : 0 < (1 + t n)^2)).2 (by nlinarith [ht n])
  let x (n : ℕ) := if 0 < b then t n else -t n
  have hmem : ∀ᶠ n in atTop, x n ∈ Set.Icc a b := by
    by_cases hb : 0 < b
    · filter_upwards [hlim.eventually_lt_const hb] with n hn
      simp only [x, ite_eq_left hb, Set.mem_Icc]
      exact ⟨hzero.1.trans (ht n).le, hn.le⟩
    · have ha : a < 0 := hab.trans_le (le_of_not_gt hb)
      filter_upwards [hlim.eventually_lt_const (neg_pos.mpr ha)] with n hn
      simp only [x, ite_eq_right hb, Set.mem_Icc]
      exact ⟨by linarith, (neg_nonpos.mpr (ht n).le).trans hzero.2⟩
  obtain ⟨n, hn, hm⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu (1 / 2)
    (by norm_num)).and hmem).exists
  have hdist : |deriv (quadraticReciprocalSeq n) (x n)| < (1 / 2 : ℝ) := by
    simpa [Real.dist_eq, abs_sub_comm] using hn (x n) hm
  exact (not_lt_of_ge (hlarge n (x n) (by
    dsimp [x]
    split <;> simp [abs_of_pos (ht n)]))) hdist

/-- The derivatives of the quadratic reciprocals fail to converge uniformly to zero on any interval straddling zero. -/
lemma not_exists_tendstoUniformlyOn_deriv_quadraticReciprocalSeq :
    ¬ ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
        TendstoUniformlyOn (fun n : ℕ => fun x : ℝ => deriv (fun y : ℝ => quadraticReciprocalSeq n y) x)
          (fun _ : ℝ => 0) atTop (Set.Icc a b) := by
  rintro ⟨a, b, ha, hb, hu⟩
  exact not_tendstoUniformlyOn_deriv_quadraticReciprocalSeq_Icc
    (ha.trans hb) ⟨ha.le, hb.le⟩ hu

/-- The spike at zero is not differentiable at zero. -/
theorem not_differentiableAt_zeroSpike :
    ¬ DifferentiableAt ℝ zeroSpike 0 := by
  intro hdiff
  exact not_continuousAt_zeroSpike hdiff.continuousAt

end Real

end

end
