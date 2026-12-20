/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.VFISTA
public import ReasLib.Optimization.Algorithms.ProximalGradient.StrongConvexDescent

/-!
# Geometric convergence of V-FISTA

For a strongly convex smooth term with modulus `σ` and smoothness modulus `L_f`,
V-FISTA uses the condition number `κ = L_f / σ`. The analysis interpolates between
the current iterate and an optimizer and uses quadratic completion to bound the
next Lyapunov energy, the sum of the objective gap and a squared residual term.

For finite initial objective value, the energy contracts by `1 - 1 / √κ`.
The extended-real objective gap is bounded by the corresponding geometric factor
times the initial gap plus `σ / 2` times the initial squared distance to the optimizer.
When `κ = 1` on a nontrivial space, every positive-index iterate attains the optimal value.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

public section

noncomputable section

universe u

open PosReal
open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

variable {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ}
variable {Lf σ : PosReal}
variable {x0 xStar : E}

variable (hproblem : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))

/-- Global smoothness with modulus `Lf` gives B2 upper-model acceptance at each V-FISTA extrapolated point. -/
lemma vfista_upper_model_accepts
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (k : ℕ) :
    proximal_gradient_backtracking_B2_accepts
      f.toEReal g Lf
      (interior_effective_domain_point_of_real f (vfista_y f g x0 Lf σ k)) := by
  -- Specialize the global smoothness acceptance lemma to the V-FISTA extrapolated point.
  simpa using
    smooth_upper_model_accepts_at_real_point hfast (vfista_y f g x0 Lf σ k)

/-- Every V-FISTA objective gap is nonnegative by the greatest lower bound of the objective range. -/
lemma vfista_objective_gap_nonneg
    (n : ℕ) :
    0 ≤ (f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) n) - (FOpt : EReal) := by
  have hlower : (FOpt : EReal) ≤ (f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
    ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) n) :=
    hproblem.optimal_value_isGLB.1 ⟨(@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) n, rfl⟩
  -- Convert the optimal-value lower bound into nonnegativity of the shifted objective gap.
  exact (EReal.sub_nonneg (Or.inr (by simp)) (Or.inr (by simp))).2 hlower

/-- In a nontrivial space, strong convexity and smoothness make `1 / √(Lf / σ)` a convex-combination weight. -/
lemma vfista_one_div_t_mem_Icc
    [Nontrivial E]
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f) :
    (1 / (Real.sqrt (condition_number (toNNReal Lf) σ)) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hσ_le_Lf :
      (σ : ℝ) ≤ (Lf : ℝ) :=
    smoothness_modulus_dominates_strong_convexity_modulus hproblem hstrong
  have hκ_nonneg : 0 ≤ (condition_number (toNNReal Lf) σ) :=
    condition_number_nonneg (toNNReal Lf) σ
  have ht_sq : (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) = (Lf : ℝ) / (σ : ℝ) := by
    calc
      (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) = (condition_number (toNNReal Lf) σ) := by
        simpa [pow_two] using (Real.sq_sqrt hκ_nonneg)
      _ = (Lf : ℝ) / (σ : ℝ) := by
        simp [condition_number_eq, PosReal.coe_toNNReal]
  have ht_ge_one : (1 : ℝ) ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) := by
    have hσ_ne : (σ : ℝ) ≠ 0 := (PosReal.coe_pos σ).ne'
    have hfrac_ge_one : (1 : ℝ) ≤ (Lf : ℝ) / (σ : ℝ) := by
      field_simp [hσ_ne]
      nlinarith
    have hκ_ge_one : (1 : ℝ) ≤ (condition_number (toNNReal Lf) σ) := by
      rw [condition_number_eq, PosReal.coe_toNNReal]
      exact hfrac_ge_one
    change (1 : ℝ) ≤ Real.sqrt (condition_number (toNNReal Lf) σ)
    exact Real.one_le_sqrt.mpr hκ_ge_one
  have ht_pos : 0 < (Real.sqrt (condition_number (toNNReal Lf) σ)) := lt_of_lt_of_le zero_lt_one ht_ge_one
  refine ⟨one_div_nonneg.mpr (le_of_lt ht_pos), ?_⟩
  -- The upper bound is the reciprocal form of `1 ≤ t`.
  have hrecip : 1 / (Real.sqrt (condition_number (toNNReal Lf) σ)) ≤ 1 / (1 : ℝ) :=
    one_div_le_one_div_of_le zero_lt_one ht_ge_one
  simpa using hrecip

omit [ProperSpace E] in
/-- The squared-norm expansion bounds `(t + 1) ‖t • d + a‖²` by
`t ‖a + (t + 1) • d‖² + ‖a‖²`, with nonnegative remainder `t (t + 1) ‖d‖²`. -/
lemma vfista_completion_norm_identity
    (a d : E) :
    (((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1 : ℝ) * ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • d + a‖ ^ (2 : ℕ)) ≤
      (Real.sqrt (condition_number (toNNReal Lf) σ)) * ‖a + ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) • d‖ ^ (2 : ℕ) + ‖a‖ ^ (2 : ℕ) := by
  have ht_nonneg : 0 ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) := Real.sqrt_nonneg (condition_number (toNNReal Lf) σ)
  have ht_add_nonneg : 0 ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) + 1 := by
    linarith
  have hleft :
      ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • d + a‖ ^ (2 : ℕ) =
        (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) + 2 * (Real.sqrt (condition_number (toNNReal Lf) σ)) * inner ℝ a d + ‖a‖ ^ (2 : ℕ) := by
    calc
      ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • d + a‖ ^ (2 : ℕ) =
          ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • d‖ ^ (2 : ℕ) + 2 * inner ℝ ((Real.sqrt (condition_number (toNNReal Lf) σ)) • d) a + ‖a‖ ^ (2 : ℕ) := by
        simpa using norm_add_sq_real ((Real.sqrt (condition_number (toNNReal Lf) σ)) • d) a
      _ = ‖(Real.sqrt (condition_number (toNNReal Lf) σ))‖ ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) + 2 * ((Real.sqrt (condition_number (toNNReal Lf) σ)) * inner ℝ a d) + ‖a‖ ^ (2 : ℕ) := by
        rw [norm_smul, real_inner_smul_left, real_inner_comm]
        ring_nf
      _ = (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) + 2 * (Real.sqrt (condition_number (toNNReal Lf) σ)) * inner ℝ a d + ‖a‖ ^ (2 : ℕ) := by
        simp [mul_assoc]
  have hright :
      ‖a + ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) • d‖ ^ (2 : ℕ) =
        ‖a‖ ^ (2 : ℕ) + 2 * ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) * inner ℝ a d +
          ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
    calc
      ‖a + ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) • d‖ ^ (2 : ℕ) =
          ‖a‖ ^ (2 : ℕ) + 2 * inner ℝ a (((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) • d) + ‖((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) • d‖ ^ (2 : ℕ) := by
        simpa using norm_add_sq_real a (((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) • d)
      _ = ‖a‖ ^ (2 : ℕ) + 2 * (((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) * inner ℝ a d) +
          ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) + 1‖ ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
        rw [real_inner_smul_right, norm_smul]
        ring_nf
      _ = ‖a‖ ^ (2 : ℕ) + 2 * ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) * inner ℝ a d +
          ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) := by
        simp [mul_assoc]
  let nd : ℝ := ‖d‖ ^ (2 : ℕ)
  let na : ℝ := ‖a‖ ^ (2 : ℕ)
  let iad : ℝ := inner ℝ a d
  have hdrop : 0 ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) * nd := by
    positivity
  -- Expand both squared norms and drop the nonnegative remainder `t (t + 1) ‖d‖²`.
  rw [hleft, hright]
  change ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * nd + 2 * (Real.sqrt (condition_number (toNNReal Lf) σ)) * iad + na) ≤
    (Real.sqrt (condition_number (toNNReal Lf) σ)) * (na + 2 * ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) * iad + ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) ^ (2 : ℕ) * nd) + na
  nlinarith

/-- The weighted quadratic completion bounds the pre-step squared norm by the completed
squared norm and the squared distance term with their curvature coefficients. -/
lemma vfista_quadratic_completion_core
    [Nontrivial E]
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (a d : E) :
    (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • d + a‖ ^ (2 : ℕ) ≤
      (((Lf : ℝ) - (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ))) / 2) * ‖a + ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) • d‖ ^ (2 : ℕ) +
        (((σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1)) / 2) * ‖a‖ ^ (2 : ℕ) := by
  have hκ_nonneg : 0 ≤ (condition_number (toNNReal Lf) σ) :=
    condition_number_nonneg (toNNReal Lf) σ
  have ht_sq : (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) = (Lf : ℝ) / (σ : ℝ) := by
    calc
      (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) = (condition_number (toNNReal Lf) σ) := by
        simpa [pow_two] using Real.sq_sqrt hκ_nonneg
      _ = (Lf : ℝ) / (σ : ℝ) := by
        simp [condition_number_eq, PosReal.coe_toNNReal]
  have hσ_ne : (σ : ℝ) ≠ 0 := (PosReal.coe_pos σ).ne'
  have hLf_eq : (Lf : ℝ) = (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) := by
    rw [ht_sq]
    field_simp [hσ_ne]
  have hcoef_sub :
      (Lf : ℝ) - (σ : ℝ) = (σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) := by
    rw [hLf_eq]
    ring
  have hcoef_mix :
      (Lf : ℝ) - (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ)) = (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ)) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) := by
    rw [hLf_eq]
    ring
  have hσ_le_Lf :
      (σ : ℝ) ≤ (Lf : ℝ) :=
    smoothness_modulus_dominates_strong_convexity_modulus hproblem hstrong
  have ht_add_pos : 0 < (Real.sqrt (condition_number (toNNReal Lf) σ)) + 1 := by
    have ht_nonneg : 0 ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) := Real.sqrt_nonneg (condition_number (toNNReal Lf) σ)
    linarith
  have ht_ge_one : (1 : ℝ) ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) := by
    have hfrac_ge_one : (1 : ℝ) ≤ (Lf : ℝ) / (σ : ℝ) := by
      field_simp [hσ_ne]
      nlinarith
    have hκ_ge_one : (1 : ℝ) ≤ (condition_number (toNNReal Lf) σ) := by
      rw [condition_number_eq, PosReal.coe_toNNReal]
      exact hfrac_ge_one
    change (1 : ℝ) ≤ Real.sqrt (condition_number (toNNReal Lf) σ)
    exact Real.one_le_sqrt.mpr hκ_ge_one
  have ht_sub_nonneg : 0 ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) - 1 := by
    linarith
  have hscale_nonneg : 0 ≤ ((σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) / 2) := by
    have hσ_pos : 0 < (σ : ℝ) := PosReal.coe_pos σ
    nlinarith
  -- the prior exact identity is false; the step is the corresponding
  -- inequality obtained after dropping the nonnegative `‖d‖²` remainder.
  have hscaled :
      (((σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1)) / 2) * (((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) * ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • d + a‖ ^ (2 : ℕ)) ≤
        (((σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1)) / 2) *
          ((Real.sqrt (condition_number (toNNReal Lf) σ)) * ‖a + ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) • d‖ ^ (2 : ℕ) + ‖a‖ ^ (2 : ℕ)) := by
    exact mul_le_mul_of_nonneg_left
      (vfista_completion_norm_identity a d)
      hscale_nonneg
  calc
    (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • d + a‖ ^ (2 : ℕ) =
        (((σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1)) / 2) * (((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) * ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • d + a‖ ^ (2 : ℕ)) := by
      rw [hcoef_sub]
      ring
    _ ≤ (((σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1)) / 2) *
          ((Real.sqrt (condition_number (toNNReal Lf) σ)) * ‖a + ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) • d‖ ^ (2 : ℕ) + ‖a‖ ^ (2 : ℕ)) := hscaled
    _ = (((Lf : ℝ) - (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ))) / 2) * ‖a + ((Real.sqrt (condition_number (toNNReal Lf) σ)) + 1) • d‖ ^ (2 : ℕ) +
          (((σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1)) / 2) * ‖a‖ ^ (2 : ℕ) := by
      rw [hcoef_mix]
      ring

/-- The pre-step quadratic term, after subtracting the squared-distance correction,
is bounded by the V-FISTA residual energy. -/
lemma vfista_prestep_quadratic_completion_bound
    [Nontrivial E]
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (xStar : E) (k : ℕ) :
    (((Lf : ℝ) - (σ : ℝ)) / 2) *
        ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • ((@vfista_y E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - (@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) + ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar)‖ ^ (2 : ℕ) -
      (((σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1)) / 2) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) ≤
    (((Lf : ℝ) - (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ))) / 2) *
      ‖@vfista_residual_to_optimum
          E _ _ _ f g Lf σ x0 _ _ _ xStar k‖ ^ (2 : ℕ) := by
  have hcore :=
    vfista_quadratic_completion_core
      hfast hstrong ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar) ((@vfista_y E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - (@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k)
  have hcore' := hcore
  -- Rewrite the completed vector into the residual, then move the stored `‖x^k - x*‖²`
  -- term across by scalar arithmetic only.
  rw [vfista_residual_to_optimum_eq xStar k] at hcore'
  nlinarith

/-- Strong convexity bounds the smooth term at the interpolation between `xStar` and the
current V-FISTA iterate, with weight `1 / √(Lf / σ)` on `xStar`. -/
lemma vfista_strong_convex_segment_upper_bound_real
    [Nontrivial E]
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (k : ℕ) :
    let θ : ℝ := 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))
    let z : E := θ • xStar + (1 - θ) • (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
    f z ≤
      θ * f xStar + (1 - θ) * f ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) -
        ((σ : ℝ) / 2) * θ * (1 - θ) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) := by
  let θ : ℝ := 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))
  let z : E := θ • xStar + (1 - θ) • (@vfista_x E _ _ _ f g hproblem.g_proper
    ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
  have hθ_mem :
      θ ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [θ] using
      vfista_one_div_t_mem_Icc hproblem hstrong
  have hθ_nonneg : 0 ≤ θ := hθ_mem.1
  have hone_sub_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_mem.2
  have hθ_sum : θ + (1 - θ) = 1 := by
    ring
  have hseg :=
    hstrong.2
      (show xStar ∈ Set.univ by simp)
      (show (@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k ∈ Set.univ by simp)
      hθ_nonneg hone_sub_nonneg hθ_sum
  -- Specialize strong convexity to the interpolation point and rewrite the penalty term
  -- into the exact `‖x^k - x*‖²` normalization used by the proof.
  simpa [z, θ, norm_sub_rev, mul_assoc, mul_left_comm, mul_comm] using hseg

/-- Every positive-index V-FISTA iterate lies in the effective domain of the regularizer,
since it is a proximal-gradient update. -/
lemma vfista_iterate_succ_mem_effective_domain
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (k : ℕ) :
    (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (k + 1) ∈ effective_domain g := by
  -- Rewrite the successor iterate to the prox-gradient point and use the effective-domain lemma.
  rw [vfista_x_succ f g x0 Lf σ k]
  simpa using
    (prox_grad_operator_mem_effective_domain_g f.toEReal g Lf
      (interior_effective_domain_point_of_real f ((@vfista_y E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k)))

/-- At a finite V-FISTA iterate, the real composite objective at the optimizer–iterate
interpolation obeys the upper bound from strong convexity of `f` and convexity of `g`. -/
lemma vfista_combination_objective_upper_bound_real
    [Nontrivial E]
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (hxStar : xStar ∈ XStar)
    (k : ℕ) (hxk : (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k ∈ effective_domain g) :
    let θ : ℝ := 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))
    let z : E := θ • xStar + (1 - θ) • (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
    ((f.toEReal + g) z).toReal ≤
      (1 - θ) * (((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k)).toReal - FOpt) + FOpt -
        ((σ : ℝ) / 2) * θ * (1 - θ) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) := by
  let θ : ℝ := 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))
  let z : E := θ • xStar + (1 - θ) • (@vfista_x E _ _ _ f g hproblem.g_proper
    ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
  have hxStar_eff : xStar ∈ effective_domain g :=
    vfista_optimal_point_mem_effective_domain hfast hxStar
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [θ] using
      vfista_one_div_t_mem_Icc hfast hstrong
  have hθ_nonneg : 0 ≤ θ := hθ_mem.1
  have hθ_le_one : θ ≤ 1 := hθ_mem.2
  have hone_sub_nonneg : 0 ≤ 1 - θ := sub_nonneg.mpr hθ_le_one
  have hz_eff : z ∈ effective_domain g := by
    -- Convexity of `g` keeps the combination point finite-valued.
    exact combo_mem_effective_domain_of_is_convex_function hfast.g_convex
      hxStar_eff hxk hθ_mem
  have hz_obj :
      (f.toEReal + g) z = (((f z + (g z).toReal : ℝ)) : EReal) :=
    @vfista_objective_eq_real_of_mem_effective_domain E f g hfast.g_proper _ hz_eff
  have hxk_obj :
      (f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) = (((f ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) + (g ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k)).toReal : ℝ)) : EReal) :=
    @vfista_objective_eq_real_of_mem_effective_domain E f g hfast.g_proper _ hxk
  have hxStar_obj :
      (f.toEReal + g) xStar = (((f xStar + (g xStar).toReal : ℝ)) : EReal) :=
    @vfista_objective_eq_real_of_mem_effective_domain E f g hfast.g_proper _ hxStar_eff
  have hxStar_value :
      (f.toEReal + g) xStar = (FOpt : EReal) :=
    vfista_objective_eq_optimal_value_of_mem_optimal_set hfast hxStar
  have hxStar_toReal :
      f xStar + (g xStar).toReal = FOpt := by
    have hxStar_value' :
        (((f xStar + (g xStar).toReal : ℝ)) : EReal) = (FOpt : EReal) := by
      simpa [hxStar_obj] using hxStar_value
    exact EReal.coe_eq_coe_iff.mp hxStar_value'
  have hxk_toReal :
      ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k)).toReal = f ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) + (g ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k)).toReal := by
    rw [hxk_obj, EReal.toReal_coe]
  have hg_convexE :
      g z ≤
        (θ : EReal) * g xStar + ((1 - θ : ℝ) : EReal) * g ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) := by
    -- This is the Jensen inequality for the nonsmooth term.
    simpa [z, θ, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using
      ((@is_convex_function_iff_segment_ineq E _ _ g hfast.g_proper).mp hfast.g_convex)
        xStar hxStar_eff ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) hxk hθ_mem
  have hg_convex :
      (g z).toReal ≤ θ * (g xStar).toReal + (1 - θ) * (g ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k)).toReal := by
    have hgxStar_val :
        g xStar = (((g xStar).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hxStar_eff).ne
        (hfast.g_proper.ne_bot xStar)).symm
    have hgxk_val :
        g ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) = (((g ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k)).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hxk).ne
        (hfast.g_proper.ne_bot _)).symm
    have hgz_val :
        g z = (((g z).toReal : ℝ) : EReal) :=
      (EReal.coe_toReal (mem_effective_domain.mp hz_eff).ne
        (hfast.g_proper.ne_bot _)).symm
    have hg_convex' :
        (((g z).toReal : ℝ) : EReal) ≤
          (((θ * (g xStar).toReal + (1 - θ) * (g ((@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k)).toReal : ℝ)) : EReal) := by
      rw [hgz_val, hgxStar_val, hgxk_val] at hg_convexE
      simpa [EReal.coe_add, EReal.coe_mul] using hg_convexE
    exact EReal.coe_le_coe_iff.mp hg_convex'
  have hf_convex :
      f z ≤
        θ * f xStar + (1 - θ) * f ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) -
          ((σ : ℝ) / 2) * θ * (1 - θ) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) := by
    -- Strong convexity contributes the quadratic penalty from the proof.
    simpa [θ, z] using
      vfista_strong_convex_segment_upper_bound_real hfast hstrong k
  have hz_toReal :
      ((f.toEReal + g) z).toReal = f z + (g z).toReal := by
    rw [hz_obj, EReal.toReal_coe]
  have hupper_real :
      ((f.toEReal + g) z).toReal ≤
        (1 - θ) * (((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k)).toReal - FOpt) + FOpt -
          ((σ : ℝ) / 2) * θ * (1 - θ) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) := by
    -- Add the smooth and nonsmooth bounds on the finite layer, then substitute `F x* = FOpt`.
    rw [hz_toReal, hxk_toReal]
    nlinarith [hf_convex, hg_convex, hxStar_toReal]
  exact hupper_real

/-- At a finite V-FISTA iterate, the extended-real composite objective at the
optimizer–iterate interpolation is bounded by the real strong-convexity estimate. -/
lemma vfista_combination_objective_upper_bound
    [Nontrivial E]
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (hxStar : xStar ∈ XStar)
    (k : ℕ) (hxk : (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k ∈ effective_domain g) :
    let θ : ℝ := 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))
    let z : E := θ • xStar + (1 - θ) • (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
    (f.toEReal + g) z ≤
      ((((1 - θ) * (((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k)).toReal - FOpt) + FOpt -
          ((σ : ℝ) / 2) * θ * (1 - θ) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) : ℝ)) : EReal) := by
  let θ : ℝ := 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))
  let z : E := θ • xStar + (1 - θ) • (@vfista_x E _ _ _ f g hproblem.g_proper
    ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
  have hxStar_eff : xStar ∈ effective_domain g :=
    vfista_optimal_point_mem_effective_domain hfast hxStar
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [θ] using
      vfista_one_div_t_mem_Icc hfast hstrong
  have hz_eff : z ∈ effective_domain g := by
    -- Convexity of `g` keeps the combination point finite-valued.
    exact combo_mem_effective_domain_of_is_convex_function hfast.g_convex
      hxStar_eff hxk hθ_mem
  have hz_obj :
      (f.toEReal + g) z = (((f z + (g z).toReal : ℝ)) : EReal) :=
    @vfista_objective_eq_real_of_mem_effective_domain E f g hfast.g_proper _ hz_eff
  have hz_toReal :
      ((f.toEReal + g) z).toReal = f z + (g z).toReal := by
    rw [hz_obj, EReal.toReal_coe]
  have hz_coe :
      (f.toEReal + g) z = (((((f.toEReal + g) z).toReal : ℝ)) : EReal) := by
    have hz_coe' :
        (((((f.toEReal + g) z).toReal : ℝ)) : EReal) = (f.toEReal + g) z := by
      rw [hz_obj, EReal.toReal_coe]
    exact hz_coe'.symm
  have hupper_real :
      ((f.toEReal + g) z).toReal ≤
        (1 - θ) * (((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k)).toReal - FOpt) + FOpt -
          ((σ : ℝ) / 2) * θ * (1 - θ) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) := by
    simpa [θ, z] using
      (vfista_combination_objective_upper_bound_real hfast hfast hstrong hxStar k hxk)
  have hupperE :
      (((((f.toEReal + g) z).toReal : ℝ)) : EReal) ≤
        ((((1 - θ) * (((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k)).toReal - FOpt) + FOpt -
            ((σ : ℝ) / 2) * θ * (1 - θ) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
              ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) : ℝ)) : EReal) :=
    EReal.coe_le_coe_iff.mpr hupper_real
  -- Repackage the real inequality through the finite-value representation of `F z`.
  calc
    (f.toEReal + g) z = (((((f.toEReal + g) z).toReal : ℝ)) : EReal) := hz_coe
    _ ≤
        ((((1 - θ) * (((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k)).toReal - FOpt) + FOpt -
            ((σ : ℝ) / 2) * θ * (1 - θ) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
              ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) : ℝ)) : EReal) := hupperE

/-- Interpolating an optimizer and a finite V-FISTA iterate with weight `1 / √(Lf / σ)`
on the optimizer stays in the effective domain of `g`. -/
lemma vfista_combination_point_mem_effective_domain
    [Nontrivial E]
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (hxStar : xStar ∈ XStar)
    (k : ℕ) (hxk : (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k ∈ effective_domain g) :
    let θ : ℝ := 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))
    let z : E := θ • xStar + (1 - θ) • (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
    z ∈ effective_domain g := by
  let θ : ℝ := 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))
  let z : E := θ • xStar + (1 - θ) • (@vfista_x E _ _ _ f g hproblem.g_proper
    ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
  have hxStar_eff : xStar ∈ effective_domain g :=
    vfista_optimal_point_mem_effective_domain hfast hxStar
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [θ] using
      vfista_one_div_t_mem_Icc hfast hstrong
  -- Convexity of `g` keeps the combination point finite-valued.
  exact combo_mem_effective_domain_of_is_convex_function hfast.g_convex
    hxStar_eff hxk hθ_mem

/-- The displacement from the successor V-FISTA iterate to the interpolation point, scaled
by `-√(Lf / σ)`, is the successor residual. -/
lemma vfista_combination_poststep_vector_eq
    [Nontrivial E]
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (xStar : E) (k : ℕ) :
    let z : E := (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • xStar + (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
    (-(Real.sqrt (condition_number (toNNReal Lf) σ))) • (z - (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (k + 1)) =
      @vfista_residual_to_optimum
        E _ _ _ f g Lf σ x0 _ _ _ xStar (k + 1) := by
  let z : E := (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • xStar + (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • (@vfista_x E _ _ _ f g hproblem.g_proper
    ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
  have hσ_le_Lf :
      (σ : ℝ) ≤ (Lf : ℝ) :=
    smoothness_modulus_dominates_strong_convexity_modulus hfast hstrong
  have ht_ge_one : (1 : ℝ) ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) := by
    have hσ_ne : (σ : ℝ) ≠ 0 := (PosReal.coe_pos σ).ne'
    have hfrac_ge_one : (1 : ℝ) ≤ (Lf : ℝ) / (σ : ℝ) := by
      field_simp [hσ_ne]
      nlinarith
    have hκ_ge_one : (1 : ℝ) ≤ (condition_number (toNNReal Lf) σ) := by
      rw [condition_number_eq, PosReal.coe_toNNReal]
      exact hfrac_ge_one
    change (1 : ℝ) ≤ Real.sqrt (condition_number (toNNReal Lf) σ)
    exact Real.one_le_sqrt.mpr hκ_ge_one
  have ht_pos : 0 < (Real.sqrt (condition_number (toNNReal Lf) σ)) := lt_of_lt_of_le zero_lt_one ht_ge_one
  have ht_ne : (Real.sqrt (condition_number (toNNReal Lf) σ)) ≠ 0 := ht_pos.ne'
  have hmul_xStar : (-(Real.sqrt (condition_number (toNNReal Lf) σ)) : ℝ) * (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) = -1 := by
    field_simp [ht_ne]
  have hmul_xk : (-(Real.sqrt (condition_number (toNNReal Lf) σ)) : ℝ) * (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) = 1 - (Real.sqrt (condition_number (toNNReal Lf) σ)) := by
    field_simp [ht_ne]
    ring
  -- Expand the combination point and collapse the scalar coefficients from `(10.55)`.
  dsimp [z]
  simp_rw [condition_number_eq, PosReal.coe_toNNReal] at hmul_xStar hmul_xk ⊢
  rw [sub_eq_add_neg, smul_add, smul_add, smul_smul, smul_smul]
  rw [hmul_xStar, hmul_xk]
  simp [vfista_residual_to_optimum, sub_eq_add_neg, add_assoc]
  module

/-- The displacement from the extrapolated V-FISTA iterate to the interpolation point, scaled
by `-√(Lf / σ)`, equals the sum of the scaled extrapolation and primal displacements. -/
lemma vfista_combination_prestep_vector_eq
    [Nontrivial E]
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (xStar : E) (k : ℕ) :
    let z : E := (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • xStar + (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
    (-(Real.sqrt (condition_number (toNNReal Lf) σ))) • (z - (@vfista_y E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) =
      (Real.sqrt (condition_number (toNNReal Lf) σ)) • ((@vfista_y E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - (@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) + ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar) := by
  let z : E := (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • xStar + (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • (@vfista_x E _ _ _ f g hproblem.g_proper
    ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
  have hσ_le_Lf :
      (σ : ℝ) ≤ (Lf : ℝ) :=
    smoothness_modulus_dominates_strong_convexity_modulus hfast hstrong
  have ht_ge_one : (1 : ℝ) ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) := by
    have hσ_ne : (σ : ℝ) ≠ 0 := (PosReal.coe_pos σ).ne'
    have hfrac_ge_one : (1 : ℝ) ≤ (Lf : ℝ) / (σ : ℝ) := by
      field_simp [hσ_ne]
      nlinarith
    have hκ_ge_one : (1 : ℝ) ≤ (condition_number (toNNReal Lf) σ) := by
      rw [condition_number_eq, PosReal.coe_toNNReal]
      exact hfrac_ge_one
    change (1 : ℝ) ≤ Real.sqrt (condition_number (toNNReal Lf) σ)
    exact Real.one_le_sqrt.mpr hκ_ge_one
  have ht_pos : 0 < (Real.sqrt (condition_number (toNNReal Lf) σ)) := lt_of_lt_of_le zero_lt_one ht_ge_one
  have ht_ne : (Real.sqrt (condition_number (toNNReal Lf) σ)) ≠ 0 := ht_pos.ne'
  have hmul_xStar : (-(Real.sqrt (condition_number (toNNReal Lf) σ)) : ℝ) * (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) = -1 := by
    field_simp [ht_ne]
  have hmul_xk : (-(Real.sqrt (condition_number (toNNReal Lf) σ)) : ℝ) * (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) = 1 - (Real.sqrt (condition_number (toNNReal Lf) σ)) := by
    field_simp [ht_ne]
    ring
  -- Expand the combination point and regroup the affine terms into the pre-step vector.
  dsimp [z]
  simp_rw [condition_number_eq, PosReal.coe_toNNReal] at hmul_xStar hmul_xk ⊢
  rw [sub_eq_add_neg, smul_add, smul_add, smul_smul, smul_smul]
  rw [hmul_xStar, hmul_xk]
  simp [sub_eq_add_neg, add_assoc]
  module

/-- The squared interpolation-to-successor distance multiplied by `Lf / σ` equals the
squared norm of the successor V-FISTA residual. -/
lemma vfista_poststep_norm_scaled
    [Nontrivial E]
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (xStar : E) (k : ℕ) :
    let z : E := (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • xStar + (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
    (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ‖z - (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (k + 1)‖ ^ (2 : ℕ) =
      ‖@vfista_residual_to_optimum
          E _ _ _ f g Lf σ x0 _ _ _ xStar (k + 1)‖ ^ (2 : ℕ) := by
  let z : E := (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • xStar + (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • (@vfista_x E _ _ _ f g hproblem.g_proper
    ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
  have ht_nonneg : 0 ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) := Real.sqrt_nonneg (condition_number (toNNReal Lf) σ)
  have hvec :
      (-(Real.sqrt (condition_number (toNNReal Lf) σ))) • (z - (@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (k + 1)) =
        @vfista_residual_to_optimum
          E _ _ _ f g Lf σ x0 _ _ _ xStar (k + 1) := by
    simpa [z] using
      (vfista_combination_poststep_vector_eq hfast hfast hstrong xStar k)
  have hnorm :
      (Real.sqrt (condition_number (toNNReal Lf) σ)) * ‖z - (@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (k + 1)‖ =
        ‖@vfista_residual_to_optimum
            E _ _ _ f g Lf σ x0 _ _ _ xStar (k + 1)‖ := by
    -- Taking norms turns the affine identity into the scaled norm equality.
    have hsqrt_nonneg : 0 ≤ Real.sqrt ((Lf : ℝ) / (σ : ℝ)) := by
      positivity
    simpa [condition_number_eq, PosReal.coe_toNNReal, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hsqrt_nonneg] using
      congrArg (fun v ↦ ‖v‖) hvec
  calc
    (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ‖z - (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (k + 1)‖ ^ (2 : ℕ) = ((Real.sqrt (condition_number (toNNReal Lf) σ)) * ‖z - (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (k + 1)‖) ^ (2 : ℕ) := by
      ring
    _ = ‖@vfista_residual_to_optimum
            E _ _ _ f g Lf σ x0 _ _ _ xStar (k + 1)‖ ^ (2 : ℕ) := by
      rw [hnorm]

/-- The squared interpolation-to-extrapolation distance multiplied by `Lf / σ` equals the
squared norm of the pre-step displacement in the V-FISTA quadratic estimate. -/
lemma vfista_prestep_norm_scaled
    [Nontrivial E]
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (xStar : E) (k : ℕ) :
    let z : E := (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • xStar + (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
    (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ‖z - (@vfista_y E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k‖ ^ (2 : ℕ) =
      ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • ((@vfista_y E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - (@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) + ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar)‖ ^ (2 : ℕ) := by
  let z : E := (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • xStar + (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) • (@vfista_x E _ _ _ f g hproblem.g_proper
    ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
  have ht_nonneg : 0 ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) := Real.sqrt_nonneg (condition_number (toNNReal Lf) σ)
  have hvec :
      (-(Real.sqrt (condition_number (toNNReal Lf) σ))) • (z - (@vfista_y E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) =
        (Real.sqrt (condition_number (toNNReal Lf) σ)) • ((@vfista_y E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - (@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) + ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar) := by
    simpa [z] using
      (vfista_combination_prestep_vector_eq hfast hfast hstrong xStar k)
  have hnorm :
      (Real.sqrt (condition_number (toNNReal Lf) σ)) * ‖z - (@vfista_y E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k‖ =
        ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • ((@vfista_y E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - (@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) + ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar)‖ := by
    -- Taking norms turns the affine identity into the scaled norm equality.
    have hsqrt_nonneg : 0 ≤ Real.sqrt ((Lf : ℝ) / (σ : ℝ)) := by
      positivity
    simpa [condition_number_eq, PosReal.coe_toNNReal, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hsqrt_nonneg] using
      congrArg (fun v ↦ ‖v‖) hvec
  calc
    (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ‖z - (@vfista_y E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k‖ ^ (2 : ℕ) = ((Real.sqrt (condition_number (toNNReal Lf) σ)) * ‖z - (@vfista_y E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k‖) ^ (2 : ℕ) := by
      ring
    _ = ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • ((@vfista_y E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) + ((@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar)‖ ^ (2 : ℕ) := by
      rw [hnorm]

/-- The V-FISTA objective-gap coefficient satisfies `t² * (1 - 1 / t) = t * (t - 1)`. -/
lemma vfista_scaled_objective_gap_coefficient
    [Nontrivial E]
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f) :
    (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) = (Real.sqrt (condition_number (toNNReal Lf) σ)) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) := by
  have hσ_le_Lf :
      (σ : ℝ) ≤ (Lf : ℝ) :=
    smoothness_modulus_dominates_strong_convexity_modulus hproblem hstrong
  have hσ_ne : (σ : ℝ) ≠ 0 := (PosReal.coe_pos σ).ne'
  have hfrac_ge_one : (1 : ℝ) ≤ (Lf : ℝ) / (σ : ℝ) := by
    field_simp [hσ_ne]
    nlinarith
  have hκ_ge_one : (1 : ℝ) ≤ (condition_number (toNNReal Lf) σ) := by
    rw [condition_number_eq, PosReal.coe_toNNReal]
    exact hfrac_ge_one
  have ht_ge_one : (1 : ℝ) ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) := by
    change (1 : ℝ) ≤ Real.sqrt (condition_number (toNNReal Lf) σ)
    exact Real.one_le_sqrt.mpr hκ_ge_one
  have ht_pos : 0 < (Real.sqrt (condition_number (toNNReal Lf) σ)) := lt_of_lt_of_le zero_lt_one ht_ge_one
  have ht_ne : (Real.sqrt (condition_number (toNNReal Lf) σ)) ≠ 0 := ht_pos.ne'
  -- Clear the reciprocal `1 / t` using the positivity of `t`.
  field_simp [ht_ne]

/-- Multiplying the strong-convexity penalty coefficient `(σ / 2) * (1 / t) * (1 - 1 / t)`
by `t²` gives `σ * (t - 1) / 2` for V-FISTA. -/
lemma vfista_scaled_strong_convexity_coefficient
    [Nontrivial E]
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f) :
    (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * (((σ : ℝ) / 2) * (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ)))) =
      (((σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1)) / 2) := by
  have hσ_le_Lf :
      (σ : ℝ) ≤ (Lf : ℝ) :=
    smoothness_modulus_dominates_strong_convexity_modulus hproblem hstrong
  have hσ_ne : (σ : ℝ) ≠ 0 := (PosReal.coe_pos σ).ne'
  have hfrac_ge_one : (1 : ℝ) ≤ (Lf : ℝ) / (σ : ℝ) := by
    field_simp [hσ_ne]
    nlinarith
  have hκ_ge_one : (1 : ℝ) ≤ (condition_number (toNNReal Lf) σ) := by
    rw [condition_number_eq, PosReal.coe_toNNReal]
    exact hfrac_ge_one
  have ht_ge_one : (1 : ℝ) ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) := by
    change (1 : ℝ) ≤ Real.sqrt (condition_number (toNNReal Lf) σ)
    exact Real.one_le_sqrt.mpr hκ_ge_one
  have ht_pos : 0 < (Real.sqrt (condition_number (toNNReal Lf) σ)) := lt_of_lt_of_le zero_lt_one ht_ge_one
  have ht_ne : (Real.sqrt (condition_number (toNNReal Lf) σ)) ≠ 0 := ht_pos.ne'
  -- Clear the reciprocal `1 / t` before normalizing the scalar coefficient.
  field_simp [ht_ne]

/-- At a finite V-FISTA iterate, the one-step real Lyapunov balance bounds the successor
objective gap and residual energy by the current gap and pre-step quadratic terms. -/
lemma vfista_lyapunov_balance_real
    [Nontrivial E]
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (hxStar : xStar ∈ XStar)
    (k : ℕ) (hxk : (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k ∈ effective_domain g) :
    let vR : ℕ → ℝ := fun n ↦ ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) n)).toReal - FOpt
    (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * vR (k + 1) +
        ((Lf : ℝ) / 2) *
          ‖@vfista_residual_to_optimum
              E _ _ _ f g Lf σ x0 _ _ _ xStar (k + 1)‖ ^ (2 : ℕ) ≤
      (Real.sqrt (condition_number (toNNReal Lf) σ)) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) * vR k +
        (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • ((@vfista_y E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - (@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) + ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar)‖ ^ (2 : ℕ) -
          (((σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1)) / 2) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) := by
  let vR : ℕ → ℝ := fun n ↦ ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
    ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) n)).toReal - FOpt
  let θ : ℝ := 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))
  let z : E := θ • xStar + (1 - θ) • (@vfista_x E _ _ _ f g hproblem.g_proper
    ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k
  have hz_eff : z ∈ effective_domain g := by
    -- The comparison point is finite-valued, so the prox-gap inequality can be read on `ℝ`.
    simpa [θ, z] using
      (vfista_combination_point_mem_effective_domain hfast hfast hstrong hxStar k hxk)
  have hprox :
      ((Lf : ℝ) / 2) * ‖z - (@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (k + 1)‖ ^ (2 : ℕ) -
          (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖z - (@vfista_y E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k‖ ^ (2 : ℕ) ≤
        ((f.toEReal + g) z).toReal - ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (k + 1))).toReal := by
    -- Specialize `(10.54)` at the combination point and rewrite the prox step as `x^(k+1)`.
    simpa [z, θ, vfista_x_succ] using
      (vfista_prox_gap_real_of_finite_values hfast hstrong z ((@vfista_y E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) hz_eff)
  have hupper :
      ((f.toEReal + g) z).toReal ≤
        (1 - θ) * vR k + FOpt -
          ((σ : ℝ) / 2) * θ * (1 - θ) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) := by
    -- The strong-convex combination bound gives the real upper estimate for `F z`.
    simpa [vR, θ, z] using
      (vfista_combination_objective_upper_bound_real
        hfast hfast hstrong hxStar k hxk)
  have hupper_sub :
      ((f.toEReal + g) z).toReal - ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (k + 1))).toReal ≤
        (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * vR k - vR (k + 1) -
          ((σ : ℝ) / 2) * (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) := by
    -- Rewrite the upper estimate for `F z` against the shifted gap `vR (k + 1)`.
    dsimp [vR, θ] at hupper ⊢
    linarith
  have hraw :
      ((Lf : ℝ) / 2) * ‖z - (@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (k + 1)‖ ^ (2 : ℕ) -
          (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖z - (@vfista_y E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k‖ ^ (2 : ℕ) ≤
        (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * vR k - vR (k + 1) -
          ((σ : ℝ) / 2) * (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) :=
    le_trans hprox hupper_sub
  have hscaled :
      (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) *
          (((Lf : ℝ) / 2) * ‖z - (@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (k + 1)‖ ^ (2 : ℕ) -
            (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖z - (@vfista_y E _ _ _ f g hproblem.g_proper
              ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k‖ ^ (2 : ℕ)) ≤
        (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) *
          ((1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * vR k - vR (k + 1) -
            ((σ : ℝ) / 2) * (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
              ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ)) := by
    -- Scale the raw inequality by `t²`, matching the normalization in `(10.56)`.
    exact mul_le_mul_of_nonneg_left hraw (by positivity)
  have hpost :
      (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ‖z - (@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (k + 1)‖ ^ (2 : ℕ) =
        ‖@vfista_residual_to_optimum
            E _ _ _ f g Lf σ x0 _ _ _ xStar (k + 1)‖ ^ (2 : ℕ) := by
    -- Rewrite the post-step norm term into the Lyapunov residual at index `k + 1`.
    simpa [θ, z] using
      (vfista_poststep_norm_scaled hfast hfast hstrong xStar k)
  have hpre :
      (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ‖z - (@vfista_y E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k‖ ^ (2 : ℕ) =
        ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • ((@vfista_y E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - (@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) + ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar)‖ ^ (2 : ℕ) := by
    -- Rewrite the pre-step norm term into the vector appearing in the balance.
    simpa [θ, z] using
      (vfista_prestep_norm_scaled hfast hfast hstrong xStar k)
  have hcoef_gap :
      (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) = (Real.sqrt (condition_number (toNNReal Lf) σ)) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) :=
    vfista_scaled_objective_gap_coefficient hfast hstrong
  have hcoef_sigma :
      (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * (((σ : ℝ) / 2) * (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ)))) =
        (((σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1)) / 2) :=
    vfista_scaled_strong_convexity_coefficient hfast hstrong
  -- isolate the scalar coefficient transports and the two scaled norm rewrites
  -- before the final arithmetic step, instead of asking `whnf` to normalize the whole inequality.
  have hscaled' :
      ((Lf : ℝ) / 2) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ‖z - (@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (k + 1)‖ ^ (2 : ℕ)) -
          (((Lf : ℝ) - (σ : ℝ)) / 2) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ‖z - (@vfista_y E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k‖ ^ (2 : ℕ)) ≤
        ((Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ)))) * vR k - (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * vR (k + 1) -
          ((Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * (((σ : ℝ) / 2) * (1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))))) *
            ‖(@vfista_x E _ _ _ f g hproblem.g_proper
              ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) := by
    -- Expand the scaled inequality so each transported term can be rewritten separately.
    simpa [sub_eq_add_neg, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_left_comm, mul_comm]
      using hscaled
  have hrewritten :
      ((Lf : ℝ) / 2) *
          ‖@vfista_residual_to_optimum
              E _ _ _ f g Lf σ x0 _ _ _ xStar (k + 1)‖ ^ (2 : ℕ) -
          (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • ((@vfista_y E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - (@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) + ((@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar)‖ ^ (2 : ℕ) ≤
        (Real.sqrt (condition_number (toNNReal Lf) σ)) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) * vR k - (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * vR (k + 1) -
          (((σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1)) / 2) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) := by
    -- Rewrite the scaled norms and scalar coefficients into the exact extended-real terms.
    have hrewritten' := hscaled'
    rw [hpost, hpre, hcoef_gap, hcoef_sigma] at hrewritten'
    exact hrewritten'
  have hfinal :
      (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * vR (k + 1) +
          ((Lf : ℝ) / 2) *
            ‖@vfista_residual_to_optimum
                E _ _ _ f g Lf σ x0 _ _ _ xStar (k + 1)‖ ^ (2 : ℕ) ≤
        (Real.sqrt (condition_number (toNNReal Lf) σ)) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) * vR k +
          (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • ((@vfista_y E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - (@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) + ((@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar)‖ ^ (2 : ℕ) -
            (((σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1)) / 2) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
              ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) := by
    -- Move the two transported quadratic terms to their final sides.
    linarith
  simpa [vR] using hfinal

/-- At a finite V-FISTA iterate, quadratic completion bounds the successor weighted objective
gap and residual by the current gap and residual with the corresponding curvature weights. -/
lemma vfista_lyapunov_completed_real
    [Nontrivial E]
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (hxStar : xStar ∈ XStar)
    (k : ℕ) (hxk : (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k ∈ effective_domain g) :
    let vR : ℕ → ℝ := fun n ↦ ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) n)).toReal - FOpt
    (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * vR (k + 1) +
        ((Lf : ℝ) / 2) *
          ‖@vfista_residual_to_optimum
              E _ _ _ f g Lf σ x0 _ _ _ xStar (k + 1)‖ ^ (2 : ℕ) ≤
      (Real.sqrt (condition_number (toNNReal Lf) σ)) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) * vR k +
        (((Lf : ℝ) - (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ))) / 2) *
          ‖@vfista_residual_to_optimum
              E _ _ _ f g Lf σ x0 _ _ _ xStar k‖ ^ (2 : ℕ) := by
  let vR : ℕ → ℝ := fun n ↦ ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
    ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) n)).toReal - FOpt
  have hbalance :
      (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * vR (k + 1) +
          ((Lf : ℝ) / 2) *
            ‖@vfista_residual_to_optimum
                E _ _ _ f g Lf σ x0 _ _ _ xStar (k + 1)‖ ^ (2 : ℕ) ≤
        (Real.sqrt (condition_number (toNNReal Lf) σ)) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) * vR k +
          (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • ((@vfista_y E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - (@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) + ((@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar)‖ ^ (2 : ℕ) -
            (((σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1)) / 2) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
              ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) := by
    -- First use the raw Lyapunov balance `(10.56)`.
    simpa [vR] using
      (vfista_lyapunov_balance_real
        hfast hfast hstrong hxStar k hxk)
  have hcomplete :
      (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖(Real.sqrt (condition_number (toNNReal Lf) σ)) • ((@vfista_y E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - (@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) + ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar)‖ ^ (2 : ℕ) -
          (((σ : ℝ) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1)) / 2) * ‖(@vfista_x E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k - xStar‖ ^ (2 : ℕ) ≤
        (((Lf : ℝ) - (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ))) / 2) *
          ‖@vfista_residual_to_optimum
              E _ _ _ f g Lf σ x0 _ _ _ xStar k‖ ^ (2 : ℕ) := by
    -- Then apply the quadratic-completion estimate `(10.57)` to the pre-step energy.
    simpa using
      (vfista_prestep_quadratic_completion_bound
        hfast hfast hstrong xStar k)
  -- Compose the raw balance with the completion bound to obtain the completed recursion.
  nlinarith [hbalance, hcomplete]

/-- In a nontrivial space, strong convexity and smoothness imply `1 ≤ √(Lf / σ)`. -/
lemma vfista_t_one_le
    [Nontrivial E]
    (hproblem : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f) :
    (1 : ℝ) ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) := by
  have hσ_le_Lf :
      (σ : ℝ) ≤ (Lf : ℝ) :=
    smoothness_modulus_dominates_strong_convexity_modulus hproblem hstrong
  have hσ_ne : (σ : ℝ) ≠ 0 := (PosReal.coe_pos σ).ne'
  have hfrac_ge_one : (1 : ℝ) ≤ (Lf : ℝ) / (σ : ℝ) := by
    field_simp [hσ_ne]
    nlinarith
  have hκ_ge_one : (1 : ℝ) ≤ (condition_number (toNNReal Lf) σ) := by
    rw [condition_number_eq, PosReal.coe_toNNReal]
    exact hfrac_ge_one
  -- Apply the monotonicity of `Real.sqrt` on `[1, ∞)`.
  change (1 : ℝ) ≤ Real.sqrt (condition_number (toNNReal Lf) σ)
  exact Real.one_le_sqrt.mpr hκ_ge_one

/-- If the initial point is in the effective domain of `g`, all V-FISTA primal iterates are too. -/
lemma vfista_iterate_mem_effective_domain_of_initial
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (hx0 : x0 ∈ effective_domain g) :
    ∀ n : ℕ, (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) n ∈ effective_domain g := by
  intro n
  cases n with
  | zero =>
      -- The base iterate is exactly `x0`.
      simpa using hx0
  | succ k =>
      -- Every successor iterate is a prox-gradient step, hence feasible.
      exact vfista_iterate_succ_mem_effective_domain hproblem k

/-- At a finite V-FISTA iterate, the real objective gap plus `σ / 2` times the squared
residual norm contracts by `1 - 1 / √(Lf / σ)` on the next step. -/
lemma vfista_real_lyapunov_energy_step
    [Nontrivial E]
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (hxStar : xStar ∈ XStar)
    (k : ℕ) (hxk : (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k ∈ effective_domain g) :
    let vR : ℕ → ℝ := fun n ↦ ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) n)).toReal - FOpt
    let ER : ℕ → ℝ := fun n ↦
      vR n +
        ((σ : ℝ) / 2) *
          ‖@vfista_residual_to_optimum
              E _ _ _ f g Lf σ x0 _ _ _ xStar n‖ ^ (2 : ℕ)
    ER (k + 1) ≤ (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * ER k := by
  let vR : ℕ → ℝ := fun n ↦ ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
    ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) n)).toReal - FOpt
  let ER : ℕ → ℝ := fun n ↦
    vR n +
      ((σ : ℝ) / 2) *
        ‖@vfista_residual_to_optimum
            E _ _ _ f g Lf σ x0 _ _ _ xStar n‖ ^ (2 : ℕ)
  have hcompleted :
      (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * vR (k + 1) +
          ((Lf : ℝ) / 2) *
            ‖@vfista_residual_to_optimum
                E _ _ _ f g Lf σ x0 _ _ _ xStar (k + 1)‖ ^ (2 : ℕ) ≤
        (Real.sqrt (condition_number (toNNReal Lf) σ)) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) * vR k +
          (((Lf : ℝ) - (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ))) / 2) *
            ‖@vfista_residual_to_optimum
                E _ _ _ f g Lf σ x0 _ _ _ xStar k‖ ^ (2 : ℕ) := by
    -- Start from the completed Lyapunov recursion `(10.57)` proved above.
    simpa [vR] using
      (vfista_lyapunov_completed_real
        hfast hfast hstrong hxStar k hxk)
  have ht_one_le : (1 : ℝ) ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) :=
    vfista_t_one_le hfast hstrong
  have ht_pos : 0 < (Real.sqrt (condition_number (toNNReal Lf) σ)) := lt_of_lt_of_le zero_lt_one ht_one_le
  have hσ_ne : (σ : ℝ) ≠ 0 := (PosReal.coe_pos σ).ne'
  have hLf_eq :
      (Lf : ℝ) = (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) := by
    rw [vfista_t_sq_eq_ratio (Lf := Lf) (σ := σ)]
    field_simp [hσ_ne]
  have hmix :
      (Lf : ℝ) - (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ)) =
        (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ)) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) := by
    rw [hLf_eq]
    ring
  have hER_succ :
      (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ER (k + 1) =
        (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * vR (k + 1) +
          ((Lf : ℝ) / 2) *
            ‖@vfista_residual_to_optimum
                E _ _ _ f g Lf σ x0 _ _ _ xStar (k + 1)‖ ^ (2 : ℕ) := by
    have hcoef :
        (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ((σ : ℝ) / 2) = (Lf : ℝ) / 2 := by
      rw [hLf_eq]
      ring
    calc
      (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ER (k + 1) =
          (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * vR (k + 1) +
            ((Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ((σ : ℝ) / 2)) *
              ‖@vfista_residual_to_optimum
                  E _ _ _ f g Lf σ x0 _ _ _ xStar (k + 1)‖ ^ (2 : ℕ) := by
        dsimp [ER]
        ring
      _ = (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * vR (k + 1) +
            ((Lf : ℝ) / 2) *
              ‖@vfista_residual_to_optimum
                  E _ _ _ f g Lf σ x0 _ _ _ xStar (k + 1)‖ ^ (2 : ℕ) := by
        rw [hcoef]
  have hER_k :
      (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ((1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * ER k) =
        (Real.sqrt (condition_number (toNNReal Lf) σ)) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) * vR k +
          (((Lf : ℝ) - (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ))) / 2) *
            ‖@vfista_residual_to_optimum
                E _ _ _ f g Lf σ x0 _ _ _ xStar k‖ ^ (2 : ℕ) := by
    have hcoef_gap :
        (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) = (Real.sqrt (condition_number (toNNReal Lf) σ)) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) :=
      vfista_scaled_objective_gap_coefficient hfast hstrong
    have hcoef_res :
        (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ((1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * ((σ : ℝ) / 2)) =
          (((Lf : ℝ) - (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ))) / 2) := by
      calc
        (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ((1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * ((σ : ℝ) / 2)) =
            ((Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ)))) * ((σ : ℝ) / 2) := by
          ring
        _ = (((Lf : ℝ) - (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ))) / 2) := by
          rw [hcoef_gap]
          nlinarith [hmix]
    calc
      (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ((1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * ER k) =
          ((Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ)))) * vR k +
            ((Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ((1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * ((σ : ℝ) / 2))) *
              ‖@vfista_residual_to_optimum
                  E _ _ _ f g Lf σ x0 _ _ _ xStar k‖ ^ (2 : ℕ) := by
        dsimp [ER]
        ring
      _ = (Real.sqrt (condition_number (toNNReal Lf) σ)) * ((Real.sqrt (condition_number (toNNReal Lf) σ)) - 1) * vR k +
            (((Lf : ℝ) - (σ : ℝ) * (Real.sqrt (condition_number (toNNReal Lf) σ))) / 2) *
              ‖@vfista_residual_to_optimum
                  E _ _ _ f g Lf σ x0 _ _ _ xStar k‖ ^ (2 : ℕ) := by
        rw [hcoef_gap, hcoef_res]
  have hscaled :
      (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ER (k + 1) ≤
        (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) * ((1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * ER k) := by
    -- Rewrite both sides into the completed Lyapunov recursion and reuse that inequality.
    rw [hER_succ, hER_k]
    exact hcompleted
  have ht_sq_pos : 0 < (Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (2 : ℕ) := by
    positivity
  -- Cancel the positive factor `t²` to recover the one-step contraction.
  exact le_of_mul_le_mul_left hscaled ht_sq_pos

/-- For a finite initial point, the real V-FISTA energy is bounded by the initial energy
times the geometric factor `(1 - 1 / √(Lf / σ))^k`. -/
lemma vfista_real_lyapunov_energy_le_geometric
    [Nontrivial E]
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (hx0 : x0 ∈ effective_domain g)
    (hxStar : xStar ∈ XStar) :
    let vR : ℕ → ℝ := fun n ↦ ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) n)).toReal - FOpt
    let ER : ℕ → ℝ := fun n ↦
      vR n +
        ((σ : ℝ) / 2) *
          ‖@vfista_residual_to_optimum
              E _ _ _ f g Lf σ x0 _ _ _ xStar n‖ ^ (2 : ℕ)
    ∀ k : ℕ, ER k ≤ (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) ^ k * ER 0 := by
  let vR : ℕ → ℝ := fun n ↦ ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
    ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) n)).toReal - FOpt
  let ER : ℕ → ℝ := fun n ↦
    vR n +
      ((σ : ℝ) / 2) *
        ‖@vfista_residual_to_optimum
            E _ _ _ f g Lf σ x0 _ _ _ xStar n‖ ^ (2 : ℕ)
  have ht_one_le : (1 : ℝ) ≤ (Real.sqrt (condition_number (toNNReal Lf) σ)) :=
    vfista_t_one_le hfast hstrong
  have hcoeff_nonneg : 0 ≤ 1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ)) := by
    have hrecip_le_one : 1 / (Real.sqrt (condition_number (toNNReal Lf) σ)) ≤ (1 : ℝ) := by
      simpa using one_div_le_one_div_of_le zero_lt_one ht_one_le
    linarith
  have hgeom : ∀ k : ℕ, ER k ≤ (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) ^ k * ER 0 := by
    intro k
    induction k with
    | zero =>
        -- The base energy is bounded by itself.
        simp [ER]
    | succ k ih =>
        have hxk : (@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k ∈ effective_domain g :=
          vfista_iterate_mem_effective_domain_of_initial hproblem hx0 k
        have hstep :
            ER (k + 1) ≤ (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * ER k := by
          -- Apply the one-step contraction at the feasible iterate `x^k`.
          simpa [ER, vR] using
            (vfista_real_lyapunov_energy_step
              hfast hfast hstrong hxStar k hxk)
        calc
          ER (k + 1) ≤ (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * ER k := hstep
          _ ≤ (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) * ((1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) ^ k * ER 0) := by
            exact mul_le_mul_of_nonneg_left ih hcoeff_nonneg
          _ = (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) ^ (k + 1) * ER 0 := by
            rw [pow_succ]
            ac_rfl
  simpa [vR, ER] using hgeom

omit [InnerProductSpace ℝ E] [ProperSpace E] in
/-- At a finite initial point, the cast of the real initial V-FISTA energy equals the
extended-real objective gap plus the quadratic initial-distance term. -/
lemma vfista_initial_energy_surface_bridge
    [IsProperExtendedRealFunction g]
    (hx0 : x0 ∈ effective_domain g) :
    ((((((f.toEReal + g) x0).toReal - FOpt) + ((σ : ℝ) / 2) * ‖x0 - xStar‖ ^ (2 : ℕ) : ℝ)) : EReal) =
      ((f.toEReal + g) x0 - (FOpt : EReal)) +
        ((((σ : ℝ) / 2) * ‖x0 - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  -- Rewrite the finite initial objective gap before reattaching the quadratic term.
  rw [EReal.coe_add,
    vfista_objective_gap_eq_coe_sub_optimal_value_of_mem_effective_domain (x := x0) hx0]

/-- If `√(Lf / σ) = 1`, every positive-index V-FISTA iterate attains the optimal objective value. -/
lemma vfista_positive_iterate_eq_optimal_value_of_t_eq_one
    [Nontrivial E]
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (hfast : IsFastProximalGradientProblem f g XStar FOpt (toNNReal Lf))
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (ht : (Real.sqrt (condition_number (toNNReal Lf) σ)) = 1) (hxStar : xStar ∈ XStar)
    (n : ℕ) :
    (f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (n + 1)) = (FOpt : EReal) := by
  have hxStar_eff : xStar ∈ effective_domain g :=
    vfista_optimal_point_mem_effective_domain hfast hxStar
  have hxsucc_eff : (@vfista_x E _ _ _ f g hproblem.g_proper
    ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (n + 1) ∈ effective_domain g :=
    vfista_iterate_succ_mem_effective_domain hfast n
  have hprox0 :
      ((Lf : ℝ) / 2) * ‖xStar - (@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (n + 1)‖ ^ (2 : ℕ) -
          (((Lf : ℝ) - (σ : ℝ)) / 2) * ‖xStar - (@vfista_y E _ _ _ f g hproblem.g_proper
            ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) n‖ ^ (2 : ℕ) ≤
        ((f.toEReal + g) xStar).toReal - ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (n + 1))).toReal := by
    -- Specialize the real prox-gap inequality at `x*` and the current extrapolated point `y^n`.
    simpa [vfista_x_succ] using
      (vfista_prox_gap_real_of_finite_values hfast hstrong xStar ((@vfista_y E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) n) hxStar_eff)
  have hxStar_value :
      (f.toEReal + g) xStar = (FOpt : EReal) :=
    vfista_objective_eq_optimal_value_of_mem_optimal_set hfast hxStar
  have hxStar_toReal : ((f.toEReal + g) xStar).toReal = FOpt := by
    rw [hxStar_value, EReal.toReal_coe]
  have hratio : (Lf : ℝ) / (σ : ℝ) = 1 := by
    rw [← vfista_t_sq_eq_ratio (Lf := Lf) (σ := σ), ht]
    norm_num
  have hLf_eq_sigma : (Lf : ℝ) = (σ : ℝ) := by
    have hσ_ne : (σ : ℝ) ≠ 0 := (PosReal.coe_pos σ).ne'
    field_simp [hσ_ne] at hratio
    linarith
  have hgap_nonneg :
      0 ≤ ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (n + 1))).toReal - FOpt := by
    have hgapE :
        0 ≤ (f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (n + 1)) - (FOpt : EReal) :=
      vfista_objective_gap_nonneg hproblem (n + 1)
    rw [← vfista_objective_gap_eq_coe_sub_optimal_value_of_mem_effective_domain
      (x := (@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (n + 1)) hxsucc_eff] at hgapE
    exact EReal.coe_nonneg.mp hgapE
  have hprox :
      ((Lf : ℝ) / 2) * ‖xStar - (@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (n + 1)‖ ^ (2 : ℕ) ≤
        FOpt - ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (n + 1))).toReal := by
    -- isolate the `t = 1` coefficient collapse before comparing the gap and
    -- the nonnegative quadratic term.
    rw [hxStar_toReal] at hprox0
    simpa [hLf_eq_sigma] using hprox0
  have hvalue :
      ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (n + 1))).toReal = FOpt := by
    have hquad_nonneg :
        0 ≤ ((Lf : ℝ) / 2) * ‖xStar - (@vfista_x E _ _ _ f g hproblem.g_proper
          ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (n + 1)‖ ^ (2 : ℕ) := by
      have hLf_half_nonneg : 0 ≤ ((Lf : ℝ) / 2) := by
        nlinarith [PosReal.coe_pos Lf]
      exact mul_nonneg hLf_half_nonneg (by positivity)
    nlinarith
  have hxsucc_obj :
      (f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (n + 1)) = (((((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (n + 1))).toReal : ℝ)) : EReal) := by
    rw [vfista_objective_eq_real_of_mem_effective_domain (x := (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (n + 1)) hxsucc_eff,
      EReal.toReal_coe]
  -- Convert the finite-value identity back to the theorem surface.
  rw [hxsucc_obj, hvalue]

/-- For a fast proximal-gradient problem with a `σ`-strongly convex smooth term and optimizer
`xStar`, the V-FISTA objective gap is bounded by `(1 - 1 / √κ)^k` times the initial
gap plus the initial quadratic distance term inside the product, where `κ = Lf / σ`. -/
theorem vfista_objective_gap_le_geometric
    (hstrong : StrongConvexOn Set.univ (σ : ℝ) f)
    (hxStar : xStar ∈ XStar) (k : ℕ) :
    (f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) - (FOpt : EReal) ≤
      (((1 - 1 / Real.sqrt (condition_number (toNNReal Lf) σ)) ^ k : ℝ) : EReal) *
        (((f.toEReal + g) x0 - (FOpt : EReal)) +
          ((((σ : ℝ) / 2) * ‖x0 - xStar‖ ^ (2 : ℕ) : ℝ) : EReal)) := by
  by_cases hsub : Subsingleton E
  · have hx0_eq : x0 = xStar := @Subsingleton.elim E hsub _ _
    have hxk_eq : (@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k = xStar := @Subsingleton.elim E hsub _ _
    have hxStar_value :
        (f.toEReal + g) xStar = (FOpt : EReal) :=
      vfista_objective_eq_optimal_value_of_mem_optimal_set hproblem hxStar
    -- In the subsingleton branch every point equals `x*`, so both the initial energy and the
    -- current objective gap vanish.
    rw [hxk_eq, hx0_eq]
    simp [hxStar_value]
  ·
    -- Local instance justification (proof-local temporary data): the curvature comparison requires nontriviality in this branch.
    letI : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    -- Local instance justification (proof-local temporary data): the explicit problem proof supplies properness for finite-value transport.
    letI : IsProperExtendedRealFunction g := hproblem.g_proper
    -- Local instance justification (proof-local temporary data): iterate feasibility uses lower semicontinuity to form the proximal step.
    letI : Fact (LowerSemicontinuous g) := ⟨hproblem.g_closed⟩
    -- Local instance justification (proof-local temporary data): the energy and zero-factor cases use convexity of the regularizer in the proximal step.
    letI : Fact (is_convex_function g) := ⟨hproblem.g_convex⟩
    by_cases hx0 : x0 ∈ effective_domain g
    · let vR : ℕ → ℝ := fun n ↦ ((f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
      ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) n)).toReal - FOpt
      let ER : ℕ → ℝ := fun n ↦
        vR n +
          ((σ : ℝ) / 2) *
            ‖@vfista_residual_to_optimum
                E _ _ _ f g Lf σ x0 _ _ _ xStar n‖ ^ (2 : ℕ)
      have hxk : (@vfista_x E _ _ _ f g hproblem.g_proper
        ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k ∈ effective_domain g :=
        vfista_iterate_mem_effective_domain_of_initial (hproblem := hproblem) hx0 k
      have hdrop :
          vR k ≤ ER k := by
        -- Drop the nonnegative residual term from the completed energy.
        have hres_nonneg :
            0 ≤
              ((σ : ℝ) / 2) *
                ‖@vfista_residual_to_optimum
                    E _ _ _ f g Lf σ x0 _ _ _ xStar k‖ ^ (2 : ℕ) := by
          have hσ_half_nonneg : 0 ≤ ((σ : ℝ) / 2) := by
            nlinarith [PosReal.coe_pos σ]
          exact mul_nonneg hσ_half_nonneg (by positivity)
        dsimp [ER, vR]
        linarith
      have hgeomk :
          ER k ≤ (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) ^ k * ER 0 := by
        -- Specialize the iterated contraction at the target index `k`.
        simpa [ER, vR] using
          (vfista_real_lyapunov_energy_le_geometric
            hproblem hproblem hstrong hx0 hxStar k)
      have hvR_le :
          vR k ≤ (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) ^ k * ER 0 :=
        le_trans hdrop hgeomk
      have hcast :
          (((vR k : ℝ)) : EReal) ≤
            ((((1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) ^ k * ER 0 : ℝ)) : EReal) :=
        EReal.coe_le_coe_iff.mpr hvR_le
      have hsurface :
          ((((1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) ^ k * ER 0 : ℝ)) : EReal) =
            (((1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ))) ^ k : ℝ) : EReal) *
              (((f.toEReal + g) x0 - (FOpt : EReal)) +
                ((((σ : ℝ) / 2) * ‖x0 - xStar‖ ^ (2 : ℕ) : ℝ) : EReal)) := by
        -- Repackage the initial completed energy as the theorem's extended-real right-hand side.
        rw [EReal.coe_mul]
        congr 1
        simpa [ER, vR, vfista_residual_to_optimum] using
          (vfista_initial_energy_surface_bridge (xStar := xStar) hx0)
      -- Rewrite the finite iterate gap into its real representative and close by the geometric
      -- bound on the completed Lyapunov energy.
      rw [← vfista_objective_gap_eq_coe_sub_optimal_value_of_mem_effective_domain
        (x := (@vfista_x E _ _ _ f g hproblem.g_proper ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) k) hxk]
      exact hsurface ▸ hcast
    · have hg_top : g x0 = ⊤ := by
        by_contra hg_top
        exact hx0 <| mem_effective_domain.mpr <| lt_top_iff_ne_top.mpr hg_top
      have hFx0_top : (f.toEReal + g) x0 = ⊤ := by
        rw [Pi.add_apply, Function.toEReal, hg_top]
        simp
      have hinitial_top :
          ((f.toEReal + g) x0 - (FOpt : EReal)) +
              ((((σ : ℝ) / 2) * ‖x0 - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) = ⊤ := by
        -- The infeasible initial point makes the theorem's source term infinite.
        rw [hFx0_top]
        rw [EReal.top_sub_coe]
        rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      cases k with
      | zero =>
          -- At the initial index, the theorem surface already has `F x0 = ⊤` on both sides.
          rw [vfista_x_zero, hFx0_top, pow_zero, EReal.coe_one, one_mul]
          rw [EReal.top_sub_coe]
          rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      | succ n =>
          by_cases ht : (Real.sqrt (condition_number (toNNReal Lf) σ)) = 1
          · have hxsucc_value :
              (f.toEReal + g) ((@vfista_x E _ _ _ f g hproblem.g_proper
                ⟨hproblem.g_closed⟩ ⟨hproblem.g_convex⟩ x0 Lf σ) (n + 1)) = (FOpt : EReal) :=
              vfista_positive_iterate_eq_optimal_value_of_t_eq_one
                hproblem hproblem hstrong ht hxStar n
            have hcoeff_zero :
                ((1 - 1 / Real.sqrt (condition_number (toNNReal Lf) σ)) ^ (n + 1) : ℝ) = 0 := by
              rw [ht]
              simp
            -- When `t = 1`, the geometric factor is zero at every positive index.
            rw [hxsucc_value]
            rw [hcoeff_zero]
            simp
          · have ht_one_lt : (1 : ℝ) < (Real.sqrt (condition_number (toNNReal Lf) σ)) :=
              lt_of_le_of_ne (vfista_t_one_le hproblem hstrong) (Ne.symm ht)
            have ht_pos : 0 < (Real.sqrt (condition_number (toNNReal Lf) σ)) := lt_trans zero_lt_one ht_one_lt
            have hbase_pos : 0 < 1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ)) := by
              have hrecip_lt : 1 / (Real.sqrt (condition_number (toNNReal Lf) σ)) < (1 : ℝ) := by
                simpa [one_div] using inv_lt_one_of_one_lt₀ ht_one_lt
              linarith
            have hcoeff_pos :
                0 < (1 - 1 / (Real.sqrt (condition_number (toNNReal Lf) σ)) : ℝ) ^ (n + 1) :=
              pow_pos hbase_pos (n + 1)
            -- For `t > 1`, the geometric coefficient is strictly positive, so multiplying by the
            -- infinite initial energy leaves the right-hand side equal to `⊤`.
            rw [hinitial_top, EReal.coe_mul_top_of_pos hcoeff_pos]
            exact le_top

end

end
