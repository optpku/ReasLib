/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Order.WeightedPotential
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
public import ReasLib.Analysis.Convex.FirstOrder
public import ReasLib.Lean.PrivateAccess
public import ReasLib.Optimization.Proximal.RealValued.Optimality
public import ReasLib.Optimization.Algorithms.ProximalGradient.Descent
public import ReasLib.Optimization.Problems.ConvexCompositeSmooth
public import ReasLib.Optimization.BestValue
import ReasLib.Optimization.Algorithms.ProximalGradient.Lipschitz
import ReasLib.Optimization.Algorithms.ProximalGradient.CurvatureModel
import ReasLib.Optimization.Algorithms.ProximalGradient.ERealDescent
import ReasLib.Optimization.Optimality.CompositeObjective

/-!
# Rates for convex proximal gradient

For a convex composite objective, the one-step objective comparison telescopes to an
inverse-iteration gap bound. The module gives explicit fixed-step accuracy guarantees and
extends the value analysis to extended-real penalties with constant curvature or the
least admissible B2 backtracking curvature.

Sufficient decrease also controls the best gradient-mapping norm over a finite prefix.
Under a constant step rule the mapping norms are nonincreasing, giving a bound at the
current iterate.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section
noncomputable section

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f h : E → ℝ} {L : NNReal}

/-- For convex real-valued summands, a fixed proximal-gradient step of size `a > 0`
with `L * a ≤ 1` bounds the objective at iterate `k + 1` relative to any
comparison point by the squared initial distance divided by `2 * (k + 1) * a`. -/
theorem is_l_smooth_on.proximal_gradient_rate (hf:is_l_smooth_on f univ L)
    (hfc:ConvexOn ℝ univ f) (hhc:ConvexOn ℝ univ h) {a:ℝ} (ha:0<a)
    (hstep:(L:ℝ)*a ≤ 1) {x:ℕ→E}
    (hupdate:∀k,x (k+1) ∈ prox[(a • h).toEReal] (x k-a • gradient f (x k)))
    (k:ℕ) (z:E) :
    (f (x (k+1))+h (x (k+1)))-(f z+h z)  ≤  1/(2*((k:ℝ)+1)*a)*‖x 0-z‖^2 := by
  let u := fun i:ℕ => (f (x (i+1))+h (x (i+1)))-(f z+h z)
  let V := fun i:ℕ => ‖x i-z‖^2
  have hmono : Antitone (fun i=>f (x i)+h (x i)) := antitone_nat_of_succ_le (fun i=>by
    have hp := hf.proximal_gradient_step_potential hfc hhc ha.le (hupdate i) (x i)
    simp only [sub_self,norm_zero,zero_pow (by decide : 2≠0),zero_sub] at hp
    have hr := mul_nonneg (sub_nonneg.mpr hstep) (sq_nonneg ‖x (i+1)-x i‖)
    nlinarith [sq_nonneg ‖x (i+1)-x i‖])
  have hu : Antitone u := by
    intro i j hij
    exact sub_le_sub_right (hmono (Nat.add_le_add_right hij 1)) (f z+h z)
  have hp (i:ℕ) : 2*a*u i ≤ V i-V (i+1) := by
    have ht := hf.proximal_gradient_step_potential hfc hhc ha.le (hupdate i) z
    have hr := mul_nonneg (sub_nonneg.mpr hstep) (sq_nonneg ‖x (i+1)-x i‖)
    dsimp [u,V]
    linarith
  have h := hu.le_div_mul_succ_of_mul_le_sub (show 0 < 2 * a by positivity) k
    (fun i _ => hp i) (sq_nonneg ‖x (k + 1) - z‖)
  have hden : 2 * a * ((k : ℝ) + 1) = 2 * ((k : ℝ) + 1) * a := by ring
  rw [hden] at h
  simpa only [u, V, div_eq_mul_inv, one_div, one_mul, mul_comm] using h

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f h : E → ℝ} {L : NNReal}
variable [CompleteSpace E]

/-- Convex PG has a nonnegative objective gap bounded by the explicit `1/(2ak)`
constant at every positive iterate. No value or primal convergence is assumed. -/
theorem is_l_smooth_on.proximal_gradient_gap_bounds
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {x : ℕ → E} {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (hx : ∀ n, x (n+1) ∈ prox[(a • h).toEReal] (x n-a • gradient f (x n)))
    {z : E} (hz : IsMinOn (f+h) univ z) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ (f (x k)+h (x k))-(f z+h z) ∧
      (f (x k)+h (x k))-(f z+h z) ≤ ‖x 0-z‖^2/(2*a*(k : ℝ)) := by
  refine ⟨sub_nonneg.mpr (hz (mem_univ _)), ?_⟩
  cases k with
  | zero => omega
  | succ n =>
    exact (hf.proximal_gradient_rate hc hh ha hstep hx n z).trans_eq (by
      simp only [Nat.cast_succ, div_eq_mul_inv, mul_inv_rev, one_mul]
      ring)

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f h : E → ℝ} {L : NNReal}
variable [CompleteSpace E]

/-- The standard PG step `1/L` has the explicit `L/(2k)` gap coefficient. -/
theorem is_l_smooth_on.proximal_gradient_inverse_smoothness_gap_bounds
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    (hL : 0 < L) {x : ℕ → E}
    (hx : ∀ n, x (n+1) ∈ prox[((1/(L : ℝ)) • h).toEReal]
      (x n-(1/(L : ℝ)) • gradient f (x n)))
    {z : E} (hz : IsMinOn (f+h) univ z) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ (f (x k)+h (x k))-(f z+h z) ∧
      (f (x k)+h (x k))-(f z+h z) ≤ (L : ℝ)*‖x 0-z‖^2/(2*(k : ℝ)) := by
  have hLr : (0 : ℝ) < L := hL
  have hr := hf.proximal_gradient_gap_bounds hc hh (one_div_pos.mpr hLr)
    (by simp [div_eq_mul_inv, ne_of_gt hLr]) hx hz hk
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  exact ⟨hr.1, hr.2.trans_eq (by field_simp [ne_of_gt hLr, hk0])⟩

end

section
open Set Filter Topology InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f h : E → ℝ} {L : NNReal}
variable [CompleteSpace E]

/-- A finite iteration budget gives an explicit convex-PG accuracy guarantee. -/
theorem is_l_smooth_on.proximal_gradient_gap_le_of_iteration_budget
    (hf : is_l_smooth_on f univ L) (hc : ConvexOn ℝ univ f) (hh : ConvexOn ℝ univ h)
    {x : ℕ → E} {a : ℝ} (ha : 0 < a) (hstep : (L : ℝ)*a ≤ 1)
    (hx : ∀ n, x (n+1) ∈ prox[(a • h).toEReal] (x n-a • gradient f (x n)))
    {z : E} (hz : IsMinOn (f+h) univ z) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hbudget : ‖x 0-z‖^2 ≤ 2*a*(k : ℝ)*ε) :
    0 ≤ (f (x k)+h (x k))-(f z+h z) ∧
      (f (x k)+h (x k))-(f z+h z) ≤ ε := by
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hr := hf.proximal_gradient_gap_bounds hc hh ha hstep hx hz hk
  refine ⟨hr.1, hr.2.trans ?_⟩
  apply (div_le_iff₀ (show 0 < 2*a*(k : ℝ) by positivity)).mpr
  simpa only [mul_comm] using hbudget

end

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
variable [hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf]
variable {α : ℝ} {x : ℕ → E} {L : ℕ → PosReal} {xStar : E}

include hproblem

/-- Every successor of a proximal-gradient trajectory lies in the effective domain of `g`,
since it is the value of the proximal-gradient operator at the preceding iterate. -/
lemma proximalGradientPositiveIterate_memEffectiveDomainG
    (htraj : is_proximal_gradient_trajectory f g x L)
    (k : ℕ) :
    x (k + 1) ∈ effective_domain g := by
  let xk := proximal_gradient_trajectory_iterate htraj k
  rw [@proximal_gradient_trajectory_succ_eq_operator E _ _ _ f g
    hproblem.g_proper hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact x L htraj k]
  exact @prox_grad_operator_mem_effective_domain_g E _ _ _ f g
    hproblem.g_proper hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact (L k) xk

/-- For a proximal-gradient trajectory using the constant or least-accepted B2 schedule,
the objective gap at the successor, normalized by `α * Lf`, is bounded by half the decrease
in squared distance to any optimizer. -/
lemma proximalGradientOneStepGapDivLeDistSqDrop
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceSublinearRateStepsizeRule x L htraj α)
    (hxStar : xStar ∈ XStar)
    (n : ℕ) :
    (((f + g) (x (n + 1))).toReal - FOpt) / (α * (Lf : ℝ)) ≤
      (‖xStar - x n‖ ^ (2 : ℕ) - ‖xStar - x (n + 1)‖ ^ (2 : ℕ)) / 2 := by
  let xn := proximal_gradient_trajectory_iterate htraj n
  have hcanon :
      hproblem.SublinearRateStepsizeRule x L htraj α :=
    sourceSublinearRateRule_sublinearRateStepsizeRule htraj hrule
  have hα_pos : 0 < α :=
    hproblem.sublinearRateStepsizeRule_alpha_pos hcanon
  have hLf_pos : 0 < (Lf : ℝ) :=
    hproblem.sublinearRateStepsizeRule_lf_pos hcanon
  have hαLf_pos : 0 < α * (Lf : ℝ) := mul_pos hα_pos hLf_pos
  have haccepts :
      @proximal_gradient_backtracking_B2_accepts E _ _ _ f g
        hproblem.g_proper hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact (L n) xn := by
    -- The source-faithful rule still gives the accepted upper-model inequality at iteration `n`.
    exact
      @proximal_gradient_constant_or_backtracking_B2_stepsize_accepts E _ _ _ f g Lf
        hproblem.g_proper hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact
        hproblem.f_ne_bot
        hproblem.f_effective_domain_convex
        hproblem.g_effective_domain_subset_interior_f_effective_domain
        hproblem.f_toReal_smooth_on_interior_effective_domain
        x L htraj
        (sourceSublinearRateRule_constantOrBacktrackingB2 htraj hrule)
        n
  have hFxStar :
      (f + g) xStar = (FOpt : EReal) :=
    hproblem.objective_eq_optimalValue_of_mem_optimalSet hxStar
  have hxStar_eff_g :
      xStar ∈ effective_domain g := by
    have hg_ne_top : g xStar ≠ ⊤ := by
      intro hg_top
      have htop : (f + g) xStar = ⊤ := by
        calc
          (f + g) xStar = f xStar + g xStar := by rfl
          _ = f xStar + ⊤ := by rw [hg_top]
          _ = ⊤ := EReal.add_top_of_ne_bot (hproblem.f_ne_bot xStar)
      rw [htop] at hFxStar
      exact EReal.coe_ne_top FOpt hFxStar.symm
    exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hg_ne_top)
  have hxStar_eff_f :
      xStar ∈ effective_domain f := by
    exact
      interior_subset
        (hproblem.g_effective_domain_subset_interior_f_effective_domain hxStar_eff_g)
  have hxsucc_g :
      x (n + 1) ∈ effective_domain g := by
    exact proximalGradientPositiveIterate_memEffectiveDomainG (hproblem := hproblem) htraj n
  have hsucc := @proximal_gradient_trajectory_succ_eq_operator E _ _ _ f g
    hproblem.g_proper hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact x L htraj n
  have hfund :
      (f + g) xStar - (f + g) (x (n + 1)) ≥
        (((((L n : ℝ) / 2) * ‖xStar - x (n + 1)‖ ^ (2 : ℕ) -
            ((L n : ℝ) / 2) * ‖xStar - x n‖ ^ (2 : ℕ) : ℝ)) : EReal) +
          ℓ[f, xStar, xn] := by
    -- Apply the accepted-model inequality at the optimizer and the current iterate.
    simpa [xn, hsucc] using!
      (@fundamental_prox_grad_inequality E _ _ _ f g
        hproblem.g_proper hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact
        xStar
        xn
        (L n)
        haccepts)
  have hdefect_nonneg :
      (0 : EReal) ≤ ℓ[f, xStar, xn] := by
    -- Convexity lets us drop the linearization defect from the one-step inequality.
    simpa [xn] using
      convexLinearizationDefect_nonneg
        (hproblem := hproblem)
        hxStar_eff_f
        xn
  have hstepE :
      (((((L n : ℝ) / 2) * ‖xStar - x (n + 1)‖ ^ (2 : ℕ) -
          ((L n : ℝ) / 2) * ‖xStar - x n‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
        (f + g) xStar - (f + g) (x (n + 1)) := by
    have hbase :
        (((((L n : ℝ) / 2) * ‖xStar - x (n + 1)‖ ^ (2 : ℕ) -
            ((L n : ℝ) / 2) * ‖xStar - x n‖ ^ (2 : ℕ) : ℝ)) : EReal) ≤
          (((((L n : ℝ) / 2) * ‖xStar - x (n + 1)‖ ^ (2 : ℕ) -
              ((L n : ℝ) / 2) * ‖xStar - x n‖ ^ (2 : ℕ) : ℝ)) : EReal) +
            ℓ[f, xStar, xn] := by
      exact le_add_of_nonneg_right hdefect_nonneg
    exact le_trans hbase hfund
  have hxsucc_value :
      (f + g) (x (n + 1)) = (((((f + g) (x (n + 1))).toReal : ℝ)) : EReal) := by
    rw [IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g
      (hproblem := hproblem) hxsucc_g, EReal.toReal_coe]
  have hstep_real :
      ((L n : ℝ) / 2) * ‖xStar - x (n + 1)‖ ^ (2 : ℕ) -
          ((L n : ℝ) / 2) * ‖xStar - x n‖ ^ (2 : ℕ) ≤
        FOpt - ((f + g) (x (n + 1))).toReal := by
    rw [hFxStar, hxsucc_value] at hstepE
    exact EReal.coe_le_coe_iff.mp (by simpa [EReal.coe_sub] using hstepE)
  have hgap_nonneg :
      0 ≤ ((f + g) (x (n + 1))).toReal - FOpt := by
    exact sub_nonneg.mpr (toReal_ge_FOpt_of_memEffectiveDomainG (hproblem := hproblem) hxsucc_g)
  have hgap_drop :
      ((f + g) (x (n + 1))).toReal - FOpt ≤
        ((L n : ℝ) / 2) *
          (‖xStar - x n‖ ^ (2 : ℕ) - ‖xStar - x (n + 1)‖ ^ (2 : ℕ)) := by
    nlinarith
  have hdrop_nonneg :
      0 ≤ ‖xStar - x n‖ ^ (2 : ℕ) - ‖xStar - x (n + 1)‖ ^ (2 : ℕ) := by
    have hprod_nonneg :
        0 ≤
          ((L n : ℝ) / 2) *
            (‖xStar - x n‖ ^ (2 : ℕ) - ‖xStar - x (n + 1)‖ ^ (2 : ℕ)) := by
      linarith
    have hhalf_pos : 0 < (L n : ℝ) / 2 := by
      exact div_pos (L n).2 (by norm_num)
    by_contra hdrop_neg
    have hprod_neg :
        ((L n : ℝ) / 2) *
            (‖xStar - x n‖ ^ (2 : ℕ) - ‖xStar - x (n + 1)‖ ^ (2 : ℕ)) < 0 := by
      exact mul_neg_of_pos_of_neg hhalf_pos (lt_of_not_ge hdrop_neg)
    linarith
  have hcoeff_le :
      ((L n : ℝ) / 2) ≤ (α * (Lf : ℝ)) / 2 := by
    nlinarith [sourceSublinearRateRule_stepsizeBound htraj hrule n]
  have huniform_gap :
      ((f + g) (x (n + 1))).toReal - FOpt ≤
        ((α * (Lf : ℝ)) / 2) *
          (‖xStar - x n‖ ^ (2 : ℕ) - ‖xStar - x (n + 1)‖ ^ (2 : ℕ)) := by
    have hscaled :
        ((L n : ℝ) / 2) *
            (‖xStar - x n‖ ^ (2 : ℕ) - ‖xStar - x (n + 1)‖ ^ (2 : ℕ)) ≤
          ((α * (Lf : ℝ)) / 2) *
            (‖xStar - x n‖ ^ (2 : ℕ) - ‖xStar - x (n + 1)‖ ^ (2 : ℕ)) := by
      exact mul_le_mul_of_nonneg_right hcoeff_le hdrop_nonneg
    exact le_trans hgap_drop hscaled
  -- Clear the positive factor `α L_f` to reach the normalized real form of the source estimate.
  exact (div_le_iff₀ hαLf_pos).2 (by
    nlinarith [huniform_gap])

/-- Along a proximal-gradient trajectory with the constant or least-accepted B2 schedule,
the sum of successor gaps normalized by `α * Lf` over a finite prefix is bounded by
half the initial squared distance to any optimizer. -/
lemma proximalGradientRealPrefixTelescope
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceSublinearRateStepsizeRule x L htraj α)
    (hxStar : xStar ∈ XStar)
    (K : ℕ) :
    Finset.sum (Finset.range (K + 1))
      (fun i ↦ (((f + g) (x (i + 1))).toReal - FOpt) / (α * (Lf : ℝ))) ≤
      ‖x 0 - xStar‖ ^ (2 : ℕ) / 2 := by
  let φ : ℕ → ℝ := fun i ↦ ‖xStar - x i‖ ^ (2 : ℕ)
  have hsum :
      Finset.sum (Finset.range (K + 1))
          (fun i ↦ (((f + g) (x (i + 1))).toReal - FOpt) / (α * (Lf : ℝ))) ≤
        Finset.sum (Finset.range (K + 1)) (fun i ↦ (φ i - φ (i + 1)) / 2) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    simpa [φ] using proximalGradientOneStepGapDivLeDistSqDrop htraj hrule hxStar i
  have htel :
      Finset.sum (Finset.range (K + 1)) (fun i ↦ (φ i - φ (i + 1)) / 2) =
        (φ 0 - φ (K + 1)) / 2 := by
    calc
      Finset.sum (Finset.range (K + 1)) (fun i ↦ (φ i - φ (i + 1)) / 2) =
          (Finset.sum (Finset.range (K + 1)) (fun i ↦ φ i - φ (i + 1))) / 2 := by
            calc
              Finset.sum (Finset.range (K + 1)) (fun i ↦ (φ i - φ (i + 1)) / 2) =
                  Finset.sum (Finset.range (K + 1))
                    (fun i ↦ (φ i - φ (i + 1)) * (1 / 2 : ℝ)) := by
                      simp [div_eq_mul_inv]
              _ = (Finset.sum (Finset.range (K + 1)) (fun i ↦ φ i - φ (i + 1))) *
                    (1 / 2 : ℝ) := by
                      rw [Finset.sum_mul]
              _ = (Finset.sum (Finset.range (K + 1)) (fun i ↦ φ i - φ (i + 1))) / 2 := by
                    simp [div_eq_mul_inv]
      _ = (φ 0 - φ (K + 1)) / 2 := by
        rw [Finset.sum_range_sub' φ (K + 1)]
  have hterminal_nonneg : 0 ≤ φ (K + 1) := by
    positivity
  have hdrop_terminal :
      (φ 0 - φ (K + 1)) / 2 ≤ φ 0 / 2 := by
    nlinarith
  exact le_trans hsum <| by
    rw [htel]
    simpa [φ, norm_sub_rev] using hdrop_terminal

/-- For a convex composite proximal-gradient trajectory with constant curvature `Lf` or
least-accepted B2 backtracking, the extended-real objective gap at every positive index
`k` is at most `α * Lf * ‖x 0 - xStar‖² / (2 * k)` for any optimizer `xStar`. -/
theorem proximal_gradient_convex_objective_gap_le
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceSublinearRateStepsizeRule x L htraj α)
    (hxStar : xStar ∈ XStar)
    (k : ℕ) (hk : 1 ≤ k) :
    (f + g) (x k) - (FOpt : EReal) ≤
      ((α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) / (2 * (k : ℝ)) : ℝ) : EReal) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hk
  suffices
      (f + g) (x (K + 1)) - (FOpt : EReal) ≤
        ((α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) / (2 * ((K + 1 : ℕ) : ℝ)) : ℝ) : EReal) by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
  have hcanon :
      hproblem.SublinearRateStepsizeRule x L htraj α :=
    sourceSublinearRateRule_sublinearRateStepsizeRule htraj hrule
  have hα_pos : 0 < α :=
    hproblem.sublinearRateStepsizeRule_alpha_pos hcanon
  have hLf_pos : 0 < (Lf : ℝ) :=
    hproblem.sublinearRateStepsizeRule_lf_pos hcanon
  have hαLf_pos : 0 < α * (Lf : ℝ) := mul_pos hα_pos hLf_pos
  have hbase_rule :
      hproblem.ConstantOrBacktrackingB2StepsizeRule x L htraj :=
    sourceSublinearRateRule_constantOrBacktrackingB2 htraj hrule
  have hanti : Antitone (fun n ↦ (f + g) (x n)) := by
    refine antitone_nat_of_succ_le ?_
    intro n
    have hdiff : is_differentiable_at f (x n) := by
      exact
        is_differentiable_at_of_mem_interior_effective_domain hproblem.f_ne_bot
          hproblem.f_toReal_smooth_on_interior_effective_domain
          (proximal_gradient_trajectory_mem_interior_effective_domain htraj n)
    have hmodel :
        f (x (n + 1)) ≤
          (((f (x n)).toReal +
              inner ℝ (∇ (fun y ↦ (f y).toReal) (x n)) (x (n + 1) - x n) +
              ((L n : ℝ) / 2) * ‖x (n + 1) - x n‖ ^ (2 : ℕ) : ℝ) : EReal) := by
      exact hproblem.upper_model_of_constantOrBacktrackingB2Rule htraj hbase_rule n
    exact composite_model_objective_monotone_of_upper_model htraj n hdiff hmodel
  have hprefix :=
    proximalGradientRealPrefixTelescope htraj hrule hxStar K
  have objectiveEqCoeToReal :
      ∀ {z : E}, z ∈ effective_domain g →
        (f + g) z = (((((f + g) z).toReal : ℝ)) : EReal) := by
    intro z hz
    rw [IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g
      (hproblem := hproblem) hz, EReal.toReal_coe]
  have hK_eff :
      x (K + 1) ∈ effective_domain g :=
    proximalGradientPositiveIterate_memEffectiveDomainG (hproblem := hproblem) htraj K
  have hsum_lower :
      Finset.sum (Finset.range (K + 1))
          (fun _ ↦ (((f + g) (x (K + 1))).toReal - FOpt) / (α * (Lf : ℝ))) ≤
        Finset.sum (Finset.range (K + 1))
          (fun i ↦ (((f + g) (x (i + 1))).toReal - FOpt) / (α * (Lf : ℝ))) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have hi_le : i + 1 ≤ K + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hi_eff :
        x (i + 1) ∈ effective_domain g :=
      proximalGradientPositiveIterate_memEffectiveDomainG (hproblem := hproblem) htraj i
    have hmonoE : (f + g) (x (K + 1)) ≤ (f + g) (x (i + 1)) := hanti hi_le
    have hmono_real :
        ((f + g) (x (K + 1))).toReal ≤ ((f + g) (x (i + 1))).toReal := by
      rw [objectiveEqCoeToReal hK_eff, objectiveEqCoeToReal hi_eff] at hmonoE
      exact EReal.coe_le_coe_iff.mp hmonoE
    have hgap_real :
        ((f + g) (x (K + 1))).toReal - FOpt ≤ ((f + g) (x (i + 1))).toReal - FOpt := by
      exact sub_le_sub_right hmono_real FOpt
    exact (div_le_div_iff_of_pos_right hαLf_pos).2 hgap_real
  have hsum_const :
      Finset.sum (Finset.range (K + 1))
          (fun _ ↦ (((f + g) (x (K + 1))).toReal - FOpt) / (α * (Lf : ℝ))) =
        (K + 1 : ℝ) * ((((f + g) (x (K + 1))).toReal - FOpt) / (α * (Lf : ℝ))) := by
    simp [nsmul_eq_mul]
  have havg_bound :
      (K + 1 : ℝ) * ((((f + g) (x (K + 1))).toReal - FOpt) / (α * (Lf : ℝ))) ≤
        ‖x 0 - xStar‖ ^ (2 : ℕ) / 2 := by
    calc
      (K + 1 : ℝ) * ((((f + g) (x (K + 1))).toReal - FOpt) / (α * (Lf : ℝ))) =
          Finset.sum (Finset.range (K + 1))
            (fun _ ↦ (((f + g) (x (K + 1))).toReal - FOpt) / (α * (Lf : ℝ))) := by
              symm
              exact hsum_const
      _ ≤ Finset.sum (Finset.range (K + 1))
            (fun i ↦ (((f + g) (x (i + 1))).toReal - FOpt) / (α * (Lf : ℝ))) := hsum_lower
      _ ≤ ‖x 0 - xStar‖ ^ (2 : ℕ) / 2 := hprefix
  have hK1_pos : 0 < (K + 1 : ℝ) := by
    positivity
  have hnormalized :
      (((f + g) (x (K + 1))).toReal - FOpt) / (α * (Lf : ℝ)) ≤
        ‖x 0 - xStar‖ ^ (2 : ℕ) / (2 * (K + 1 : ℝ)) := by
    have htmp :
        (((f + g) (x (K + 1))).toReal - FOpt) / (α * (Lf : ℝ)) ≤
          (‖x 0 - xStar‖ ^ (2 : ℕ) / 2) / (K + 1 : ℝ) := by
      exact (le_div_iff₀ hK1_pos).2 <| by
        simpa [mul_assoc, mul_left_comm, mul_comm] using havg_bound
    have hrewrite :
        (‖x 0 - xStar‖ ^ (2 : ℕ) / 2) / (K + 1 : ℝ) =
          ‖x 0 - xStar‖ ^ (2 : ℕ) / (2 * (K + 1 : ℝ)) := by
      field_simp [hK1_pos.ne']
    rw [hrewrite] at htmp
    exact htmp
  have hreal :
      ((f + g) (x (K + 1))).toReal - FOpt ≤
        α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) / (2 * (K + 1 : ℝ)) := by
    have hscaled :
        ((f + g) (x (K + 1))).toReal - FOpt ≤
          (‖x 0 - xStar‖ ^ (2 : ℕ) / (2 * (K + 1 : ℝ))) * (α * (Lf : ℝ)) :=
      (div_le_iff₀ hαLf_pos).1 hnormalized
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscaled
  -- Convert the final real estimate back to the public `EReal` objective-gap statement.
  rw [← objectiveMinusFOpt_eq_coe_sub_toReal_of_memEffectiveDomainG
    (hproblem := hproblem) hK_eff]
  simpa [Nat.cast_add, Nat.cast_one, mul_assoc, mul_left_comm, mul_comm] using
    (EReal.coe_le_coe_iff.mpr hreal)

/-- At a positive natural index, a convex composite proximal-gradient trajectory with
the constant or least-accepted B2 schedule has objective gap bounded by
`α * Lf * ‖x 0 - xStar‖² / (2 * k)` for any optimizer `xStar`. -/
lemma proximal_gradient_convex_objective_gap_le_at_pnat
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceSublinearRateStepsizeRule x L htraj α)
    (hxStar : xStar ∈ XStar)
    (k : ℕ+) :
    (f + g) (x k) - (FOpt : EReal) ≤
      ((α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) / (2 * (k : ℝ)) : ℝ) : EReal) := by
  simpa using
    proximal_gradient_convex_objective_gap_le htraj hrule hxStar k k.property

/-- A convex composite proximal-gradient trajectory using constant curvature `Lf` or
least-accepted B2 backtracking has extended-real objective gap at most `ε` at every index
`k ≥ ⌈α * Lf * R² / (2 * ε)⌉`, where `R` bounds the initial distance to an optimizer. -/
theorem proximal_gradient_convex_objective_gap_le_of_ceiling_iteration_bound
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceSublinearRateStepsizeRule x L htraj α)
    (hxStar : xStar ∈ XStar)
    (ε : PosReal) (R : ℝ) (hR : ‖x 0 - xStar‖ ≤ R)
    (k : ℕ)
    (hiter : Nat.ceil (α * (Lf : ℝ) * R ^ (2 : ℕ) / (2 * (ε : ℝ))) ≤ k) :
    (f + g) (x k) - (FOpt : EReal) ≤ ((ε : ℝ) : EReal) := by
  have hLf_pos : 0 < (Lf : ℝ) := by
    exact hproblem.sublinearRateStepsizeRule_lf_pos
      (sourceSublinearRateRule_sublinearRateStepsizeRule htraj hrule)
  have hα_pos : 0 < α := by
    exact hproblem.sublinearRateStepsizeRule_alpha_pos
      (sourceSublinearRateRule_sublinearRateStepsizeRule htraj hrule)
  have hαLf_pos : 0 < α * (Lf : ℝ) := mul_pos hα_pos hLf_pos
  by_cases hk : k = 0
  · subst hk
    have hq_nonpos :
        α * (Lf : ℝ) * R ^ (2 : ℕ) / (2 * (ε : ℝ)) ≤ (0 : ℝ) := by
      simpa using (Nat.le_of_ceil_le hiter : _ ≤ ((0 : ℕ) : ℝ))
    have hden_eps_pos : (0 : ℝ) < 2 * (ε : ℝ) := by
      exact mul_pos (by norm_num) ε.prop
    have hnum_nonpos : α * (Lf : ℝ) * R ^ (2 : ℕ) ≤ ((0 : ℕ) : ℝ) := by
      simpa using (div_le_iff₀ hden_eps_pos).1 hq_nonpos
    have hR_sq_nonneg : 0 ≤ R ^ (2 : ℕ) := by positivity
    have hR_sq_nonpos : R ^ (2 : ℕ) ≤ 0 := by
      by_contra hR_sq_pos
      have hnum_pos : ((0 : ℕ) : ℝ) < α * (Lf : ℝ) * R ^ (2 : ℕ) := by
        simpa using
          (show (0 : ℝ) < α * (Lf : ℝ) * R ^ (2 : ℕ) from
            mul_pos (mul_pos hα_pos hLf_pos) (lt_of_not_ge hR_sq_pos))
      exact (not_lt_of_ge hnum_nonpos) hnum_pos
    have hR_sq_eq_zero : R ^ (2 : ℕ) = 0 := by
      exact le_antisymm hR_sq_nonpos hR_sq_nonneg
    have hR_zero : R = 0 := by
      rw [pow_two] at hR_sq_eq_zero
      nlinarith
    have hnorm_zero : ‖x 0 - xStar‖ = 0 := by
      rw [hR_zero] at hR
      exact le_antisymm hR (norm_nonneg _)
    have hx0_eq : x 0 = xStar := by
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
    have hFx0_eq : (f + g) (x 0) = (FOpt : EReal) := by
      simpa [hx0_eq] using
        hproblem.objective_eq_optimalValue_of_mem_optimalSet hxStar
    have hzero_le_eps : ((0 : ℝ) : EReal) ≤ ((ε : ℝ) : EReal) := by
      exact EReal.coe_le_coe_iff.mpr (le_of_lt ε.prop)
    rw [hFx0_eq, ← EReal.coe_sub, sub_self]
    exact hzero_le_eps
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hk_one : 1 ≤ k := Nat.succ_le_of_lt hk_pos
    have hk_real_pos : 0 < (k : ℝ) := by
      exact_mod_cast hk_pos
    have hden_eps_pos : 0 < 2 * (ε : ℝ) := by
      exact mul_pos (by norm_num) ε.prop
    have hden_k_pos : 0 < 2 * (k : ℝ) := by
      exact mul_pos (by norm_num) hk_real_pos
    have hgap :=
      proximal_gradient_convex_objective_gap_le htraj hrule hxStar k hk_one
    have hq_le :
        α * (Lf : ℝ) * R ^ (2 : ℕ) / (2 * (ε : ℝ)) ≤ (k : ℝ) :=
      Nat.le_of_ceil_le hiter
    have hR_sq_le : ‖x 0 - xStar‖ ^ (2 : ℕ) ≤ R ^ (2 : ℕ) := by
      nlinarith [norm_nonneg (x 0 - xStar), hR]
    have hcoef_nonneg : 0 ≤ α * (Lf : ℝ) := le_of_lt hαLf_pos
    have hnum_le :
        α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) ≤
          α * (Lf : ℝ) * R ^ (2 : ℕ) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hR_sq_le hcoef_nonneg
    have hbound_num :
        α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) ≤
          (ε : ℝ) * (2 * (k : ℝ)) := by
      calc
        α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) ≤
            α * (Lf : ℝ) * R ^ (2 : ℕ) := hnum_le
        _ ≤ (k : ℝ) * (2 * (ε : ℝ)) := by
          exact (div_le_iff₀ hden_eps_pos).1 hq_le
        _ = (ε : ℝ) * (2 * (k : ℝ)) := by ring
    have hbound_real :
        α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) / (2 * (k : ℝ)) ≤ (ε : ℝ) := by
      exact (div_le_iff₀ hden_k_pos).2 <| by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hbound_num
    have hbound :
        (((α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) / (2 * (k : ℝ)) : ℝ) : EReal)) ≤
          ((ε : ℝ) : EReal) := by
      exact EReal.coe_le_coe_iff.mpr hbound_real
    exact hgap.trans hbound

end

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : NNReal}
variable [hproblem : IsConvexCompositeSmoothMinimizationProblem f g XStar FOpt Lf]
variable {x : ℕ → E} {L : ℕ → PosReal} {xStar : E} {α : ℝ} {β : PosReal}

/-- For a proximal-gradient trajectory and fixed positive curvature `d`, `k` times the square
of the smallest gradient-mapping norm on indices `0, …, k` is bounded by the sum of the
squared norms at the positive iterates `1, …, k`. -/
lemma bestGradientMappingSqMul_le_positivePrefixSum
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)]
    (htraj : is_proximal_gradient_trajectory f g x L)
    (d : PosReal) (k : ℕ) :
    (k : ℝ) * (best_achieved_function_value
      (fun y ↦ ‖@gradient_mapping E _ _ _ f g hproblem.g_proper
        hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact d y‖)
      (proximal_gradient_trajectory_iterate htraj) k) ^ (2 : ℕ) ≤
      Finset.sum (Finset.range k)
        (fun n ↦ ‖G[d, f, g] (proximal_gradient_trajectory_iterate htraj (n + 1))‖ ^ (2 : ℕ)) := by
  let residual := fun y ↦ ‖G[d, f, g] y‖
  let best := best_achieved_function_value residual (proximal_gradient_trajectory_iterate htraj) k
  change (k : ℝ) * best ^ (2 : ℕ) ≤
    Finset.sum (Finset.range k) (fun n ↦ residual (proximal_gradient_trajectory_iterate htraj (n + 1)) ^ (2 : ℕ))
  have hbest_nonneg : 0 ≤ best := by
    -- The running minimum is attained by one prefix gradient-mapping norm.
    obtain ⟨n, hn⟩ := best_achieved_function_value_exists_eq residual
      (proximal_gradient_trajectory_iterate htraj) k
    change residual (proximal_gradient_trajectory_iterate htraj n) = best at hn
    rw [← hn]
    exact norm_nonneg _
  have hterm (n : ℕ) (hn : n ∈ Finset.range k) :
      best ^ (2 : ℕ) ≤ residual (proximal_gradient_trajectory_iterate htraj (n + 1)) ^ (2 : ℕ) := by
    have hn_succ : n + 1 ∈ Finset.range (k + 1) := by
      simpa using hn
    have hle : best ≤ residual (proximal_gradient_trajectory_iterate htraj (n + 1)) :=
      best_achieved_function_value_le_objective_value residual
        (proximal_gradient_trajectory_iterate htraj) k (n + 1) hn_succ
    -- Squaring preserves the pointwise running-minimum bound because both sides are nonnegative.
    exact sq_le_sq' (le_trans (neg_nonpos.mpr (norm_nonneg _)) hbest_nonneg) hle
  -- Sum the pointwise lower bounds over the positive prefix `1, …, k`.
  calc
    (k : ℝ) * best ^ (2 : ℕ) = Finset.sum (Finset.range k) (fun _ ↦ best ^ (2 : ℕ)) := by simp
    _ ≤ _ := Finset.sum_le_sum hterm

/-- Under the constant or least-accepted B2 curvature rule, the real objective drop from
`x (m + 1)` to `x (m + 2)` dominates the squared gradient-mapping norm at the accepted
curvature `L (m + 1)`, divided by twice that curvature. -/
lemma proxGradSufficientDecreaseToRealAtPositiveIterate
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)]
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceSublinearRateStepsizeRule x L htraj α)
    (m : ℕ) :
    ((1 : ℝ) / (2 * (L (m + 1) : ℝ))) *
        ‖G[L (m + 1), f, g] (proximal_gradient_trajectory_iterate htraj (m + 1))‖ ^ (2 : ℕ) ≤
      ((f + g) (x (m + 1))).toReal - ((f + g) (x (m + 2))).toReal := by
  let xn := proximal_gradient_trajectory_iterate htraj (m + 1)
  have hbase_rule :
      hproblem.ConstantOrBacktrackingB2StepsizeRule x L htraj :=
    sourceSublinearRateRule_constantOrBacktrackingB2 htraj hrule
  have haccepts :
      proximal_gradient_backtracking_B2_accepts f g (L (m + 1)) xn := by
    -- The curvature rule gives the accepted upper-model inequality at `x^(m+1)`.
    exact
      proximal_gradient_constant_or_backtracking_B2_stepsize_accepts
        hproblem.f_ne_bot
        hproblem.f_effective_domain_convex
        hproblem.g_effective_domain_subset_interior_f_effective_domain
        hproblem.f_toReal_smooth_on_interior_effective_domain
        htraj
        hbase_rule
        (m + 1)
  have hstepE :
      (((1 : ℝ) / (2 * (L (m + 1) : ℝ)) *
          ‖G[L (m + 1), f, g] (proximal_gradient_trajectory_iterate htraj (m + 1))‖ ^ (2 : ℕ) :
          ℝ) : EReal) ≤
        (f + g) (x (m + 1)) - (f + g) (x (m + 2)) := by
    -- Rewrite the accepted proximal-gradient step as the trajectory successor.
    simpa only [xn, proximal_gradient_trajectory_succ_eq_operator htraj (m + 1)] using!
      (prox_grad_sufficient_decrease_of_upper_model
        hproblem.f_ne_bot
        (L (m + 1))
        xn
        haccepts)
  have hxsucc :
      x (m + 1) ∈ effective_domain g :=
    proximalGradientPositiveIterate_memEffectiveDomainG (hproblem := hproblem) htraj m
  have hxsucc_succ :
      x (m + 2) ∈ effective_domain g :=
    proximalGradientPositiveIterate_memEffectiveDomainG (hproblem := hproblem) htraj (m + 1)
  have hvalue (y : E) (hy : y ∈ effective_domain g) :
      (f + g) y = (((f + g) y).toReal : EReal) := by
    rw [IsConvexCompositeSmoothMinimizationProblem.add_apply_eq_coe_toReal_add_of_mem_effective_domain_g
      (hproblem := hproblem) hy, EReal.toReal_coe]
  -- Convert the finite extended-real objective drop to a real difference.
  rw [hvalue _ hxsucc, hvalue _ hxsucc_succ] at hstepE
  exact EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_sub] using hstepE)

/-- Under the constant or least-accepted B2 curvature rule, if `β * Lf ≤ L (m + 1)`, then
the squared gradient-mapping norm at curvature `α * Lf`, weighted by `β / (2 * α² * Lf)`,
is bounded by the squared norm at the accepted curvature divided by twice that curvature. -/
lemma fixedResidualDecrease_of_stepsizeBounds
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)]
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceSublinearRateStepsizeRule x L htraj α)
    (m : ℕ)
    (hLlower : (β : ℝ) * (Lf : ℝ) ≤ (L (m + 1) : ℝ)) :
    let hsub :=
      sourceSublinearRateRule_sublinearRateStepsizeRule htraj hrule
    let d := hproblem.sublinearRateResidualStepsize htraj α hsub
    ((β : ℝ) / (2 * α ^ (2 : ℕ) * (Lf : ℝ))) *
        ‖G[d, f, g] (proximal_gradient_trajectory_iterate htraj (m + 1))‖ ^ (2 : ℕ) ≤
      ((1 : ℝ) / (2 * (L (m + 1) : ℝ))) *
        ‖G[L (m + 1), f, g] (proximal_gradient_trajectory_iterate htraj (m + 1))‖ ^ (2 : ℕ) := by
  let hsub := sourceSublinearRateRule_sublinearRateStepsizeRule htraj hrule
  let d := hproblem.sublinearRateResidualStepsize htraj α hsub
  let xn := proximal_gradient_trajectory_iterate htraj (m + 1)
  have hα_pos : 0 < α := hproblem.sublinearRateStepsizeRule_alpha_pos hsub
  have hLf_pos : 0 < (Lf : ℝ) := hproblem.sublinearRateStepsizeRule_lf_pos hsub
  have hupper :
      (L (m + 1) : ℝ) ≤ (d : ℝ) := by
    simpa [d] using
      sourceSublinearRateRule_stepsizeBound
        htraj
        hrule
        (m + 1)
  have hratio :
      ‖G[d, f, g] xn‖ / (d : ℝ) ≤ ‖G[L (m + 1), f, g] xn‖ / (L (m + 1) : ℝ) :=
    (gradient_mapping_norm_div_stepsize_antitone f g xn) hupper
  have hratio_sq :
      (‖G[d, f, g] xn‖ / (d : ℝ)) ^ (2 : ℕ) ≤
        (‖G[L (m + 1), f, g] xn‖ / (L (m + 1) : ℝ)) ^ (2 : ℕ) := by
    -- The normalized residuals are nonnegative, so the antitone comparison can be squared.
    have hleft_nonneg : 0 ≤ ‖G[d, f, g] xn‖ / (d : ℝ) := by
      exact div_nonneg (norm_nonneg _) (le_of_lt (PosReal.coe_pos d))
    have hright_nonneg : 0 ≤ ‖G[L (m + 1), f, g] xn‖ / (L (m + 1) : ℝ) := by
      exact div_nonneg (norm_nonneg _) (le_of_lt (PosReal.coe_pos (L (m + 1))))
    have hneg : -(‖G[L (m + 1), f, g] xn‖ / (L (m + 1) : ℝ)) ≤ ‖G[d, f, g] xn‖ / (d : ℝ) := by
      nlinarith
    exact sq_le_sq' hneg hratio
  have hleft_eq :
      ((β : ℝ) / (2 * α ^ (2 : ℕ) * (Lf : ℝ))) * ‖G[d, f, g] xn‖ ^ (2 : ℕ) =
        (((β : ℝ) * (Lf : ℝ)) / 2) * (‖G[d, f, g] xn‖ / (d : ℝ)) ^ (2 : ℕ) := by
    have hd_eq : (d : ℝ) = α * (Lf : ℝ) := by
      simp [d]
    rw [hd_eq]
    field_simp [hα_pos.ne', hLf_pos.ne']
  have hright_eq :
      ((1 : ℝ) / (2 * (L (m + 1) : ℝ))) * ‖G[L (m + 1), f, g] xn‖ ^ (2 : ℕ) =
        (((L (m + 1) : ℝ)) / 2) * (‖G[L (m + 1), f, g] xn‖ / (L (m + 1) : ℝ)) ^ (2 : ℕ) := by
    field_simp [show ((L (m + 1) : ℝ) ≠ 0) by exact (PosReal.coe_pos (L (m + 1))).ne']
  have hscaled_ratio :
      (((β : ℝ) * (Lf : ℝ)) / 2) * (‖G[d, f, g] xn‖ / (d : ℝ)) ^ (2 : ℕ) ≤
        (((β : ℝ) * (Lf : ℝ)) / 2) *
          (‖G[L (m + 1), f, g] xn‖ / (L (m + 1) : ℝ)) ^ (2 : ℕ) := by
    have hcoeff_nonneg : 0 ≤ (((β : ℝ) * (Lf : ℝ)) / 2) := by
      exact div_nonneg (mul_nonneg (le_of_lt β.2) (le_of_lt hLf_pos)) (by norm_num)
    exact mul_le_mul_of_nonneg_left hratio_sq hcoeff_nonneg
  have hscaled_stepsize :
      (((β : ℝ) * (Lf : ℝ)) / 2) *
          (‖G[L (m + 1), f, g] xn‖ / (L (m + 1) : ℝ)) ^ (2 : ℕ) ≤
        (((L (m + 1) : ℝ)) / 2) *
          (‖G[L (m + 1), f, g] xn‖ / (L (m + 1) : ℝ)) ^ (2 : ℕ) := by
    have hcoeff_le : ((β : ℝ) * (Lf : ℝ)) / 2 ≤ ((L (m + 1) : ℝ)) / 2 := by
      nlinarith [hLlower]
    have hratio_term_nonneg :
        0 ≤ (‖G[L (m + 1), f, g] xn‖ / (L (m + 1) : ℝ)) ^ (2 : ℕ) := by
      positivity
    exact mul_le_mul_of_nonneg_right hcoeff_le hratio_term_nonneg
  -- Combine normalized-residual antitonicity with the lower curvature bound.
  calc
    ((β : ℝ) / (2 * α ^ (2 : ℕ) * (Lf : ℝ))) * ‖G[d, f, g] xn‖ ^ (2 : ℕ) =
        (((β : ℝ) * (Lf : ℝ)) / 2) * (‖G[d, f, g] xn‖ / (d : ℝ)) ^ (2 : ℕ) := hleft_eq
    _ ≤ (((β : ℝ) * (Lf : ℝ)) / 2) *
          (‖G[L (m + 1), f, g] xn‖ / (L (m + 1) : ℝ)) ^ (2 : ℕ) := hscaled_ratio
    _ ≤ (((L (m + 1) : ℝ)) / 2) *
          (‖G[L (m + 1), f, g] xn‖ / (L (m + 1) : ℝ)) ^ (2 : ℕ) := hscaled_stepsize
    _ = ((1 : ℝ) / (2 * (L (m + 1) : ℝ))) * ‖G[L (m + 1), f, g] xn‖ ^ (2 : ℕ) :=
      hright_eq.symm

/-- Under the constant or least-accepted B2 curvature rule and `β * Lf ≤ L (m + 1)`, the
real objective drop from `x (m + 1)` to `x (m + 2)` dominates the squared gradient-mapping
norm at curvature `α * Lf`, weighted by `β / (2 * α² * Lf)`. -/
lemma proximalGradientStepDecreaseAtResidualStepsize
    [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)]
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceSublinearRateStepsizeRule x L htraj α)
    (m : ℕ)
    (hLlower : (β : ℝ) * (Lf : ℝ) ≤ (L (m + 1) : ℝ)) :
    let hsub :=
      sourceSublinearRateRule_sublinearRateStepsizeRule htraj hrule
    let d := hproblem.sublinearRateResidualStepsize htraj α hsub
    ((β : ℝ) / (2 * α ^ (2 : ℕ) * (Lf : ℝ))) *
        ‖G[d, f, g] (proximal_gradient_trajectory_iterate htraj (m + 1))‖ ^ (2 : ℕ) ≤
      ((f + g) (x (m + 1))).toReal - ((f + g) (x (m + 2))).toReal := by
  -- Transfer the real sufficient decrease to the fixed residual curvature.
  simpa using
    le_trans
      (fixedResidualDecrease_of_stepsizeBounds htraj hrule m hLlower)
      (proxGradSufficientDecreaseToRealAtPositiveIterate htraj hrule m)

/-- For `k ≥ 1`, suppose the trajectory follows the constant or least-accepted B2 curvature
rule and `β * Lf ≤ L n` for every `n ≤ k`. The squared smallest gradient-mapping norm on
indices `0, …, k` at curvature `α * Lf` is at most `α³ Lf² ‖x 0 - xStar‖² / (β k)`
for any minimizer `xStar`. -/
lemma bestGradientMappingSq_le_sublinearPrefixRate
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceSublinearRateStepsizeRule x L htraj α)
    (hxStar : xStar ∈ XStar)
    (k : ℕ) (hk : 1 ≤ k)
    (hLlower : ∀ ⦃n : ℕ⦄, n ≤ k → (β : ℝ) * (Lf : ℝ) ≤ (L n : ℝ)) :
    let hsub :=
      sourceSublinearRateRule_sublinearRateStepsizeRule htraj hrule
    let d := hproblem.sublinearRateResidualStepsize htraj α hsub
    (best_achieved_function_value
      (fun y ↦ ‖@gradient_mapping E _ _ _ f g hproblem.g_proper
        hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact d y‖)
      (proximal_gradient_trajectory_iterate htraj) k) ^ (2 : ℕ) ≤
      α ^ (3 : ℕ) * (Lf : ℝ) ^ (2 : ℕ) * ‖x 0 - xStar‖ ^ (2 : ℕ) /
        ((β : ℝ) * (k : ℝ)) := by
  let hsub := sourceSublinearRateRule_sublinearRateStepsizeRule htraj hrule
  let d := hproblem.sublinearRateResidualStepsize htraj α hsub
  let residual := fun y ↦ ‖@gradient_mapping E _ _ _ f g hproblem.g_proper
    hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact d y‖
  let best := best_achieved_function_value residual (proximal_gradient_trajectory_iterate htraj) k
  have hα_pos : 0 < α := hproblem.sublinearRateStepsizeRule_alpha_pos hsub
  have hLf_pos : 0 < (Lf : ℝ) := hproblem.sublinearRateStepsizeRule_lf_pos hsub
  have hk_pos_nat : 0 < k := Nat.succ_le_iff.mp hk
  have hk_pos : 0 < (k : ℝ) := by
    exact_mod_cast hk_pos_nat
  have hcoeff_nonneg :
      0 ≤ (β : ℝ) / (2 * α ^ (2 : ℕ) * (Lf : ℝ)) := by
    have hden_pos : 0 < 2 * α ^ (2 : ℕ) * (Lf : ℝ) := by
      positivity
    exact div_nonneg (le_of_lt β.2) (le_of_lt hden_pos)
  have hbest :
      (k : ℝ) * best ^ (2 : ℕ) ≤
        Finset.sum (Finset.range k) (fun n ↦
          residual (proximal_gradient_trajectory_iterate htraj (n + 1)) ^ (2 : ℕ)) := by
    exact @bestGradientMappingSqMul_le_positivePrefixSum E _ _ _ f g XStar FOpt Lf hproblem x L
      hproblem.g_proper hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact htraj d k
  have hsum_steps :
      ((β : ℝ) / (2 * α ^ (2 : ℕ) * (Lf : ℝ))) *
          Finset.sum (Finset.range k)
            (fun n ↦ residual (proximal_gradient_trajectory_iterate htraj (n + 1)) ^ (2 : ℕ)) ≤
        Finset.sum (Finset.range k)
          (fun n ↦ ((f + g) (x (n + 1))).toReal - ((f + g) (x (n + 2))).toReal) := by
    -- Sum the shifted one-step decrease inequality over the positive prefix `1, ..., k`.
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn ↦ by
      exact @proximalGradientStepDecreaseAtResidualStepsize E _ _ _ f g XStar FOpt Lf hproblem x L
        α β hproblem.g_proper hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact
        htraj hrule n (hLlower (Nat.succ_le_of_lt (Finset.mem_range.mp hn)))
  have hprefix_gap :
      ((β : ℝ) / (2 * α ^ (2 : ℕ) * (Lf : ℝ))) *
          ((k : ℝ) * best ^ (2 : ℕ)) ≤
        ((f + g) (x 1)).toReal - ((f + g) (x (k + 1))).toReal := by
    calc
      ((β : ℝ) / (2 * α ^ (2 : ℕ) * (Lf : ℝ))) *
          ((k : ℝ) * best ^ (2 : ℕ)) ≤
          ((β : ℝ) / (2 * α ^ (2 : ℕ) * (Lf : ℝ))) *
            Finset.sum (Finset.range k) (fun n ↦
              residual (proximal_gradient_trajectory_iterate htraj (n + 1)) ^ (2 : ℕ)) := by
        exact mul_le_mul_of_nonneg_left hbest hcoeff_nonneg
      _ ≤ Finset.sum (Finset.range k)
            (fun n ↦ ((f + g) (x (n + 1))).toReal - ((f + g) (x (n + 2))).toReal) := hsum_steps
      _ = ((f + g) (x 1)).toReal - ((f + g) (x (k + 1))).toReal :=
        Finset.sum_range_sub' (fun n ↦ ((f + g) (x (n + 1))).toReal) k
  have hx1 :
      x 1 ∈ effective_domain g :=
    proximalGradientPositiveIterate_memEffectiveDomainG (hproblem := hproblem) htraj 0
  have hgap1E :
      (f + g) (x 1) - (FOpt : EReal) ≤
        (((α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) / (2 * (1 : ℝ)) : ℝ)) : EReal) := by
    -- The convex objective rate bounds the entrance gap at the first positive iterate.
    simpa using
      proximal_gradient_convex_objective_gap_le
        htraj
        hrule
        hxStar
        1
        (by norm_num)
  have hgap1_real :
      ((f + g) (x 1)).toReal - FOpt ≤ α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) / 2 := by
    rw [← objectiveMinusFOpt_eq_coe_sub_toReal_of_memEffectiveDomainG
      (hproblem := hproblem) hx1] at hgap1E
    exact EReal.coe_le_coe_iff.mp (by simpa using hgap1E)
  have hxterminal :
      x (k + 1) ∈ effective_domain g :=
    proximalGradientPositiveIterate_memEffectiveDomainG (hproblem := hproblem) htraj k
  have hterminal_nonneg : 0 ≤ ((f + g) (x (k + 1))).toReal - FOpt := by
    exact sub_nonneg.mpr
      (toReal_ge_FOpt_of_memEffectiveDomainG (hproblem := hproblem) hxterminal)
  have hprefix_initial :
      ((β : ℝ) / (2 * α ^ (2 : ℕ) * (Lf : ℝ))) *
          ((k : ℝ) * best ^ (2 : ℕ)) ≤
        ((f + g) (x 1)).toReal - FOpt := by
    -- Drop the nonnegative terminal gap from the telescoped objective difference.
    nlinarith [hprefix_gap, hterminal_nonneg]
  have hscaled_prefix :
      (β : ℝ) * ((k : ℝ) * best ^ (2 : ℕ)) ≤
        (2 * α ^ (2 : ℕ) * (Lf : ℝ)) * (((f + g) (x 1)).toReal - FOpt) := by
    have hmul :=
      mul_le_mul_of_nonneg_left
        hprefix_initial
        (show 0 ≤ 2 * α ^ (2 : ℕ) * (Lf : ℝ) by positivity)
    have hcancel :
        (2 * α ^ (2 : ℕ) * (Lf : ℝ)) *
            (((β : ℝ) / (2 * α ^ (2 : ℕ) * (Lf : ℝ))) *
              ((k : ℝ) * best ^ (2 : ℕ))) =
          (β : ℝ) * ((k : ℝ) * best ^ (2 : ℕ)) := by
      field_simp [hα_pos.ne', hLf_pos.ne']
    rw [hcancel] at hmul
    exact hmul
  have hentrance_scaled :
      (2 * α ^ (2 : ℕ) * (Lf : ℝ)) * (((f + g) (x 1)).toReal - FOpt) ≤
        α ^ (3 : ℕ) * (Lf : ℝ) ^ (2 : ℕ) * ‖x 0 - xStar‖ ^ (2 : ℕ) := by
    -- Clear the remaining factor `2 α^2 L_f` from the first-iterate objective-gap bound.
    have hmul :=
      mul_le_mul_of_nonneg_left
        hgap1_real
        (show 0 ≤ 2 * α ^ (2 : ℕ) * (Lf : ℝ) by positivity)
    have hrhs :
        (2 * α ^ (2 : ℕ) * (Lf : ℝ)) *
            (α * (Lf : ℝ) * ‖x 0 - xStar‖ ^ (2 : ℕ) / 2) =
          α ^ (3 : ℕ) * (Lf : ℝ) ^ (2 : ℕ) * ‖x 0 - xStar‖ ^ (2 : ℕ) := by
      ring
    rw [hrhs] at hmul
    exact hmul
  have hprefix_scaled :
      (β : ℝ) * ((k : ℝ) * best ^ (2 : ℕ)) ≤
        α ^ (3 : ℕ) * (Lf : ℝ) ^ (2 : ℕ) * ‖x 0 - xStar‖ ^ (2 : ℕ) := by
    exact le_trans hscaled_prefix hentrance_scaled
  have hβk_pos : 0 < (β : ℝ) * (k : ℝ) := by
    exact mul_pos β.2 hk_pos
  -- Divide by the positive factor `β k` to reach the claimed squared bound.
  exact (le_div_iff₀ hβk_pos).2 (by
    simpa [mul_assoc, mul_left_comm, mul_comm] using! hprefix_scaled)

/-- For `k ≥ 1`, suppose the trajectory follows the constant or least-accepted B2 curvature
rule and `β * Lf ≤ L n` for every `n ≤ k`. The smallest gradient-mapping norm on indices
`0, …, k` at curvature `α * Lf` is at most `sqrt (α³ Lf² ‖x 0 - xStar‖² / (β k))`
for any minimizer `xStar`, giving an `O(1 / sqrt k)` rate. -/
theorem proximal_gradient_best_gradient_mapping_norm_le_sublinear_rate
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : hproblem.SourceSublinearRateStepsizeRule x L htraj α)
    (hxStar : xStar ∈ XStar) (k : ℕ) (hk : 1 ≤ k)
    (hLlower : ∀ ⦃n : ℕ⦄, n ≤ k → (β : ℝ) * (Lf : ℝ) ≤ (L n : ℝ)) :
    (best_achieved_function_value
      (fun y ↦ ‖@gradient_mapping E _ _ _ f g hproblem.g_proper
        hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact (hproblem.sublinearRateResidualStepsize htraj α
          (sourceSublinearRateRule_sublinearRateStepsizeRule htraj hrule)) y‖)
      (proximal_gradient_trajectory_iterate htraj) k) ≤
      Real.sqrt
        (α ^ (3 : ℕ) * (Lf : ℝ) ^ (2 : ℕ) * ‖x 0 - xStar‖ ^ (2 : ℕ) /
          ((β : ℝ) * (k : ℝ))) := by
  let hsub := sourceSublinearRateRule_sublinearRateStepsizeRule htraj hrule
  let d := hproblem.sublinearRateResidualStepsize htraj α hsub
  let residual := fun y ↦ ‖@gradient_mapping E _ _ _ f g hproblem.g_proper
    hproblem.g_lowerSemicontinuousFact hproblem.g_convexFact d y‖
  let best := best_achieved_function_value residual (proximal_gradient_trajectory_iterate htraj) k
  have hsq :
      best ^ (2 : ℕ) ≤
        α ^ (3 : ℕ) * (Lf : ℝ) ^ (2 : ℕ) * ‖x 0 - xStar‖ ^ (2 : ℕ) /
          ((β : ℝ) * (k : ℝ)) := by
    exact bestGradientMappingSq_le_sublinearPrefixRate htraj hrule hxStar k hk hLlower
  have hbest_nonneg : 0 ≤ best := by
    obtain ⟨n, hn⟩ := best_achieved_function_value_exists_eq residual
      (proximal_gradient_trajectory_iterate htraj) k
    change residual (proximal_gradient_trajectory_iterate htraj n) = best at hn
    rw [← hn]
    exact norm_nonneg _
  have hα_pos : 0 < α := hproblem.sublinearRateStepsizeRule_alpha_pos hsub
  have hLf_pos : 0 < (Lf : ℝ) := hproblem.sublinearRateStepsizeRule_lf_pos hsub
  have hk_pos : 0 < (k : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mp hk
  have hbound_nonneg :
      0 ≤
        α ^ (3 : ℕ) * (Lf : ℝ) ^ (2 : ℕ) * ‖x 0 - xStar‖ ^ (2 : ℕ) /
          ((β : ℝ) * (k : ℝ)) := by
    have hnum_nonneg :
        0 ≤ α ^ (3 : ℕ) * (Lf : ℝ) ^ (2 : ℕ) * ‖x 0 - xStar‖ ^ (2 : ℕ) := by
      exact
        mul_nonneg
          (mul_nonneg
            (pow_nonneg (le_of_lt hα_pos) _)
            (pow_two_nonneg _))
          (pow_two_nonneg _)
    have hden_pos : 0 < (β : ℝ) * (k : ℝ) := by
      exact mul_pos β.2 hk_pos
    exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
  exact (Real.le_sqrt hbest_nonneg hbound_nonneg).2 hsq

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → ℝ} {g : E → EReal} {Lf : NNReal}
variable {x : ℕ → E} {L : ℕ → PosReal}
variable {XStar : Set E} {FOpt : ℝ}
variable [hproblem : IsConvexCompositeSmoothMinimizationProblem f.toEReal g XStar FOpt Lf]

/-- For a convex composite smooth problem with real-valued smooth term, the norms of
the gradient mapping along a proximal-gradient trajectory at constant curvature `Lf`
form an antitone sequence. -/
lemma ProximalGradient.residualNorm_antitone_of_constantStepsize
    (htraj : is_proximal_gradient_trajectory f.toEReal g x L)
    (hLconst : uses_proximal_gradient_Lf_stepsize_rule Lf L) :
    Antitone (fun n ↦ ‖hproblem.gradientMapping hLconst.stepsize (x n)‖) := by
  have hf_convex_raw :
      ConvexOn ℝ (effective_domain f.toEReal) (fun z ↦ (f.toEReal z).toReal) :=
    convexOn_toReal_of_is_convex_function hproblem.f_convex (fun z _ ↦ by simp)
  have hf_convex : ConvexOn ℝ Set.univ f := by
    simpa [effective_domain] using hf_convex_raw
  have hf_smooth : is_l_smooth_on f Set.univ Lf := by
    simpa [effective_domain] using hproblem.f_toReal_smooth_on_interior_effective_domain
  refine antitone_nat_of_succ_le ?_
  intro n
  exact proximal_gradient_mapping_norm_nonincreasing_of_constant_stepsize
    (hg_proper := hproblem.g_proper)
    (hg_closed := hproblem.g_lowerSemicontinuousFact)
    (hg_convex := hproblem.g_convexFact)
    hf_convex hf_smooth htraj hLconst n

/-- For a convex composite smooth problem with real-valued smooth term and constant
curvature `Lf`, the minimum gradient-mapping norm over indices `0, …, k` is at most
`sqrt (Lf² ‖x 0 - xStar‖² / k)` for every minimizer `xStar` and `k ≥ 1`. -/
lemma ProximalGradient.bestResidualNorm_le_of_constantStepsize
    (htraj : is_proximal_gradient_trajectory f.toEReal g x L)
    (hLconst : uses_proximal_gradient_Lf_stepsize_rule Lf L)
    (xStar : E) (hxStar : xStar ∈ XStar) {k : ℕ} (hk : 1 ≤ k) :
    best_achieved_function_value
      (fun y ↦ ‖hproblem.gradientMapping hLconst.stepsize y‖) x k ≤
        Real.sqrt ((Lf : ℝ) ^ (2 : ℕ) * ‖x 0 - xStar‖ ^ (2 : ℕ) / (k : ℝ)) := by
  let β : PosReal := 1
  have hruleConst : hproblem.SourceSublinearRateStepsizeRule x L htraj 1 :=
    Or.inl ⟨rfl, hLconst⟩
  have hsub : hproblem.SublinearRateStepsizeRule x L htraj 1 :=
    sourceSublinearRateRule_sublinearRateStepsizeRule htraj hruleConst
  have hLlower : ∀ ⦃n : ℕ⦄, n ≤ k → (β : ℝ) * (Lf : ℝ) ≤ (L n : ℝ) := by
    intro n _
    simp [β, hLconst n]
  have hrate :=
    proximal_gradient_best_gradient_mapping_norm_le_sublinear_rate
      htraj hruleConst hxStar k hk hLlower
  -- In the finite prefix, the trajectory's interior-domain point and the canonical
  -- interior-domain point of the corresponding real iterate have the same value.
  simpa only [best_achieved_function_value, proximal_gradient_trajectory_iterate,
    IsConvexCompositeSmoothMinimizationProblem.gradientMapping, prox_gradient_mapping_apply,
    interior_effective_domain_point_of_real, hproblem.sublinearRateResidualStepsize_one_eq htraj hLconst hsub, β, PosReal.coe_one,
    one_pow, one_mul] using hrate

/-- For a convex composite smooth problem with real-valued smooth term and constant curvature
`Lf`, the squared gradient-mapping norm at iterate `k + 1` is at most
`Lf² ‖x 0 - xStar‖² / (k + 1)` for every minimizer `xStar`. -/
theorem proximal_gradient_mapping_norm_sq_le_one_div_k_of_constant_stepsize
    (htraj : is_proximal_gradient_trajectory f.toEReal g x L)
    (hLconst : uses_proximal_gradient_Lf_stepsize_rule Lf L)
    (xStar : E) (hxStar : xStar ∈ XStar) (k : ℕ) :
    ‖hproblem.gradientMapping hLconst.stepsize (x (k + 1))‖ ^ (2 : ℕ) ≤
      (Lf : ℝ) ^ (2 : ℕ) * ‖x 0 - xStar‖ ^ (2 : ℕ) / (k + 1 : ℝ) := by
  have hanti : Antitone (fun n ↦ ‖hproblem.gradientMapping hLconst.stepsize (x n)‖) :=
    ProximalGradient.residualNorm_antitone_of_constantStepsize htraj hLconst
  have hcurrent_eq_best :
      ‖hproblem.gradientMapping hLconst.stepsize (x (k + 1))‖ =
        best_achieved_function_value
          (fun y ↦ ‖hproblem.gradientMapping hLconst.stepsize y‖) x (k + 1) := by
    -- Antitonicity identifies the current residual with the exact prefix minimum.
    exact current_eq_best_achieved_function_value_of_antitone hanti (k + 1)
  have hk_succ : 1 ≤ k + 1 := by
    exact Nat.succ_le_succ (Nat.zero_le k)
  have hbest_rate_succ :
      best_achieved_function_value
          (fun y ↦ ‖hproblem.gradientMapping hLconst.stepsize y‖) x (k + 1) ≤
        Real.sqrt ((Lf : ℝ) ^ (2 : ℕ) * ‖x 0 - xStar‖ ^ (2 : ℕ) / (k + 1 : ℝ)) := by
    simpa [Nat.cast_add] using
      ProximalGradient.bestResidualNorm_le_of_constantStepsize
        htraj hLconst xStar hxStar hk_succ
  have hcurrent_rate :
      ‖hproblem.gradientMapping hLconst.stepsize (x (k + 1))‖ ≤
        Real.sqrt ((Lf : ℝ) ^ (2 : ℕ) * ‖x 0 - xStar‖ ^ (2 : ℕ) / (k + 1 : ℝ)) :=
    hcurrent_eq_best.le.trans hbest_rate_succ
  have hbound_nonneg :
      0 ≤ (Lf : ℝ) ^ (2 : ℕ) * ‖x 0 - xStar‖ ^ (2 : ℕ) / (k + 1 : ℝ) := by
    have hk_pos : 0 < (k + 1 : ℝ) := by positivity
    exact
      div_nonneg
        (mul_nonneg (pow_two_nonneg (Lf : ℝ)) (pow_two_nonneg ‖x 0 - xStar‖))
        (le_of_lt hk_pos)
  nlinarith [hcurrent_rate,
    norm_nonneg (hproblem.gradientMapping hLconst.stepsize (x (k + 1))),
    Real.sq_sqrt hbound_nonneg]

end

section

open scoped Gradient

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → ℝ} {g : E → EReal} {XStar : Set E} {FOpt : ℝ} {Lf : PosReal}

/-- A proximal-gradient step with curvature `Lf` from `z` does not increase the squared
distance to an optimizer `xStar ∈ XStar` of the fast proximal-gradient problem. -/
lemma proxStepDistSqLeRestartDist
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)]
    [hfast : IsFastProximalGradientProblem f g XStar FOpt (PosReal.toNNReal Lf)]
    {xStar : E}
    (hxStar : xStar ∈ XStar)
    (z : E) :
    ‖T[Lf; f, g] z - xStar‖ ^ (2 : ℕ) ≤ ‖z - xStar‖ ^ (2 : ℕ) := by
  let x : ℕ → E := fun n ↦ Nat.rec z (fun _ xk ↦ T[Lf; f, g] xk) n
  let hconv := hfast.toIsConvexCompositeSmoothMinimizationProblem
  have htraj :
      is_proximal_gradient_trajectory f.toEReal g x (fun _ ↦ Lf) :=
    by
      intro n
      constructor
      · exact mem_interior_effective_domain_of_coe_real f (x n)
      · have hsingleton :
            proximal_gradient_step f.toEReal g (x n) Lf = {x (n + 1)} := by
          rw [show x (n + 1) = T[Lf; f, g] (x n) by simp [x]]
          simpa [prox_gradient_operator_apply] using!
            (prox_grad_operator_eq_singleton f.toEReal g Lf
              (interior_effective_domain_point_of_real f (x n)))
        rw [hsingleton]
        simp
  have hrule :
      hconv.SourceSublinearRateStepsizeRule
        x
        (fun _ ↦ Lf)
        htraj
        1 :=
    by
      -- The orbit uses the exact constant schedule `L_k = L_f`, so it is the constant branch.
      left
      constructor
      · norm_num
      · intro n
        simp [PosReal.coe_toNNReal]
  have hx1_g :
      x 1 ∈ effective_domain g :=
    proximalGradientPositiveIterate_memEffectiveDomainG
      (hproblem := hconv)
      htraj
      0
  have hgap_nonneg :
      0 ≤ ((f.toEReal + g) (x 1)).toReal - FOpt := by
    -- The first prox-gradient iterate has finite objective value, so its
    -- objective gap is nonnegative.
    exact sub_nonneg.mpr <|
      toReal_ge_FOpt_of_memEffectiveDomainG
        (hproblem := hconv)
        hx1_g
  have hdrop :
      (((f.toEReal + g) (x 1)).toReal - FOpt) /
          (1 * (PosReal.toNNReal Lf : ℝ)) ≤
        (‖xStar - x 0‖ ^ (2 : ℕ) - ‖xStar - x 1‖ ^ (2 : ℕ)) / 2 := by
    -- Apply the one-step gap and squared-distance drop estimate at `n = 0`.
    simpa [PosReal.coe_toNNReal] using
      (proximalGradientOneStepGapDivLeDistSqDrop
        (hproblem := hconv)
        (x := x)
        (L := fun _ ↦ Lf)
        (α := 1)
        (xStar := xStar)
        htraj
        hrule
        hxStar
        0)
  have hquot_nonneg :
      0 ≤
        (((f.toEReal + g) (x 1)).toReal - FOpt) /
          (1 * (PosReal.toNNReal Lf : ℝ)) := by
    have hden_pos : 0 < (1 * (PosReal.toNNReal Lf : ℝ)) := by
      have hLf_pos : 0 < (PosReal.toNNReal Lf : ℝ) := by
        exact_mod_cast PosReal.coe_pos Lf
      nlinarith
    exact div_nonneg hgap_nonneg (le_of_lt hden_pos)
  have hdist :
      ‖xStar - x 1‖ ^ (2 : ℕ) ≤ ‖xStar - x 0‖ ^ (2 : ℕ) := by
    -- Dropping the nonnegative normalized objective gap leaves the desired squared-distance drop.
    nlinarith
  simpa [x, norm_sub_rev] using hdist

end
