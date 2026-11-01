import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_17
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_8
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_1
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_2
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Corollary_10_8
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_2
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_5
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_10
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_14
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_7
import Mathlib
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f g : E → EReal} {Lf : NNReal}
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
variable [Fact (is_convex_function g)]
variable
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)

local notation "F" => composite_model_objective f g

set_option quotPrecheck false in
local notation:max "G[" L "]" => G[L, f, g]

/- Theorem 10.15 is `source-facing` in the Chapter 10 proximal-gradient API.

Domain sampling identifies the relevant owner abstractions already present in the chapter:
- `Lemma_10_14`, which already isolates the primitive regularity and domain-compatibility data
  actually used by the sufficient-decrease arguments here;
- `is_proximal_gradient_trajectory` from Algorithm 10.1 for the iterate sequence `x^k`;
- `gradient_mapping` from Definition 10.5 and `best_achieved_function_value` from
  Definition 8.8 for the canonical residual observable `x ↦ ‖G_d(x)‖` and its prefix minimum;
- `Function.const` applied to an admissible
  `ProximalGradientConstantStepsizeParameter` from Definition 10.11 for the constant rule;
- `uses_proximal_gradient_backtracking_B1_rule` from Algorithm 10.2 for the B1 rule;
- `IsGLB` for the lower-bound data needed only in clauses (3)-(5).

Triage:
- `source-facing`: Theorem 10.15 itself, whose public statements keep the textbook constant-step
  and B1 cases.
- `core/canonical`: the primitive regularity hypotheses already exposed by Lemma 10.14, together
  with the trajectory, gradient-mapping, running-minimum, constant-map, B1-rule, and `IsGLB`
  owners.
- `bridge/view`: no extra wrapper is introduced; the admissible-rule disjunction and the
  case-dependent coefficients remain theorem-local data. -/

section SufficientDecreaseRule

variable {x : ℕ → E} {L : ℕ → PosReal}
variable (htraj : is_proximal_gradient_trajectory f g x L)
variable (hrule :
  (∃ barL : ProximalGradientConstantStepsizeParameter Lf,
      L = Function.const ℕ (barL : PosReal)) ∨
    ∃ s : PosReal, ∃ γ : ProximalGradientBacktrackingDecreaseFraction,
      ∃ η : ProximalGradientBacktrackingGrowthFactor,
        uses_proximal_gradient_backtracking_B1_rule
          f g hg_effective_domain_subset_interior_f_effective_domain x L htraj s γ η)

include hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain htraj hrule

omit hrule in
/- Helper for Theorem 10.15: if the current iterate lies in `effective_domain g`, then the
one-step objective gap is an ordinary real difference cast to `EReal`. -/
lemma proximal_gradient_objective_gap_eq_coe_sub_toReal_of_mem_effective_domain_g
    (k : ℕ) (hxkg : x k ∈ effective_domain g) :
    F (x k) - F (x (k + 1)) =
      (((((F (x k)).toReal - (F (x (k + 1))).toReal : ℝ))) : EReal) := by
  have hxk1g :
      x (k + 1) ∈ effective_domain g :=
    proximal_gradient_positive_iterate_mem_effective_domain_g
      (f := f) (g := g)
      (hf_ne_bot := hf_ne_bot)
      (hf_effective_domain_convex := hf_effective_domain_convex)
      (hg_effective_domain_subset_interior_f_effective_domain :=
        hg_effective_domain_subset_interior_f_effective_domain)
      (hf_toReal_smooth_on_interior_effective_domain :=
        hf_toReal_smooth_on_interior_effective_domain)
      (htraj := htraj) k
  have hxk_val :
      F (x k) = ((((f (x k)).toReal + (g (x k)).toReal : ℝ)) : EReal) :=
    proximal_gradient_objective_eq_real_of_mem_effective_domain_g
      (f := f) (g := g)
      (hf_ne_bot := hf_ne_bot)
      (hg_effective_domain_subset_interior_f_effective_domain :=
        hg_effective_domain_subset_interior_f_effective_domain)
      hxkg
  have hxk1_val :
      F (x (k + 1)) = ((((f (x (k + 1))).toReal + (g (x (k + 1))).toReal : ℝ)) : EReal) :=
    proximal_gradient_objective_eq_real_of_mem_effective_domain_g
      (f := f) (g := g)
      (hf_ne_bot := hf_ne_bot)
      (hg_effective_domain_subset_interior_f_effective_domain :=
        hg_effective_domain_subset_interior_f_effective_domain)
      hxk1g
  have hxk_toReal :
      (F (x k)).toReal = (f (x k)).toReal + (g (x k)).toReal := by
    rw [hxk_val]
    simpa using EReal.toReal_coe ((f (x k)).toReal + (g (x k)).toReal)
  have hxk1_toReal :
      (F (x (k + 1))).toReal = (f (x (k + 1))).toReal + (g (x (k + 1))).toReal := by
    rw [hxk1_val]
    simpa using EReal.toReal_coe ((f (x (k + 1))).toReal + (g (x (k + 1))).toReal)
  -- Rewrite both objective values to finite real casts and then use the canonical `EReal` cast of
  -- a real difference.
  rw [hxk_toReal, hxk1_toReal, hxk_val, hxk1_val]
  simp [EReal.coe_sub]

section

variable [FiniteDimensional ℝ E]

end

end SufficientDecreaseRule

section LowerBound

variable {FOpt : ℝ}
variable
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)

set_option quotPrecheck false in
local notation "R[" htraj "; " d ", " k "]" =>
  best_achieved_function_value
    (fun y ↦ ‖G[d] y‖) (proximal_gradient_trajectory_iterate htraj) k

/- Helper for Theorem 10.15: the squared running-best residual on a prefix is bounded above by
the average of the squared residuals on that prefix. -/
lemma proximal_gradient_objective_minus_FOpt_eq_coe_sub_toReal_of_mem_effective_domain_g
    (hf_ne_bot_local : ∀ y, f y ≠ ⊥)
    (hg_subset_local : effective_domain g ⊆ interior (effective_domain f))
    {xPoint : E} (hxPoint : xPoint ∈ effective_domain g) :
    ((((F xPoint).toReal - FOpt : ℝ) : EReal)) =
      F xPoint - (FOpt : EReal) := by
  have hxPoint_val :
      F xPoint = ((((f xPoint).toReal + (g xPoint).toReal : ℝ)) : EReal) :=
    proximal_gradient_objective_eq_real_of_mem_effective_domain_g
      (f := f)
      (g := g)
      (hf_ne_bot := hf_ne_bot_local)
      (hg_effective_domain_subset_interior_f_effective_domain := hg_subset_local)
      hxPoint
  have hxPoint_toReal :
      (F xPoint).toReal = (f xPoint).toReal + (g xPoint).toReal := by
    rw [hxPoint_val]
    simpa using EReal.toReal_coe ((f xPoint).toReal + (g xPoint).toReal)
  -- Rewrite the finite objective value through its real representative before subtracting `FOpt`.
  rw [hxPoint_toReal, hxPoint_val]
  simp [EReal.coe_sub]

/- Helper for Theorem 10.15: any feasible iterate has composite objective value at least the
optimal lower bound `FOpt`. -/
lemma proximal_gradient_constant_stepsize_real_sufficient_decrease_of_mem_effective_domain_g
    (hf_ne_bot_local : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex_local : Convex ℝ (effective_domain f))
    (hg_subset_local : effective_domain g ⊆ interior (effective_domain f))
    (hf_smooth_local :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} (barL : ProximalGradientConstantStepsizeParameter Lf)
    (htraj : is_proximal_gradient_trajectory f g x (Function.const ℕ barL))
    (k : ℕ) (hxkg : x k ∈ effective_domain g) :
    (((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))) *
        ‖G[barL] (proximal_gradient_trajectory_iterate htraj k)‖ ^ (2 : ℕ) ≤
      (F (x k)).toReal - (F (x (k + 1))).toReal := by
  -- Convert the Chapter 10 sufficient-decrease estimate at step `k` through the real-gap bridge.
  exact
    proximal_gradient_real_step_gap_lower_bound_of_mem_effective_domain_g
      (f := f)
      (g := g)
      (Lf := Lf)
      (hf_ne_bot_local := hf_ne_bot_local)
      (hf_effective_domain_convex_local := hf_effective_domain_convex_local)
      (hg_subset_local := hg_subset_local)
      (hf_smooth_local := hf_smooth_local)
      (htraj := htraj)
      (k := k)
      hxkg
      (proximal_gradient_constant_stepsize_sufficient_decrease
        (f := f)
        (g := g)
        (Lf := Lf)
        (hf_ne_bot := hf_ne_bot_local)
        (hf_effective_domain_convex := hf_effective_domain_convex_local)
        (hg_effective_domain_subset_interior_f_effective_domain := hg_subset_local)
        (hf_toReal_smooth_on_interior_effective_domain := hf_smooth_local)
        barL x htraj k)

/- Helper for Theorem 10.15: in the constant-stepsize regime, each positive iterate satisfies
the real sufficient-decrease inequality used in clauses `(b)` and `(c)`. -/
include hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain

section

-- Proof sketch: sum the sufficient-decrease inequality from Lemma 10.14 over `n = 0, ..., k`,
-- telescope the objective values, and bound the sum below by `(k + 1)` times the squared running
-- minimum residual norm.
/- Theorem 10.15 (4): clause (c), constant-step case. If `FOpt` is the greatest lower bound of
`Set.range (f + g)`, then the squared complexity bound holds:
`M (k + 1) (min_{0 ≤ n ≤ k} ‖G_barL(x^n)‖)^2 ≤ F(x^0) - F_opt`, where
`M = ((barL : ℝ) - L_f / 2) / barL^2`. -/
theorem proximal_gradient_constant_stepsize_best_residual_norm_sq_le_objective_gap
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} (barL : ProximalGradientConstantStepsizeParameter Lf)
    (htraj : is_proximal_gradient_trajectory f g x
      (Function.const ℕ barL))
    (hFOpt : IsGLB (Set.range F) (FOpt : EReal))
    (k : ℕ) :
    (((((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))) * (k + 1 : ℝ) *
        R[htraj; barL, k] ^ (2 : ℕ) :
        ℝ) : EReal) ≤
      F (x 0) - (FOpt : EReal) := by
  let c : ℝ := ((barL : ℝ) - (Lf : ℝ) / 2) / ((barL : ℝ) ^ (2 : ℕ))
  have hc_nonneg : 0 ≤ c := le_of_lt <| by
    dsimp [c]
    have hnum_pos : 0 < (barL : ℝ) - (Lf : ℝ) / 2 := by
      exact sub_pos.mpr barL.lower_bound
    have hden_pos : 0 < (barL : ℝ) ^ (2 : ℕ) := by
      exact pow_pos barL.1.2 2
    exact div_pos hnum_pos hden_pos
  by_cases hx0g : x 0 ∈ effective_domain g
  · have hprefix_mem :
        ∀ n, n ≤ k → x n ∈ effective_domain g := by
      intro n hn
      cases n with
      | zero =>
          simpa using hx0g
      | succ j =>
          exact
            proximal_gradient_positive_iterate_mem_effective_domain_g
              (f := f)
              (g := g)
              (Lf := Lf)
              (hf_ne_bot := hf_ne_bot)
              (hf_effective_domain_convex := hf_effective_domain_convex)
              (hg_effective_domain_subset_interior_f_effective_domain :=
                hg_effective_domain_subset_interior_f_effective_domain)
              (hf_toReal_smooth_on_interior_effective_domain :=
                hf_toReal_smooth_on_interior_effective_domain)
              (htraj := htraj)
              j
    have hsum_decrease :
        Finset.sum (Finset.range (k + 1))
            (fun n ↦ c * ‖G[barL] (proximal_gradient_trajectory_iterate htraj n)‖ ^ (2 : ℕ)) ≤
          Finset.sum (Finset.range (k + 1))
            (fun n ↦ (F (x n)).toReal - (F (x (n + 1))).toReal) := by
      -- Sum the real sufficient-decrease estimate over the whole prefix.
      refine Finset.sum_le_sum ?_
      intro n hn
      exact
        proximal_gradient_constant_stepsize_real_sufficient_decrease_of_mem_effective_domain_g
          (f := f)
          (g := g)
          (Lf := Lf)
          hf_ne_bot
          hf_effective_domain_convex
          hg_effective_domain_subset_interior_f_effective_domain
          hf_toReal_smooth_on_interior_effective_domain
          barL htraj n
          (hprefix_mem n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
    have hprefix_best :
        c * (k + 1 : ℝ) * R[htraj; barL, k] ^ (2 : ℕ) ≤
          (F (x 0)).toReal - (F (x (k + 1))).toReal := by
      -- The source proof combines the prefix minimum estimate with the telescoping sum.
      calc
        c * (k + 1 : ℝ) * R[htraj; barL, k] ^ (2 : ℕ) ≤
            c * Finset.sum (Finset.range (k + 1))
              (fun n ↦ ‖G[barL] (proximal_gradient_trajectory_iterate htraj n)‖ ^ (2 : ℕ)) := by
          simpa [mul_assoc] using
            (mul_le_mul_of_nonneg_left
              (best_residual_sq_mul_prefix_length_le_sum
                (htraj := htraj)
                (d := barL)
                (k := k))
              hc_nonneg)
        _ = Finset.sum (Finset.range (k + 1))
              (fun n ↦ c * ‖G[barL] (proximal_gradient_trajectory_iterate htraj n)‖ ^ (2 : ℕ)) := by
          rw [Finset.mul_sum]
        _ ≤ Finset.sum (Finset.range (k + 1))
              (fun n ↦ (F (x n)).toReal - (F (x (n + 1))).toReal) := hsum_decrease
        _ = (F (x 0)).toReal - (F (x (k + 1))).toReal := by
          simpa using (target_private% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_15.0.proximal_gradient_real_objective_telescope")
            (fun n ↦ (F (x n)).toReal) k
    have htail_ge :
        FOpt ≤ (F (x (k + 1))).toReal := by
      exact
        proximal_gradient_toReal_ge_FOpt_of_isGLB
          (f := f)
          (g := g)
          (FOpt := FOpt)
          hFOpt
          hf_ne_bot
          hg_effective_domain_subset_interior_f_effective_domain
          (proximal_gradient_positive_iterate_mem_effective_domain_g
            (f := f)
            (g := g)
            (Lf := Lf)
            (hf_ne_bot := hf_ne_bot)
            (hf_effective_domain_convex := hf_effective_domain_convex)
            (hg_effective_domain_subset_interior_f_effective_domain :=
              hg_effective_domain_subset_interior_f_effective_domain)
            (hf_toReal_smooth_on_interior_effective_domain :=
              hf_toReal_smooth_on_interior_effective_domain)
            (htraj := htraj)
            k)
    have hreal :
        c * (k + 1 : ℝ) * R[htraj; barL, k] ^ (2 : ℕ) ≤
          (F (x 0)).toReal - FOpt := by
      nlinarith
    have hgap0 :
        ((((F (x 0)).toReal - FOpt : ℝ) : EReal)) =
          F (x 0) - (FOpt : EReal) := by
      exact
        proximal_gradient_objective_minus_FOpt_eq_coe_sub_toReal_of_mem_effective_domain_g
          (f := f)
          (g := g)
          (FOpt := FOpt)
          hf_ne_bot
          hg_effective_domain_subset_interior_f_effective_domain
          hx0g
    -- Convert the real prefix estimate back to the original `EReal` objective gap.
    rw [← hgap0]
    exact EReal.coe_le_coe_iff.mpr hreal
  · have hgx0_top : g (x 0) = ⊤ := by
      exact le_antisymm le_top (not_lt.mp (by simpa using hx0g))
    have hFx0_top : F (x 0) = ⊤ := by
      rw [composite_model_objective_apply, hgx0_top]
      simpa [hf_ne_bot (x 0)]
    -- If the initial iterate is infeasible for `g`, then `F(x^0) = ⊤` and the estimate is trivial.
    rw [hFx0_top]
    exact le_top

-- Proof sketch: sum the B1 sufficient-decrease inequality from Lemma 10.14 over
-- `n = 0, ..., k`, telescope the objective values, and bound the sum below by `(k + 1)` times
-- the squared running minimum residual norm for the canonical B1 residual `G_s`.
/- Theorem 10.15 (4): clause (c), backtracking-B1 case. If `FOpt` is the greatest lower bound of
`Set.range (f + g)`, then the squared complexity bound holds:
`M (k + 1) (min_{0 ≤ n ≤ k} ‖G_s(x^n)‖)^2 ≤ F(x^0) - F_opt`, where
`M = γ / max {s, η L_f / (2 (1 - γ))}`. -/
end

section

variable [FiniteDimensional ℝ E]

omit hf_ne_bot hf_effective_domain_convex
  hg_effective_domain_subset_interior_f_effective_domain
  hf_toReal_smooth_on_interior_effective_domain in
/- Helper for Theorem 10.15: lower semicontinuity bounds the value at the limit point by the
`liminf` along any convergent sequence. -/
private lemma source0_lowerSemicontinuous_value_le_liminf_along_sequence
    {h : E → EReal} (hclosed : LowerSemicontinuous h) {z : ℕ → E} {xBar : E}
    (hz : Filter.Tendsto z Filter.atTop (nhds xBar)) :
    h xBar ≤ Filter.liminf (fun n ↦ h (z n)) Filter.atTop := by
  -- Compare the neighborhood-filter `liminf` at `xBar` with the mapped sequence filter.
  calc
    h xBar ≤ Filter.liminf h (nhds xBar) := hclosed.le_liminf xBar
    _ ≤ Filter.liminf h (Filter.map z Filter.atTop) := Filter.liminf_le_liminf_of_le hz
    _ = Filter.liminf (fun n ↦ h (z n)) Filter.atTop := by
      rw [← Filter.liminf_comp]
      rfl

end

end LowerBound

end

end
