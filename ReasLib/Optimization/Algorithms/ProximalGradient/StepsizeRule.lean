/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.Stepsize.ProximalGradient
public import ReasLib.Optimization.Algorithms.ProximalGradient.Backtracking
public import ReasLib.Analysis.Calculus.LSmooth.UpperBound
import ReasLib.Optimization.Algorithms.ProximalGradient.ERealDescent

/-!
# Curvature rules for proximal-gradient methods

The constant rule uses the smoothness constant as curvature. The B2 and B3
backtracking rules increase an initial seed or the previous curvature geometrically
until the quadratic upper model holds at the proximal successor. B3 tests this
model at the extrapolated point of a fast proximal-gradient method.

With seed `s`, growth factor `η`, and smoothness constant `L_f`, the least-accepted
trials satisfy `s ≤ L_k ≤ max (η * L_f) s` under the corresponding smoothness and
domain hypotheses. The module also packages the rate factors for constant and
backtracking schedules.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

open scoped Gradient

/-- For positive smoothness constant `Lf`, the backtracking rate factor
`α = max η (s / Lf)` gives the scaled curvature cap `max (η * Lf) s = α * Lf`. -/
lemma ProximalGradient.backtracking_scale_eq_max
    {α : ℝ} {Lf : NNReal}
    {s : PosReal} {η : ProximalGradientBacktrackingGrowthFactor}
    (hLf : 0 < (Lf : ℝ))
    (hα : α = max (η : ℝ) ((s : ℝ) / (Lf : ℝ))) :
    max ((η : ℝ) * (Lf : ℝ)) (s : ℝ) = α * (Lf : ℝ) := by
  rw [hα, max_mul_of_nonneg _ _ hLf.le, div_mul_cancel₀ _ hLf.ne']

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- A proximal-gradient trajectory follows the B2 upper-model rule when each curvature `L_k`
is a geometric trial with growth factor `η`, starting from the seed `s` at index zero and
from the previous curvature thereafter, and the actual successor satisfies the quadratic
upper-model inequality at the chosen curvature. -/
def ProximalGradient.B2UpperModelRule
    (f g : E → EReal) (x : ℕ → E) (L : ℕ → PosReal)
    (htraj : is_proximal_gradient_trajectory f g x L)
    (s : PosReal) (η : ProximalGradientBacktrackingGrowthFactor) : Prop :=
  ∀ k : ℕ, ∃ i : ℕ,
    L k =
      proximal_gradient_backtracking_trial_stepsize
        (proximal_gradient_backtracking_B2_previous_stepsize s L k) η i ∧
    let xk : E := proximal_gradient_trajectory_iterate htraj k
    f (x (k + 1)) ≤
      (((f xk).toReal +
          inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (x (k + 1) - xk) +
          ((L k : ℝ) / 2) * ‖x (k + 1) - xk‖ ^ (2 : ℕ) : ℝ) : EReal)

/-- A proximal-gradient trajectory uses either the exact constant curvature `L_f` or a B2
geometric trial schedule with the quadratic upper model at each realized successor. -/
def ProximalGradient.ConstantOrB2Rule
    (f g : E → EReal) (Lf : NNReal)
    [hg_proper : IsProperExtendedRealFunction g]
    [hg_closed : Fact (LowerSemicontinuous g)]
    [hg_convex : Fact (is_convex_function g)]
    (x : ℕ → E) (L : ℕ → PosReal)
    (htraj : is_proximal_gradient_trajectory f g x L) : Prop :=
  uses_proximal_gradient_Lf_stepsize_rule Lf L ∨
    ∃ s : PosReal, ∃ η : ProximalGradientBacktrackingGrowthFactor,
      ProximalGradient.B2UpperModelRule f g x L htraj s η

/-- The proximal-gradient sublinear-rate rule uses `α = 1` for the constant schedule
`L_k = L_f`, or `α = max {η, s / L_f}` for a B2 upper-model schedule with seed `s`
and growth factor `η`. The B2 branch requires `0 < L_f` for the quotient. -/
def ProximalGradient.SublinearRateRule
    (f g : E → EReal) (Lf : NNReal)
    (hg_proper : IsProperExtendedRealFunction g)
    (hg_closed : LowerSemicontinuous g) (hg_convex : is_convex_function g)
    (x : ℕ → E) (L : ℕ → PosReal)
    (htraj : is_proximal_gradient_trajectory f g x L)
    (α : ℝ) : Prop :=
  (α = 1 ∧ uses_proximal_gradient_Lf_stepsize_rule Lf L) ∨
    ∃ _hLf : 0 < (Lf : ℝ), ∃ s : PosReal, ∃ η : ProximalGradientBacktrackingGrowthFactor,
      α = max (η : ℝ) ((s : ℝ) / (Lf : ℝ)) ∧
        ProximalGradient.B2UpperModelRule f g x L htraj s η

-- Proof sketch: in the constant branch, `L_0 = L_f` and `L_0` is positive because it is a
-- `PosReal`. In the B2 branch, the required positivity witness is already stored in the owner.
/-- A sublinear-rate stepsize rule forces the smoothness constant `L_f` to be positive. -/
theorem ProximalGradient.SublinearRateRule.lf_pos
    (f g : E → EReal) (Lf : NNReal)
    (hg_proper : IsProperExtendedRealFunction g)
    (hg_closed : LowerSemicontinuous g) (hg_convex : is_convex_function g)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    {α : ℝ}
    (hrule :
      ProximalGradient.SublinearRateRule
        f g Lf hg_proper hg_closed hg_convex x L htraj α) :
    0 < (Lf : ℝ) := by
  rcases hrule with ⟨_, hLf_rule⟩ | ⟨hLf, _, _, _, _⟩
  · exact uses_proximal_gradient_Lf_stepsize_rule_lf_pos hLf_rule
  · exact hLf

/-- The rate factor `α` of a sublinear-rate stepsize rule is positive. -/
theorem ProximalGradient.SublinearRateRule.alpha_pos
    (f g : E → EReal) (Lf : NNReal)
    (hg_proper : IsProperExtendedRealFunction g)
    (hg_closed : LowerSemicontinuous g) (hg_convex : is_convex_function g)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    {α : ℝ}
    (hrule :
      ProximalGradient.SublinearRateRule
        f g Lf hg_proper hg_closed hg_convex x L htraj α) :
    0 < α := by
  rcases hrule with ⟨hα, _⟩ | ⟨hLf, s, η, hα, _⟩
  · simpa [hα]
  · rw [hα]
    exact lt_of_lt_of_le (div_pos s.prop hLf) (le_max_right _ _)

/-- Forgetting the rate factor `α` gives the constant-or-B2 stepsize rule. -/
theorem ProximalGradient.SublinearRateRule.constant_or_b2
    (f g : E → EReal) (Lf : NNReal)
    (hg_proper : IsProperExtendedRealFunction g)
    (hg_closed : LowerSemicontinuous g) (hg_convex : is_convex_function g)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    {α : ℝ}
    (hrule :
      ProximalGradient.SublinearRateRule
        f g Lf hg_proper hg_closed hg_convex x L htraj α) :
    ProximalGradient.ConstantOrB2Rule f g Lf
      (hg_proper := hg_proper) (hg_closed := ⟨hg_closed⟩) (hg_convex := ⟨hg_convex⟩) x L htraj := by
  rcases hrule with ⟨_, hLf_rule⟩ | ⟨_, s, η, _, hB2⟩
  · exact Or.inl hLf_rule
  · exact Or.inr ⟨s, η, hB2⟩

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {f g : E → EReal} {Lf : NNReal}
variable [hg_proper : IsProperExtendedRealFunction g]
  [hg_closed : Fact (LowerSemicontinuous g)] [hg_convex : Fact (is_convex_function g)]

/-- A real quadratic upper-model estimate lifts to an extended-real inequality when the
next point belongs to the interior of the effective domain of `f`. -/
lemma ProximalGradient.upper_model_of_toReal_le
    {xk xNext : E} {Lk : PosReal}
    (hxNext : xNext ∈ interior (effective_domain f))
    (hdescent :
      (f xNext).toReal ≤
        (f xk).toReal +
          inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (xNext - xk) +
          ((Lk : ℝ) / 2) * ‖xNext - xk‖ ^ (2 : ℕ)) :
    f xNext ≤
      (((f xk).toReal +
          inner ℝ (∇ (fun y ↦ (f y).toReal) xk) (xNext - xk) +
          ((Lk : ℝ) / 2) * ‖xNext - xk‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  by_cases hxNext_bot : f xNext = ⊥
  · -- If the next iterate has value `⊥`, the target inequality is automatic.
    simp [hxNext_bot]
  · -- Otherwise the left-hand side is a finite real value, so the real descent estimate lifts.
    have hxNext_eff : xNext ∈ effective_domain f := interior_subset hxNext
    have hxNext_val : f xNext = (((f xNext).toReal : ℝ) : EReal) := by
      exact (EReal.coe_toReal (mem_effective_domain.mp hxNext_eff).ne hxNext_bot).symm
    rw [hxNext_val]
    exact_mod_cast hdescent

-- For constant curvature, smooth descent on the interior gives the model between
-- consecutive iterates. For B2, the schedule already gives the realized upper model.
/-- On the convex effective domain of `f`, with `f.toReal` smooth on its interior and the
domain of `g` contained in that interior, the constant-or-B2 schedule satisfies the
quadratic upper-model inequality at every realized successor. -/
theorem ProximalGradient.ConstantOrB2Rule.upper_model
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : ProximalGradient.ConstantOrB2Rule f g Lf x L htraj)
    (k : ℕ) :
    f (x (k + 1)) ≤
      (((f (x k)).toReal +
          inner ℝ (∇ (fun y ↦ (f y).toReal) (x k)) (x (k + 1) - x k) +
          ((L k : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  rcases hrule with hLf_rule | ⟨s, η, hB2⟩
  · -- In the constant-rule branch, smooth descent applies directly to two consecutive iterates.
    have hxk_int :
        x k ∈ interior (effective_domain f) :=
      proximal_gradient_trajectory_mem_interior_effective_domain htraj k
    have hxk1_int :
        x (k + 1) ∈ interior (effective_domain f) :=
      proximal_gradient_trajectory_mem_interior_effective_domain htraj (k + 1)
    have hdescent :
        (f (x (k + 1))).toReal ≤
          (f (x k)).toReal +
            inner ℝ (∇ (fun y ↦ (f y).toReal) (x k)) (x (k + 1) - x k) +
            ((L k : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ (2 : ℕ) := by
      -- The smooth upper model on `interior (effective_domain f)` gives the quadratic bound.
      simpa [hLf_rule k, norm_sub_rev] using
        (is_l_smooth_on_descent_lemma
          hf_effective_domain_convex.interior
          hf_toReal_smooth_on_interior_effective_domain
          hxk_int
          hxk1_int)
    -- Lift the real descent estimate to the `EReal` inequality.
    exact ProximalGradient.upper_model_of_toReal_le hxk1_int hdescent
  · -- In the B2 branch, the trajectory rule already gives the desired inequality.
    rcases hB2 k with ⟨i, _, hmodel⟩
    simpa [proximal_gradient_trajectory_iterate] using hmodel

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [ProperSpace E]
variable {f g : E → EReal} {Lf : NNReal}
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
  [Fact (is_convex_function g)]

-- Proof sketch: `uses_proximal_gradient_backtracking_B2_rule_accepts` gives the canonical
-- acceptance owner at the iterate `x^k`. The prox-gradient trajectory step and
-- `prox_grad_operator_eq_singleton` identify the realized successor `x^(k+1)` with the
-- single-valued prox-gradient operator used in that acceptance predicate, so the stored operator
-- inequality rewrites to the trajectory-level upper-model inequality.
/-- In a proper inner product space with proper lower semicontinuous convex `g`, and with
`f` nowhere equal to `⊥`, least-accepted operator-based B2 backtracking gives the geometric
trial and quadratic upper model at each realized successor. -/
theorem uses_proximal_gradient_backtracking_B2_rule_upperModel
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    {x : ℕ → E} {L : ℕ → PosReal}
    {htraj : is_proximal_gradient_trajectory f g x L}
    {s : PosReal} {η : ProximalGradientBacktrackingGrowthFactor}
    (hrule : uses_proximal_gradient_backtracking_B2_rule f g x L htraj s η) :
    ProximalGradient.B2UpperModelRule f g x L htraj s η := by
  intro k
  rcases hrule k with ⟨i, hi, hLk⟩
  refine ⟨i, hLk, ?_⟩
  let xk := proximal_gradient_trajectory_iterate htraj k
  have hfxk_val : f (xk : E) = (((f (xk : E)).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp (interior_subset xk.2)).ne (hf_ne_bot _)).symm
  have haccepts :
      proximal_gradient_backtracking_B2_accepts f g (L k) xk := by
    -- The stronger B2 owner already certifies acceptance of the chosen trial curvature.
    simpa [xk] using uses_proximal_gradient_backtracking_B2_rule_accepts hrule k
  have hmodel :
      f (T[L k, f, g] xk) ≤
        (((f (xk : E)).toReal +
            inner ℝ (∇ (fun y ↦ (f y).toReal) (xk : E)) (T[L k, f, g] xk - (xk : E)) +
            ((L k : ℝ) / 2) * ‖T[L k, f, g] xk - (xk : E)‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    have haccepts' := (proximal_gradient_backtracking_B2_accepts_iff f g (L k) xk).1 haccepts
    rw [hfxk_val] at haccepts'
    simpa [EReal.coe_add, add_assoc] using haccepts'
  -- Rewrite the accepted operator point as the realized successor iterate.
  simpa [xk, proximal_gradient_trajectory_succ_eq_operator htraj k] using hmodel

-- Smooth descent gives the upper model at consecutive iterates for constant curvature.
-- The B2 branch gives the upper model directly. The operator identifies the realized
-- successor with the point used in the acceptance test.
/-- In a proper inner product space with proper lower semicontinuous convex `g`, suppose
`f` is nowhere `⊥` and `f.toReal` is `L_f`-smooth on the interior of its convex effective
domain, which contains the effective domain of `g`. A constant-or-B2 schedule then passes
the operator-based B2 acceptance test at each iterate. -/
theorem proximal_gradient_constant_or_backtracking_B2_stepsize_accepts
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hrule : ProximalGradient.ConstantOrB2Rule f g Lf x L htraj)
    (k : ℕ) :
    proximal_gradient_backtracking_B2_accepts
      f g (L k) (proximal_gradient_trajectory_iterate htraj k) := by
  let xk := proximal_gradient_trajectory_iterate htraj k
  have hfxk_val : f (xk : E) = (((f (xk : E)).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp (interior_subset xk.2)).ne (hf_ne_bot _)).symm
  have hmodel :=
    ProximalGradient.ConstantOrB2Rule.upper_model
      hf_effective_domain_convex
      hg_effective_domain_subset_interior_f_effective_domain
      hf_toReal_smooth_on_interior_effective_domain
      htraj hrule k
  refine (proximal_gradient_backtracking_B2_accepts_iff f g (L k) xk).2 ?_
  -- Rewrite the base value through `toReal` and identify the realized successor iterate.
  rw [hfxk_val]
  simpa [xk, proximal_gradient_trajectory_succ_eq_operator htraj k, EReal.coe_add, add_assoc] using!
    hmodel

/-- In a proper inner product space with proper lower semicontinuous convex `g`, suppose
`f` is nowhere `⊥` and `f.toReal` is `L_f`-smooth on the interior of its convex effective
domain, which contains the effective domain of `g`. At any interior base point a trial
curvature at least `L_f` passes the B2 acceptance test. -/
lemma ProximalGradient.B2.accepts_of_lf_le
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    {y : interior (effective_domain f)} {Lbar : PosReal}
    (hLbar : (Lf : ℝ) ≤ (Lbar : ℝ)) :
    proximal_gradient_backtracking_B2_accepts f g Lbar y := by
  let xNext : E := T[Lbar, f, g] y
  have hxNext_int : xNext ∈ interior (effective_domain f) := by
    -- Domain preservation keeps the prox-gradient image inside `interior (effective_domain f)`.
    simpa [xNext] using
      prox_grad_operator_mem_interior_effective_domain_f
        f
        g
        Lf
        hf_ne_bot
        hf_effective_domain_convex
        hg_effective_domain_subset_interior_f_effective_domain
        hf_toReal_smooth_on_interior_effective_domain
        Lbar y
  have hdescentLf :
      (f xNext).toReal ≤
        (f (y : E)).toReal +
          inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (xNext - (y : E)) +
          ((Lf : ℝ) / 2) * ‖xNext - (y : E)‖ ^ (2 : ℕ) := by
    -- Smooth descent supplies the quadratic upper model at the base point `y` and prox point `xNext`.
    simpa [xNext, norm_sub_rev] using
      (is_l_smooth_on_descent_lemma
        hf_effective_domain_convex.interior
        hf_toReal_smooth_on_interior_effective_domain
        y.2
        hxNext_int)
  have hdescentLbar :
      (f xNext).toReal ≤
        (f (y : E)).toReal +
          inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (xNext - (y : E)) +
          ((Lbar : ℝ) / 2) * ‖xNext - (y : E)‖ ^ (2 : ℕ) := by
    -- Enlarging the curvature coefficient from `L_f` to `Lbar` preserves the inequality.
    have hnorm_nonneg : 0 ≤ ‖xNext - (y : E)‖ ^ (2 : ℕ) := by
      positivity
    nlinarith
  have hy_val : f (y : E) = (((f (y : E)).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp (interior_subset y.2)).ne (hf_ne_bot _)).symm
  have hmodel :
      f xNext ≤
        (((f (y : E)).toReal +
            inner ℝ (∇ (fun z ↦ (f z).toReal) (y : E)) (xNext - (y : E)) +
            ((Lbar : ℝ) / 2) * ‖xNext - (y : E)‖ ^ (2 : ℕ) : ℝ) : EReal) := by
    exact ProximalGradient.upper_model_of_toReal_le hxNext_int hdescentLbar
  refine (proximal_gradient_backtracking_B2_accepts_iff f g Lbar y).2 ?_
  -- Convert the real right-hand side into the canonical acceptance predicate.
  rw [hy_val]
  simpa [xNext, EReal.coe_add, add_assoc] using hmodel

/-- In a proper inner product space with proper lower semicontinuous convex `g`, suppose
`f` is nowhere `⊥` and `f.toReal` is `L_f`-smooth on the interior of its convex effective
domain, which contains the effective domain of `g`. The least-accepted B2 curvature lies
between the previous curvature and `max {η L_f, L_prev}`. At index zero the previous
curvature is the seed. -/
lemma ProximalGradient.B2.local_bounds
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    {x : ℕ → E} {L : ℕ → PosReal} {s : PosReal}
    {η : ProximalGradientBacktrackingGrowthFactor}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hB2 : uses_proximal_gradient_backtracking_B2_rule f g x L htraj s η)
    (k : ℕ) :
    let LPrev := proximal_gradient_backtracking_B2_previous_stepsize s L k
    (LPrev : ℝ) ≤ (L k : ℝ) ∧
      (L k : ℝ) ≤ max ((η : ℝ) * (Lf : ℝ)) (LPrev : ℝ) := by
  rcases hB2 k with ⟨i, hi, hLk⟩
  dsimp
  constructor
  · -- Every accepted B2 trial has the form `L_prev * η^i`, so it is at least `L_prev`.
    rw [hLk, proximal_gradient_backtracking_trial_stepsize_coe]
    have hηge1 : (1 : ℝ) ≤ (η : ℝ) := le_of_lt η.2
    have hLPrev_nonneg :
        0 ≤ (proximal_gradient_backtracking_B2_previous_stepsize s L k : ℝ) := by
      exact le_of_lt (proximal_gradient_backtracking_B2_previous_stepsize s L k).2
    exact le_mul_of_one_le_right hLPrev_nonneg (one_le_pow₀ hηge1)
  · cases i with
    | zero =>
        -- If the first geometric trial is accepted, then the chosen curvature is exactly `L_prev`.
        rw [hLk, proximal_gradient_backtracking_trial_stepsize_coe]
        simp
    | succ m =>
        let LPrev : PosReal := proximal_gradient_backtracking_B2_previous_stepsize s L k
        let Ltrial : PosReal := proximal_gradient_backtracking_trial_stepsize LPrev η m
        have hreject :
            ¬ proximal_gradient_backtracking_B2_accepts
                f g Ltrial (proximal_gradient_trajectory_iterate htraj k) := by
          exact is_backtracking_procedure_B2_index_minimal hi (Nat.lt_succ_self m)
        have htrial_lt_lf : (Ltrial : ℝ) < (Lf : ℝ) := by
          refine lt_of_not_ge fun hnot ↦ ?_
          exact hreject <|
            ProximalGradient.B2.accepts_of_lf_le
              hf_effective_domain_convex
              hg_effective_domain_subset_interior_f_effective_domain
              hf_toReal_smooth_on_interior_effective_domain
              hf_ne_bot
              hnot
        have haccepted_eq :
            (L k : ℝ) = (Ltrial : ℝ) * (η : ℝ) := by
          simp [hLk, Ltrial, LPrev, proximal_gradient_backtracking_trial_stepsize_coe,
            pow_succ, mul_assoc]
        have haccepted_lt :
            (L k : ℝ) < (η : ℝ) * (Lf : ℝ) := by
          have hη_pos : 0 < (η : ℝ) := lt_trans zero_lt_one η.2
          rw [haccepted_eq]
          nlinarith
        exact le_trans (le_of_lt haccepted_lt) (le_max_left _ _)

/-- In a proper inner product space with proper lower semicontinuous convex `g`, suppose
`f` is nowhere `⊥` and `f.toReal` is `L_f`-smooth on the interior of its convex effective
domain, which contains the effective domain of `g`. Least-accepted B2 backtracking from
seed `s` with growth factor `η` satisfies `s ≤ L_k ≤ max {η L_f, s}` at every iteration. -/
theorem proximal_gradient_backtracking_B2_stepsize_bounds
    (hf_ne_bot : ∀ y, f y ≠ ⊥)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (hf_toReal_smooth_on_interior_effective_domain :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (s : PosReal) (η : ProximalGradientBacktrackingGrowthFactor)
    (hrule : uses_proximal_gradient_backtracking_B2_rule f g x L htraj s η)
    (k : ℕ) :
    (s : ℝ) ≤ (L k : ℝ) ∧
      (L k : ℝ) ≤ max (((η : ℝ) * (Lf : ℝ))) (s : ℝ) := by
  induction k with
  | zero =>
      -- The initial comparison uses the seed curvature `s` as the previous trial.
      have hlocal :=
        ProximalGradient.B2.local_bounds
          hf_effective_domain_convex
          hg_effective_domain_subset_interior_f_effective_domain
          hf_toReal_smooth_on_interior_effective_domain
          hf_ne_bot
          htraj hrule 0
      simpa [proximal_gradient_backtracking_B2_previous_stepsize_zero] using hlocal
  | succ k ih =>
      have hlocal :=
        ProximalGradient.B2.local_bounds
          hf_effective_domain_convex
          hg_effective_domain_subset_interior_f_effective_domain
          hf_toReal_smooth_on_interior_effective_domain
          hf_ne_bot
          htraj hrule (k + 1)
      have hmono : (L k : ℝ) ≤ (L (k + 1) : ℝ) := by
        simpa [proximal_gradient_backtracking_B2_previous_stepsize_succ] using hlocal.1
      have hstep :
          (L (k + 1) : ℝ) ≤ max ((η : ℝ) * (Lf : ℝ)) (L k : ℝ) := by
        simpa [proximal_gradient_backtracking_B2_previous_stepsize_succ] using hlocal.2
      constructor
      · -- Monotonicity from the local comparison propagates the lower bound `s ≤ L_k`.
        exact le_trans ih.1 hmono
      · -- The upper bound propagates through the monotone `max`.
        have hmax_le :
            max ((η : ℝ) * (Lf : ℝ)) (L k : ℝ) ≤
              max ((η : ℝ) * (Lf : ℝ)) (s : ℝ) := by
          exact max_le (le_max_left _ _) ih.2
        exact le_trans hstep hmax_le

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

section

variable {f : E → ℝ} {g : E → EReal} {Lf : NNReal}
variable [hg_proper : IsProperExtendedRealFunction g] [hg_closed : Fact (LowerSemicontinuous g)]
  [hg_convex : Fact (is_convex_function g)]

/-- If `f` is globally `L_f`-smooth, any positive B3 trial curvature at least `L_f` passes
the quadratic upper-model test at the extrapolated point `y^k`. -/
lemma backtracking_B3_accepts_of_stepsize_ge_Lf
    (hf_smooth : is_l_smooth_on f Set.univ Lf)
    {y : ℕ → E} (k : ℕ) {Lbar : PosReal}
    (hLbar : (Lf : ℝ) ≤ (Lbar : ℝ)) :
    proximal_gradient_backtracking_B2_accepts
      f.toEReal g Lbar (interior_effective_domain_point_of_real f (y k)) := by
  let xNext : E := T[Lbar; f, g] (y k)
  have hdescentLf :
      f xNext ≤
        f (y k) +
          inner ℝ (∇ f (y k)) (xNext - y k) +
          ((Lf : ℝ) / 2) * ‖xNext - y k‖ ^ (2 : ℕ) := by
    -- Global smoothness gives the quadratic upper model at the extrapolated point `y^k`.
    simpa [xNext, norm_sub_rev] using
      (is_l_smooth_on_univ_descent_lemma hf_smooth (y k) (T[Lbar; f, g] (y k)))
  have hdescentLbar :
      f xNext ≤
        f (y k) +
          inner ℝ (∇ f (y k)) (xNext - y k) +
          ((Lbar : ℝ) / 2) * ‖xNext - y k‖ ^ (2 : ℕ) := by
    -- Enlarging the curvature coefficient from `L_f` to `Lbar` preserves the bound.
    have hnorm_nonneg : 0 ≤ ‖xNext - y k‖ ^ (2 : ℕ) := by
      positivity
    nlinarith
  -- Repackage the displayed real inequality as the canonical B3 acceptance predicate.
  exact
    (proximal_gradient_backtracking_B2_accepts_iff_fista_upper_model f g Lbar (y k)).2
      hdescentLbar

/-- For a globally `L_f`-smooth term, the curvature accepted by B3 is at least the previous
curvature `L_prev` and at most `max {η L_f, L_prev}`. The previous curvature is the seed
at the first iteration and the last accepted curvature thereafter. -/
lemma backtracking_B3_local_stepsize_bounds
    (hf_smooth : is_l_smooth_on f Set.univ Lf)
    {y : ℕ → E} {L : ℕ → PosReal} {s : PosReal}
    {η : ProximalGradientBacktrackingGrowthFactor}
    (hrule : uses_backtracking_procedure_B3_rule f g y L s η)
    (k : ℕ) :
    let LPrev := proximal_gradient_backtracking_B2_previous_stepsize s L k
    (LPrev : ℝ) ≤ (L k : ℝ) ∧
      (L k : ℝ) ≤ max ((η : ℝ) * (Lf : ℝ)) (LPrev : ℝ) := by
  rcases hrule k with ⟨i, hi, hLk⟩
  dsimp
  constructor
  · -- Every accepted B3 trial is `L_prev * η^i`, so it is at least `L_prev`.
    rw [hLk, proximal_gradient_backtracking_trial_stepsize_coe]
    have hηge1 : (1 : ℝ) ≤ (η : ℝ) := le_of_lt η.2
    have hLPrev_nonneg :
        0 ≤ (proximal_gradient_backtracking_B2_previous_stepsize s L k : ℝ) := by
      exact le_of_lt (proximal_gradient_backtracking_B2_previous_stepsize s L k).2
    exact le_mul_of_one_le_right hLPrev_nonneg (one_le_pow₀ hηge1)
  · cases i with
    | zero =>
        -- If the first trial is already accepted, then the chosen curvature is exactly `L_prev`.
        rw [hLk, proximal_gradient_backtracking_trial_stepsize_coe]
        simp
    | succ m =>
        let LPrev : PosReal := proximal_gradient_backtracking_B2_previous_stepsize s L k
        let Ltrial : PosReal := proximal_gradient_backtracking_trial_stepsize LPrev η m
        have hreject :
            ¬ proximal_gradient_backtracking_B2_accepts
                f.toEReal g Ltrial (interior_effective_domain_point_of_real f (y k)) := by
          exact is_backtracking_procedure_B2_index_minimal hi (Nat.lt_succ_self m)
        have htrial_lt_lf : (Ltrial : ℝ) < (Lf : ℝ) := by
          -- The rejected predecessor cannot be at least `L_f`, because such trials always accept.
          refine lt_of_not_ge fun hnot ↦ ?_
          exact hreject <| backtracking_B3_accepts_of_stepsize_ge_Lf hf_smooth k hnot
        have haccepted_eq :
            (L k : ℝ) = (Ltrial : ℝ) * (η : ℝ) := by
          simp [hLk, Ltrial, LPrev, proximal_gradient_backtracking_trial_stepsize_coe,
            pow_succ, mul_assoc]
        have haccepted_lt :
            (L k : ℝ) < (η : ℝ) * (Lf : ℝ) := by
          -- The accepted trial is one extra factor of `η` above the rejected predecessor.
          have hη_pos : 0 < (η : ℝ) := lt_trans zero_lt_one η.2
          rw [haccepted_eq]
          nlinarith
        exact le_trans (le_of_lt haccepted_lt) (le_max_left _ _)

/-- If the curvature estimates are generated by backtracking procedure B3 with
initial value `L_(-1) = s`, multiplier `η > 1`, and a globally `L_f`-smooth convex term `f`,
then for every iteration `k` the accepted stepsize satisfies `s ≤ L_k ≤ max {η L_f, s}`.
Equivalently, when `L_f > 0`, this is the bound `β L_f ≤ L_k ≤ α L_f` with
`α = max {η, s / L_f}` and `β = s / L_f`. -/
theorem uses_backtracking_procedure_B3_rule_stepsize_bounds
    (hf_smooth : is_l_smooth_on f Set.univ Lf)
    (hf_convex : ConvexOn ℝ Set.univ f)
    {y : ℕ → E} {L : ℕ → PosReal}
    (s : PosReal) (η : ProximalGradientBacktrackingGrowthFactor)
    (hrule : uses_backtracking_procedure_B3_rule f g y L s η)
    (k : ℕ) :
    (s : ℝ) ≤ (L k : ℝ) ∧
      (L k : ℝ) ≤ max ((η : ℝ) * (Lf : ℝ)) (s : ℝ) := by
  have _ := hf_convex
  induction k with
  | zero =>
      -- The initial comparison uses the seed curvature `s` as the previous trial.
      have hlocal :=
        backtracking_B3_local_stepsize_bounds hf_smooth hrule 0
      simpa [proximal_gradient_backtracking_B2_previous_stepsize_zero] using hlocal
  | succ k ih =>
      have hlocal :=
        backtracking_B3_local_stepsize_bounds hf_smooth hrule (k + 1)
      have hmono : (L k : ℝ) ≤ (L (k + 1) : ℝ) := by
        -- The local lower bound identifies the previous trial with `L k`.
        simpa [proximal_gradient_backtracking_B2_previous_stepsize_succ] using hlocal.1
      have hstep :
          (L (k + 1) : ℝ) ≤ max ((η : ℝ) * (Lf : ℝ)) (L k : ℝ) := by
        -- The local upper bound is the one-step overshoot cap.
        simpa [proximal_gradient_backtracking_B2_previous_stepsize_succ] using hlocal.2
      constructor
      · -- Monotonicity propagates the lower bound `s ≤ L_k`.
        exact le_trans ih.1 hmono
      · -- The upper bound propagates through the monotonicity of `max` in the second slot.
        have hmax_le :
            max ((η : ℝ) * (Lf : ℝ)) (L k : ℝ) ≤
              max ((η : ℝ) * (Lf : ℝ)) (s : ℝ) := by
          exact max_le (le_max_left _ _) ih.2
        exact le_trans hstep hmax_le

end

/-- Under the constant curvature rule, each `L_k = L_f` and `α = 1`. Under backtracking
procedure B3 along `y` with seed `s` and growth factor `η`, the rule requires `L_f > 0`
and sets `α = max {η, s / L_f}`. -/
def fast_proximal_gradient_sublinear_rate_stepsize_rule
    (f : E → ℝ) (g : E → EReal) (Lf : NNReal) [hg_proper : IsProperExtendedRealFunction g]
    [hg_closed : Fact (LowerSemicontinuous g)] [hg_convex : Fact (is_convex_function g)]
    (y : ℕ → E) (L : ℕ → PosReal) (α : ℝ) : Prop :=
  (α = 1 ∧ uses_proximal_gradient_Lf_stepsize_rule Lf L) ∨
    0 < (Lf : ℝ) ∧ ∃ s : PosReal, ∃ η : ProximalGradientBacktrackingGrowthFactor,
      α = max (η : ℝ) ((s : ℝ) / (Lf : ℝ)) ∧
        uses_backtracking_procedure_B3_rule f g y L s η

-- Proof sketch: in the constant branch, `L_0 = L_f` and `L_0` is positive because it is a
-- `PosReal`. In the B3 branch, the required positivity witness is stored explicitly in the rule.
/-- The shared fast proximal-gradient stepsize rule forces the smoothness constant `L_f` to be
positive. -/
theorem fast_proximal_gradient_sublinear_rate_stepsize_rule_lf_pos
    (f : E → ℝ) (g : E → EReal) (Lf : NNReal) [hg_proper : IsProperExtendedRealFunction g]
    [hg_closed : Fact (LowerSemicontinuous g)] [hg_convex : Fact (is_convex_function g)]
    {y : ℕ → E} {L : ℕ → PosReal} {α : ℝ}
    (hrule : fast_proximal_gradient_sublinear_rate_stepsize_rule f g Lf y L α) :
    0 < (Lf : ℝ) := by
  rcases hrule with ⟨_, hLf_rule⟩ | ⟨hLf_pos, _, _, _, _⟩
  · -- The exact constant rule already forces `L_f` to be positive.
    exact uses_proximal_gradient_Lf_stepsize_rule_lf_pos hLf_rule
  · -- The B3 branch records the required positivity explicitly.
    exact hLf_pos

-- Proof sketch: in the constant-rule case, use the global `L_f`-smoothness inequality at `y^k`
-- and specialize `uses_proximal_gradient_Lf_stepsize_rule Lf L` at `k`. In the
-- backtracking case, the conclusion is exactly
-- `uses_backtracking_procedure_B3_rule_accepts hrule k`.
/-- If `f` is globally `L_f`-smooth, curvature estimates chosen by the constant rule
`L_k = L_f` or by backtracking procedure B3 satisfy the quadratic upper-model inequality
at each point `y^k`. -/
theorem fast_proximal_gradient_sublinear_rate_stepsize_rule_accepts
    (f : E → ℝ) (g : E → EReal) (Lf : NNReal) [hg_proper : IsProperExtendedRealFunction g]
    [hg_closed : Fact (LowerSemicontinuous g)] [hg_convex : Fact (is_convex_function g)]
    (hf_smooth : is_l_smooth_on f Set.univ Lf)
    {α : ℝ}
    {y : ℕ → E} {L : ℕ → PosReal}
    (hrule : fast_proximal_gradient_sublinear_rate_stepsize_rule f g Lf y L α)
    (k : ℕ) :
    let xNext := T[L k; f, g] (y k)
    f xNext ≤
      f (y k) +
        inner ℝ (∇ f (y k)) (xNext - y k) +
        ((L k : ℝ) / 2) * ‖xNext - y k‖ ^ (2 : ℕ) := by
  rcases hrule with ⟨_, hLf_rule⟩ | ⟨_, s, η, _, hB3⟩
  · let LfPos : PosReal := hLf_rule.stepsize
    have hLk : L k = LfPos := by
      apply Subtype.ext
      exact hLf_rule k
    -- The constant branch is the global smoothness descent lemma at the point `y^k`.
    have hdescent :
        let xNext := T[LfPos; f, g] (y k)
        f xNext ≤
          f (y k) +
            inner ℝ (∇ f (y k)) (xNext - y k) +
            ((LfPos : ℝ) / 2) * ‖xNext - y k‖ ^ (2 : ℕ) := by
      simpa [LfPos, PosReal.coe_toNNReal, norm_sub_rev] using
        (is_l_smooth_on_univ_descent_lemma hf_smooth (y k) (T[LfPos; f, g] (y k)))
    -- Rewriting `L k` to the constant stepsize closes the displayed inequality.
    simpa [hLk] using hdescent
  · -- The B3 branch is exactly the accepted-trial bridge proved above.
    exact uses_backtracking_procedure_B3_rule_accepts hB3 k

end
