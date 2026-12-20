/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Iteration

/-!
# Backtracking rules for proximal gradient

Each rule selects the first accepted curvature from a geometric sequence
of trials. B1 starts from a fixed seed and tests sufficient decrease of
the composite objective in terms of the gradient mapping. B2 starts
from the previous curvature estimate and tests a quadratic upper model
of the smooth summand at the trial proximal point. B3 applies that
upper-model test along the base-point sequence used by FISTA.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- A proximal-gradient backtracking decrease fraction is a positive real parameter strictly less than `1`. -/
abbrev ProximalGradientBacktrackingDecreaseFraction := { γ : PosReal // (γ : ℝ) < 1 }

/-- A proximal-gradient backtracking growth factor is a positive real parameter strictly greater than `1`. -/
abbrev ProximalGradientBacktrackingGrowthFactor := { η : PosReal // (1 : ℝ) < (η : ℝ) }

/-- The geometric trial curvature `s η^i` used by backtracking procedure B1 is positive. -/
theorem proximal_gradient_backtracking_trial_stepsize_pos
    (s : PosReal) (η : ProximalGradientBacktrackingGrowthFactor) (i : ℕ) :
    0 < (s : ℝ) * (η : ℝ) ^ i := by
  have hs : 0 < (s : ℝ) := s.2
  have hη : 0 < (η : ℝ) := lt_trans zero_lt_one η.2
  exact mul_pos hs (pow_pos hη i)

/-- The `i`-th trial curvature parameter in backtracking procedure B1 is the positive real `s η^i`. -/
def proximal_gradient_backtracking_trial_stepsize
    (s : PosReal) (η : ProximalGradientBacktrackingGrowthFactor) (i : ℕ) : PosReal :=
  ⟨(s : ℝ) * (η : ℝ) ^ i,
    proximal_gradient_backtracking_trial_stepsize_pos s η i⟩

/-- Coercing the `i`-th B1 trial curvature to `ℝ` gives the formula `s η^i`. -/
@[simp] theorem proximal_gradient_backtracking_trial_stepsize_coe
    (s : PosReal) (η : ProximalGradientBacktrackingGrowthFactor) (i : ℕ) :
    (proximal_gradient_backtracking_trial_stepsize s η i : ℝ) =
      (s : ℝ) * (η : ℝ) ^ i := by
  rfl

/-- The next geometric backtracking trial curvature is the current trial curvature
multiplied by the growth factor `η`. -/
theorem ProximalGradient.Backtracking.trial_succ_coe
    (s : PosReal) (η : ProximalGradientBacktrackingGrowthFactor)
    (n : ℕ) :
    (proximal_gradient_backtracking_trial_stepsize s η (n + 1) : ℝ) =
      (η : ℝ) * (proximal_gradient_backtracking_trial_stepsize s η n : ℝ) := by
  -- Unfold the geometric trial family and rewrite `η^(n+1)` as `η * η^n`.
  simp [proximal_gradient_backtracking_trial_stepsize_coe, pow_succ, mul_assoc, mul_left_comm,
    mul_comm]

/-- The sufficient-decrease test used in backtracking procedure B1 accepts `L` at `x` exactly when the composite objective is decreased by the stated gradient-mapping bound. -/
def proximal_gradient_backtracking_accepts
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (γ : ProximalGradientBacktrackingDecreaseFraction) (L : PosReal)
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (x : effective_domain g) : Prop :=
  let xInterior : interior (effective_domain f) :=
    ⟨(x : E), hg_effective_domain_subset_interior_f_effective_domain x.property⟩
  ((((γ : ℝ) / (L : ℝ)) *
      ‖G[L, f, g] xInterior‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
    (f + g) (x : E) - (f + g) (T[L, f, g] xInterior)

/-- The B1 acceptance test is exactly the displayed sufficient-decrease inequality for the trial parameter `L`. -/
theorem proximal_gradient_backtracking_accepts_iff
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (γ : ProximalGradientBacktrackingDecreaseFraction) (L : PosReal)
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (x : effective_domain g) :
    proximal_gradient_backtracking_accepts
      f g γ L hg_effective_domain_subset_interior_f_effective_domain x ↔
      let xInterior :=
        (⟨(x : E), hg_effective_domain_subset_interior_f_effective_domain x.property⟩ :
          interior (effective_domain f))
      ((((γ : ℝ) / (L : ℝ)) *
          ‖G[L, f, g] xInterior‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
        (f + g) (x : E) - (f + g) (T[L, f, g] xInterior) := Iff.rfl

/-- Algorithm B1 records acceptance and strict minimality of a geometric trial index. -/
class is_backtracking_procedure_B1_index
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (x : effective_domain g) (i : ℕ) : Prop where
  accepts :
    proximal_gradient_backtracking_accepts
      f g γ (proximal_gradient_backtracking_trial_stepsize s η i)
      hg_effective_domain_subset_interior_f_effective_domain x
  minimal (j : ℕ) (hj : j < i) :
    ¬ proximal_gradient_backtracking_accepts f g γ
        (proximal_gradient_backtracking_trial_stepsize s η j)
        hg_effective_domain_subset_interior_f_effective_domain x

/-- An accepted B1 backtracking index yields the corresponding acceptance fact as a `Fact` instance. -/
instance is_backtracking_procedure_B1_index_accepts_fact
    {f g : E → EReal} [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    {s : PosReal} {γ : ProximalGradientBacktrackingDecreaseFraction}
    {η : ProximalGradientBacktrackingGrowthFactor}
    {hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f)}
    {x : effective_domain g} {i : ℕ}
    [h : is_backtracking_procedure_B1_index
      f g s γ η
      hg_effective_domain_subset_interior_f_effective_domain x i] :
    Fact
      (proximal_gradient_backtracking_accepts
        f g γ (proximal_gradient_backtracking_trial_stepsize s η i)
        hg_effective_domain_subset_interior_f_effective_domain x) :=
  ⟨h.accepts⟩

/-- A valid B1 backtracking index has an accepted trial curvature `s η^i`. -/
theorem is_backtracking_procedure_B1_index_accepts
    {f g : E → EReal} [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    {s : PosReal} {γ : ProximalGradientBacktrackingDecreaseFraction}
    {η : ProximalGradientBacktrackingGrowthFactor}
    {hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f)}
    {x : effective_domain g} {i : ℕ}
    (hi : is_backtracking_procedure_B1_index
      f g s γ η
      hg_effective_domain_subset_interior_f_effective_domain x i) :
    proximal_gradient_backtracking_accepts
      f g γ (proximal_gradient_backtracking_trial_stepsize s η i)
      hg_effective_domain_subset_interior_f_effective_domain x :=
  hi.accepts

/-- A valid B1 backtracking index is minimal among the accepted geometric trials based on `s`. -/
theorem is_backtracking_procedure_B1_index_minimal
    {f g : E → EReal} [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    {s : PosReal} {γ : ProximalGradientBacktrackingDecreaseFraction}
    {η : ProximalGradientBacktrackingGrowthFactor}
    {hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f)}
    {x : effective_domain g} {i j : ℕ}
    (hi : is_backtracking_procedure_B1_index
      f g s γ η
      hg_effective_domain_subset_interior_f_effective_domain x i)
    (hj : j < i) :
    ¬ proximal_gradient_backtracking_accepts f g γ
        (proximal_gradient_backtracking_trial_stepsize s η j)
        hg_effective_domain_subset_interior_f_effective_domain x :=
  hi.minimal j hj

/-- A proximal-gradient trajectory uses B1 when each iterate has an accepted minimal geometric trial. -/
def uses_proximal_gradient_backtracking_B1_rule
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))
    (x : ℕ → E) (L : ℕ → PosReal)
    (htraj : is_proximal_gradient_trajectory f g x L)
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor) : Prop :=
  ∀ k : ℕ,
    ∃ hxk : (proximal_gradient_trajectory_iterate htraj k : E) ∈ effective_domain g, ∃ i : ℕ,
    is_backtracking_procedure_B1_index
      f g s γ η
      hg_effective_domain_subset_interior_f_effective_domain
      ⟨(proximal_gradient_trajectory_iterate htraj k : E), hxk⟩ i ∧
    L k = proximal_gradient_backtracking_trial_stepsize s η i

section

variable {f g : E → EReal}
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
variable [Fact (is_convex_function g)]
variable
    (hg_effective_domain_subset_interior_f_effective_domain :
      effective_domain g ⊆ interior (effective_domain f))

/-- For a proximal-gradient trajectory using B1, the objective decrease between iterates
`k` and `k + 1` is at least `γ / L k` times the squared gradient-mapping norm at
the accepted curvature `L k`. -/
theorem ProximalGradient.B1.accepted_decrease_at_iterate
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (hbacktrack :
      uses_proximal_gradient_backtracking_B1_rule
        f g
        hg_effective_domain_subset_interior_f_effective_domain
        x L htraj s γ η)
    (k : ℕ) :
    ((((γ : ℝ) / (L k : ℝ)) *
        ‖G[L k, f, g] (proximal_gradient_trajectory_iterate htraj k)‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
      (f + g) (x k) - (f + g) (x (k + 1)) := by
  rcases hbacktrack k with ⟨hxk, i, hi, hLk⟩
  have haccepts := is_backtracking_procedure_B1_index_accepts hi
  let xkEff : effective_domain g :=
    ⟨(proximal_gradient_trajectory_iterate htraj k : E), hxk⟩
  have hxInterior :
      (⟨(xkEff : E),
        hg_effective_domain_subset_interior_f_effective_domain xkEff.property⟩ :
        interior (effective_domain f)) =
        proximal_gradient_trajectory_iterate htraj k := by
    apply Subtype.ext
    rfl
  -- Unfold the accepted B1 decrease test and identify its point data with the trajectory iterate.
  simpa [xkEff, proximal_gradient_backtracking_accepts, hLk, hxInterior,
    proximal_gradient_trajectory_succ_eq_operator htraj k] using! haccepts

end

/-- The acceptance test in backtracking procedure B2 accepts `L` at `x` exactly when the prox-grad
point `T_L(x)` satisfies the quadratic upper-model inequality
`f(T_L(x)) ≤ f(x) + ⟪∇f(x), T_L(x) - x⟫ + (L / 2) ‖T_L(x) - x‖²`. -/
def proximal_gradient_backtracking_B2_accepts
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (L : PosReal) (x : interior (effective_domain f)) : Prop :=
  let xNext := T[L, f, g] x
  f xNext ≤
    f (x : E) +
      ((inner ℝ (∇ (fun y ↦ (f y).toReal) (x : E)) (xNext - (x : E)) +
        ((L : ℝ) / 2) * ‖xNext - (x : E)‖ ^ (2 : ℕ) : ℝ) : EReal)

-- Proof sketch: unfold `proximal_gradient_backtracking_B2_accepts`; the statement is exactly the
-- textbook quadratic upper-model inequality written with the proximal-gradient operator `T_L`.
/-- The B2 acceptance predicate is exactly the displayed quadratic upper-model inequality for the
trial curvature `L`. -/
theorem proximal_gradient_backtracking_B2_accepts_iff
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (L : PosReal) (x : interior (effective_domain f)) :
    proximal_gradient_backtracking_B2_accepts f g L x ↔
      let xNext := T[L, f, g] x
      f xNext ≤
        f (x : E) +
          ((inner ℝ (∇ (fun y ↦ (f y).toReal) (x : E)) (xNext - (x : E)) +
            ((L : ℝ) / 2) * ‖xNext - (x : E)‖ ^ (2 : ℕ) : ℝ) : EReal) :=
  Iff.rfl

/-- The previous curvature estimate used by backtracking procedure B2 is `s` at the initial step
and `L_k` at the next step. -/
def proximal_gradient_backtracking_B2_previous_stepsize
    (s : PosReal) (L : ℕ → PosReal) : ℕ → PosReal
  | 0 => s
  | k + 1 => L k

-- Proof sketch: unfold `proximal_gradient_backtracking_B2_previous_stepsize` at `0`; the
-- recursive equation gives the result immediately.
/-- The initial previous curvature estimate for B2 is `s = L_(-1)`. -/
@[simp] theorem proximal_gradient_backtracking_B2_previous_stepsize_zero
    (s : PosReal) (L : ℕ → PosReal) :
    proximal_gradient_backtracking_B2_previous_stepsize s L 0 = s :=
  rfl

-- Proof sketch: unfold `proximal_gradient_backtracking_B2_previous_stepsize` at `k + 1`; the
-- recursive equation identifies the previous estimate with `L_k`.
/-- At step `k + 1`, the previous B2 curvature estimate is `L_k`. -/
@[simp] theorem proximal_gradient_backtracking_B2_previous_stepsize_succ
    (s : PosReal) (L : ℕ → PosReal) (k : ℕ) :
    proximal_gradient_backtracking_B2_previous_stepsize s L (k + 1) = L k :=
  rfl

/-- An index is a valid backtracking output when its geometric trial is accepted and every
earlier trial fails the quadratic upper-model acceptance test. -/
class is_backtracking_procedure_B2_index
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (LPrev : PosReal) (η : ProximalGradientBacktrackingGrowthFactor)
    (x : interior (effective_domain f)) (i : ℕ) : Prop where
  accepts :
    proximal_gradient_backtracking_B2_accepts f g
      (proximal_gradient_backtracking_trial_stepsize LPrev η i) x
  minimal (j : ℕ) (hj : j < i) :
    ¬ proximal_gradient_backtracking_B2_accepts f g
        (proximal_gradient_backtracking_trial_stepsize LPrev η j) x

/-- An accepted backtracking index yields the corresponding acceptance proposition as a `Fact`
instance. -/
instance is_backtracking_procedure_B2_index_accepts_fact
    {f g : E → EReal} [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    {LPrev : PosReal} {η : ProximalGradientBacktrackingGrowthFactor}
    {x : interior (effective_domain f)} {i : ℕ}
    [h : is_backtracking_procedure_B2_index f g LPrev η x i] :
    Fact
      (proximal_gradient_backtracking_B2_accepts f g
        (proximal_gradient_backtracking_trial_stepsize LPrev η i) x) :=
  ⟨h.accepts⟩

-- Proof sketch: use the `accepts` field of `is_backtracking_procedure_B2_index`; it states that
-- the geometric trial `LPrev η^i` satisfies the B2 acceptance inequality at the current iterate.
/-- A valid backtracking index has an accepted geometric trial curvature. -/
theorem is_backtracking_procedure_B2_index_accepts
    {f g : E → EReal} [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    {LPrev : PosReal} {η : ProximalGradientBacktrackingGrowthFactor}
    {x : interior (effective_domain f)} {i : ℕ}
    (hi : is_backtracking_procedure_B2_index f g LPrev η x i) :
    proximal_gradient_backtracking_B2_accepts f g
      (proximal_gradient_backtracking_trial_stepsize LPrev η i) x :=
  hi.accepts

-- Proof sketch: use the `minimal` field of `is_backtracking_procedure_B2_index`; every earlier
-- trial index `j < i` is required to fail the B2 acceptance test.
/-- A valid backtracking index is minimal among the accepted geometric trials based on its
previous curvature estimate. -/
theorem is_backtracking_procedure_B2_index_minimal
    {f g : E → EReal} [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    {LPrev : PosReal} {η : ProximalGradientBacktrackingGrowthFactor}
    {x : interior (effective_domain f)} {i j : ℕ}
    (hi : is_backtracking_procedure_B2_index f g LPrev η x i)
    (hj : j < i) :
    ¬ proximal_gradient_backtracking_B2_accepts f g
        (proximal_gradient_backtracking_trial_stepsize LPrev η j) x :=
  hi.minimal j hj

/-- A proximal-gradient trajectory follows the geometric backtracking rule when every iterate's
curvature is an accepted minimal trial based on the recursively previous curvature estimate. -/
def uses_proximal_gradient_backtracking_B2_rule
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (x : ℕ → E) (L : ℕ → PosReal)
    (htraj : is_proximal_gradient_trajectory f g x L)
    (s : PosReal) (η : ProximalGradientBacktrackingGrowthFactor) : Prop :=
  ∀ k : ℕ, ∃ i : ℕ,
    is_backtracking_procedure_B2_index
      f g (proximal_gradient_backtracking_B2_previous_stepsize s L k) η
      (proximal_gradient_trajectory_iterate htraj k) i ∧
    L k =
      proximal_gradient_backtracking_trial_stepsize
        (proximal_gradient_backtracking_B2_previous_stepsize s L k) η i

-- Proof sketch: specialize `uses_proximal_gradient_backtracking_B2_rule` at the iteration `k`;
-- the chosen index is accepted by `is_backtracking_procedure_B2_index_accepts`, and the defining
-- equality identifies the actual stepsize `L_k` with that accepted trial.
/-- Under the geometric backtracking rule, each trajectory curvature satisfies the acceptance
inequality at its corresponding iterate. -/
theorem uses_proximal_gradient_backtracking_B2_rule_accepts
    {f g : E → EReal} [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    {x : ℕ → E} {L : ℕ → PosReal}
    {htraj : is_proximal_gradient_trajectory f g x L}
    {s : PosReal} {η : ProximalGradientBacktrackingGrowthFactor}
    (hrule : uses_proximal_gradient_backtracking_B2_rule
      f g x L htraj s η)
    (k : ℕ) :
    proximal_gradient_backtracking_B2_accepts
      f g (L k) (proximal_gradient_trajectory_iterate htraj k) := by
  rcases hrule k with ⟨i, hi, hLk⟩
  rw [hLk]
  exact hi.accepts

/-- The B2 acceptance test for the extended-real lift of `f` at the interior-domain lift
of `y` is equivalent to the real quadratic upper-model inequality for `f` at `y`. -/
theorem proximal_gradient_backtracking_B2_accepts_iff_fista_upper_model
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)] (L : PosReal) (y : E) :
    proximal_gradient_backtracking_B2_accepts
      f.toEReal g L (interior_effective_domain_point_of_real f y) ↔
  let xNext := T[L; f, g] y
  f xNext ≤
    f y +
      inner ℝ (∇ f y) (xNext - y) +
      ((L : ℝ) / 2) * ‖xNext - y‖ ^ (2 : ℕ) := by
  constructor
  · intro haccepts
    -- Expand the canonical B2 predicate at the real base point and drop the `EReal` coercions.
    have haccepts' :=
      (proximal_gradient_backtracking_B2_accepts_iff
        f.toEReal g L (interior_effective_domain_point_of_real f y)).1 haccepts
    exact EReal.coe_le_coe_iff.mp <| by
      simpa [prox_gradient_operator_apply, Function.toEReal, add_assoc] using! haccepts'
  · intro hmodel
    -- Repackage the displayed real inequality as the B2 acceptance predicate.
    refine
      (proximal_gradient_backtracking_B2_accepts_iff
        f.toEReal g L (interior_effective_domain_point_of_real f y)).2 ?_
    exact EReal.coe_le_coe_iff.mpr <| by
      simpa [prox_gradient_operator_apply, Function.toEReal, add_assoc] using! hmodel

/-- A stepsize schedule uses backtracking procedure B3 along a point sequence `y` when, at every
iteration `k`, the accepted curvature estimate `L_k` is the first accepted geometric trial based
on `s` at `k = 0` and on `L_(k-1)` at later steps, evaluated at the point `y^k`. -/
def uses_backtracking_procedure_B3_rule
    (f : E → ℝ) (g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (y : ℕ → E) (L : ℕ → PosReal) (s : PosReal)
    (η : ProximalGradientBacktrackingGrowthFactor) : Prop :=
  ∀ k : ℕ, ∃ i : ℕ,
    is_backtracking_procedure_B2_index
      f.toEReal g
      (proximal_gradient_backtracking_B2_previous_stepsize s L k) η
      (interior_effective_domain_point_of_real f (y k)) i ∧
    L k =
      proximal_gradient_backtracking_trial_stepsize
        (proximal_gradient_backtracking_B2_previous_stepsize s L k) η i

-- Proof sketch: specialize `uses_backtracking_procedure_B3_rule` at the iteration `k`; the chosen
-- index `i` is accepted by `is_backtracking_procedure_B2_index_accepts` for the canonical
-- B2 acceptance test applied to `f.toEReal` at `interior_effective_domain_point_of_real f (y k)`.
-- The bridge theorem
-- `proximal_gradient_backtracking_B2_accepts_iff_fista_upper_model` then rewrites this canonical
-- acceptance predicate as the real quadratic upper-model inequality.
/-- Under backtracking procedure B3, the chosen stepsize `L_k` satisfies the real
quadratic upper-model inequality at the point `y^k`. -/
theorem uses_backtracking_procedure_B3_rule_accepts
    {f : E → ℝ} {g : E → EReal} [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)] {y : ℕ → E} {L : ℕ → PosReal}
    {s : PosReal} {η : ProximalGradientBacktrackingGrowthFactor}
    (hrule : uses_backtracking_procedure_B3_rule f g y L s η)
    (k : ℕ) :
    let xNext := T[L k; f, g] (y k)
    f xNext ≤
      f (y k) +
        inner ℝ (∇ f (y k)) (xNext - y k) +
        ((L k : ℝ) / 2) * ‖xNext - y k‖ ^ (2 : ℕ) := by
  rcases hrule k with ⟨i, hi, hLk⟩
  -- The chosen backtracking index is accepted for the corresponding geometric trial.
  rw [hLk]
  exact
    (proximal_gradient_backtracking_B2_accepts_iff_fista_upper_model
      f g
      (proximal_gradient_backtracking_trial_stepsize
        (proximal_gradient_backtracking_B2_previous_stepsize s L k) η i)
      (y k)).1
      (is_backtracking_procedure_B2_index_accepts hi)

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f g : E → EReal}
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
variable [Fact (is_convex_function g)]
variable (hg_effective_domain_subset_interior_f_effective_domain :
  effective_domain g ⊆ interior (effective_domain f))

/-- Every iterate produced by backtracking rule `B1` is feasible for
the nonsmooth term `g`. -/
lemma proximal_gradient_backtracking_iterate_mem_effective_domain_g
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L)
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    (hB1 : uses_proximal_gradient_backtracking_B1_rule
      f g hg_effective_domain_subset_interior_f_effective_domain x L htraj s γ η)
    (k : ℕ) :
    x k ∈ effective_domain g := by
  rcases hB1 k with ⟨hxk, _, _, _⟩
  simpa [proximal_gradient_trajectory_iterate] using hxk

variable [FiniteDimensional ℝ E] in
/-- Every B1-accepted stepsize is at least the initial trial
stepsize `s`. -/
lemma proximal_gradient_backtracking_B1_stepsize_ge_initial_at_iterate
    {x : ℕ → E} {L : ℕ → PosReal}
    (hg_subset : effective_domain g ⊆ interior (effective_domain f))
    (htraj : is_proximal_gradient_trajectory f g x L)
    (s : PosReal) (γ : ProximalGradientBacktrackingDecreaseFraction)
    (η : ProximalGradientBacktrackingGrowthFactor)
    (hB1 : uses_proximal_gradient_backtracking_B1_rule
      f g hg_subset x L htraj s γ η)
    (k : ℕ) :
    (s : ℝ) ≤ (L k : ℝ) := by
  rcases hB1 k with ⟨_, i, _, hLk⟩
  -- Unfold the accepted B1 trial stepsize and use `η > 1` to bound `η^i` below by `1`.
  rw [hLk, proximal_gradient_backtracking_trial_stepsize_coe]
  have hpow_ge_one : (1 : ℝ) ≤ (η : ℝ) ^ i :=
    one_le_pow₀ (le_of_lt η.2)
  have hs_nonneg : 0 ≤ (s : ℝ) := le_of_lt s.2
  calc
    (s : ℝ) = (s : ℝ) * 1 := by ring
    _ ≤ (s : ℝ) * (η : ℝ) ^ i := by
      exact mul_le_mul_of_nonneg_left hpow_ge_one hs_nonneg

end
