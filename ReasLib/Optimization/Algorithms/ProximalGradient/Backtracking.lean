module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Iteration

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

end
