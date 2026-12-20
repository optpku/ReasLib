/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Basic
public import ReasLib.Optimization.Proximal.Defs
public import ReasLib.Optimization.Proximal.Existence
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.FunctionScaling
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Proximal-gradient steps and trajectories

For positive curvature `L`, the step from an interior point of the
effective domain of the smooth term takes a gradient step of length
`1 / L` and then the proximal set of the penalty scaled by `1 / L`.
A trajectory selects one admissible successor at every iteration.

For a proper lower semicontinuous convex penalty, the proximal step
is a singleton in a proper inner product space. The resulting operator
defines the gradient mapping as `L` times the displacement from the
update back to the input.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The admissible next iterates of one proximal-gradient step from `x` with curvature parameter
`L` are the proximal points of `(1 / L) g` at the forward gradient point
`x - (1 / L) ∇ (f.toReal)(x)`. -/
def proximal_gradient_step (f g : E → EReal) (x : E) (L : Set.Ioi (0 : ℝ)) : Set E :=
  prox[((((1 / (L : ℝ) : ℝ) : EReal) • g))]
    (x - (1 / (L : ℝ) : ℝ) • ∇ (fun y ↦ (f y).toReal) x)

-- Proof sketch: unfold `proximal_gradient_step`; membership is by definition membership in the
-- corresponding proximal set of `(1 / L) g` at the forward gradient point.
/-- A point belongs to `proximal_gradient_step f g x L` exactly when it is a proximal point of the
scaled function `(1 / L) g` at `x - (1 / L) ∇ (f.toReal)(x)`. -/
@[simp] theorem mem_proximal_gradient_step_iff
    {f g : E → EReal} {x xNext : E} {L : Set.Ioi (0 : ℝ)} :
    xNext ∈ proximal_gradient_step f g x L ↔
      xNext ∈ prox[((((1 / (L : ℝ) : ℝ) : EReal) • g))]
        (x - (1 / (L : ℝ) : ℝ) • ∇ (fun y ↦ (f y).toReal) x) := Iff.rfl

/-- A sequence `x^k` follows the proximal gradient method for the composite
objective `f + g` with positive parameters `L_k` when, at every iteration `k`, the current
iterate lies in `int(dom(f))` and the next iterate satisfies
`x^(k+1) ∈ prox_{(1 / L_k) g}(x^k - (1 / L_k) ∇ f(x^k))`. -/
def is_proximal_gradient_trajectory
    (f g : E → EReal) (x : ℕ → E) (L : ℕ → Set.Ioi (0 : ℝ)) : Prop :=
  ∀ k : ℕ,
    x k ∈ interior (effective_domain f) ∧
      x (k + 1) ∈ proximal_gradient_step f g (x k) (L k)

-- Proof sketch: specialize the defining universal clause in
-- `is_proximal_gradient_trajectory f g x L` at the iteration index `k`.
/-- A proximal-gradient trajectory satisfies the interior-domain requirement and the proximal
update rule at each iteration `k`. -/
theorem is_proximal_gradient_trajectory_step
    {f g : E → EReal} {x : ℕ → E} {L : ℕ → Set.Ioi (0 : ℝ)}
    (h : is_proximal_gradient_trajectory f g x L) (k : ℕ) :
    x k ∈ interior (effective_domain f) ∧
      x (k + 1) ∈ proximal_gradient_step f g (x k) (L k) :=
  h k

/-- The current iterate of a proximal-gradient trajectory lies in `interior (effective_domain f)`.
-/
theorem proximal_gradient_trajectory_mem_interior_effective_domain
    {f g : E → EReal} {x : ℕ → E} {L : ℕ → Set.Ioi (0 : ℝ)}
    (htraj : is_proximal_gradient_trajectory f g x L) (k : ℕ) :
    x k ∈ interior (effective_domain f) :=
  (is_proximal_gradient_trajectory_step htraj k).1

/-- The iterate `x^k` of a proximal-gradient trajectory, viewed as a point of
`interior (effective_domain f)`. -/
def proximal_gradient_trajectory_iterate
    {f g : E → EReal} {x : ℕ → E} {L : ℕ → Set.Ioi (0 : ℝ)}
    (htraj : is_proximal_gradient_trajectory f g x L) (k : ℕ) :
    interior (effective_domain f) :=
  ⟨x k, proximal_gradient_trajectory_mem_interior_effective_domain htraj k⟩

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

/-- Under the proper lower semicontinuous convex hypotheses on `g`, every proximal-gradient
step is a singleton. -/
theorem proximal_gradient_step_eq_singleton
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (L : Set.Ioi (0 : ℝ)) (x : E) :
    ∃ y : E, proximal_gradient_step f g x L = {y} := by
  let hg_closed : LowerSemicontinuous g := Fact.out
  let hg_convex : is_convex_function g := Fact.out
  let invL : Set.Ioi (0 : ℝ) :=
    ⟨1 / (L : ℝ), one_div_pos.mpr (show 0 < (L : ℝ) from L.2)⟩
  let hg_scaled :=
    scaled_function_proper_closed_convex_of_pos g inferInstance hg_closed hg_convex invL
  simpa [proximal_gradient_step, invL] using
    prox_eq_singleton_of_proper_closed_convex
      (((invL : EReal) • g))
      hg_scaled.1
      hg_scaled.2.1
      hg_scaled.2.2
      ((x : E) - (1 / (L : ℝ)) • ∇ (fun y ↦ (f y).toReal) (x : E))

/-- For a proper lower semicontinuous convex function `g` and a positive parameter `L`, the
proximal-gradient operator sends each point of the interior effective domain of `f` to the
unique member of its proximal-gradient step. -/
def prox_grad_operator (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)] (L : Set.Ioi (0 : ℝ)) :
    interior (effective_domain f) → E :=
  fun x ↦
    Classical.choose <|
      proximal_gradient_step_eq_singleton f g L (x : E)

@[inherit_doc] scoped[Gradient] notation:max "T[" L ", " f ", " g "]" =>
  prox_grad_operator f g L

/-- The proximal-gradient step is the singleton containing the proximal-gradient operator's
value. -/
theorem prox_grad_operator_eq_singleton
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)]
    (L : Set.Ioi (0 : ℝ)) (x : interior (effective_domain f)) :
    proximal_gradient_step f g (x : E) L =
      {T[L, f, g] x} :=
  Classical.choose_spec <| proximal_gradient_step_eq_singleton f g L (x : E)

variable {f g : E → EReal} [IsProperExtendedRealFunction g]
  [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)] in
/-- In a proper inner product space with proper lower semicontinuous convex `g`, the successor
of a proximal-gradient trajectory is the operator at curvature `L k` applied to the current
iterate. -/
lemma proximal_gradient_trajectory_succ_eq_operator
    {x : ℕ → E} {L : ℕ → PosReal}
    (htraj : is_proximal_gradient_trajectory f g x L) (k : ℕ) :
    x (k + 1) = T[L k, f, g] (proximal_gradient_trajectory_iterate htraj k) := by
  have hstep :
      x (k + 1) ∈
        proximal_gradient_step f g (proximal_gradient_trajectory_iterate htraj k : E) (L k) := by
    simpa [proximal_gradient_trajectory_iterate] using
      (is_proximal_gradient_trajectory_step htraj k).2
  rw
    [prox_grad_operator_eq_singleton
      f
      g
      (L k)
      (proximal_gradient_trajectory_iterate htraj k)] at hstep
  simpa using hstep

/-- The scaled residual of the proximal-gradient operator on the interior effective domain. -/
def gradient_mapping (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)] (L : PosReal) :
    interior (effective_domain f) → E :=
  fun x ↦ (L : ℝ) • ((x : E) - T[L, f, g] x)

@[inherit_doc] scoped[Gradient] notation:max "G[" L ", " f ", " g "]" =>
  gradient_mapping f g L

/-- The gradient mapping evaluates to the scaled residual of the proximal-gradient operator. -/
@[simp] theorem gradient_mapping_apply
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)] (L : PosReal)
    (x : interior (effective_domain f)) :
    G[L, f, g] x = (L : ℝ) • ((x : E) - T[L, f, g] x) := rfl

section CoeReal

variable (f : E → ℝ) (g : E → EReal)
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
  [Fact (is_convex_function g)]

/-- The proximal-gradient operator for a real-valued function `f` evaluates the operator for
`f.toEReal` at the canonical interior-domain point associated to each input. -/
abbrev prox_gradient_operator
    (f : E → ℝ) (g : E → EReal)
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)] (L : Set.Ioi (0 : ℝ)) : E → E :=
  fun x ↦
    T[L, f.toEReal, g] (interior_effective_domain_point_of_real f x)

@[inherit_doc] scoped[Gradient] notation:max "T[" L "; " f ", " g "]" =>
  prox_gradient_operator f g L

/-- Evaluating the real-valued proximal-gradient operator at `x` is evaluating the operator
for `f.toEReal` at the canonical interior-domain point associated to `x`. -/
@[simp] theorem prox_gradient_operator_apply (L : Set.Ioi (0 : ℝ)) (x : E) :
    T[L; f, g] x = T[L, f.toEReal, g] (interior_effective_domain_point_of_real f x) := rfl

/-- The real-valued proximal-gradient mapping is the canonical interior-domain gradient mapping. -/
abbrev prox_gradient_mapping
    (f : E → ℝ) (g : E → EReal)
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)] (L : PosReal) : E → E :=
  fun x ↦ G[L, f.toEReal, g] (interior_effective_domain_point_of_real f x)

syntax:max "G[" term "; " term ", " term "]" : term

set_option quotPrecheck false in
macro_rules
  | `(G[$L; $f, $g]) => `(prox_gradient_mapping $f $g $L)

/-- The real-valued mapping evaluates through the canonical interior-domain point. -/
@[simp] theorem prox_gradient_mapping_apply (L : PosReal) (x : E) :
    G[L; f, g] x = G[L, f.toEReal, g] (interior_effective_domain_point_of_real f x) := rfl

end CoeReal

/-- For a proper lower semicontinuous convex penalty `g` and positive parameter `L`,
the proximal set of the scaled penalty at the forward-gradient point of `f` is the
singleton containing the real-domain proximal-gradient update. -/
lemma prox_gradient_operator_real_eq_singleton_forward
    (f : E → ℝ) (g : E → EReal) (L : PosReal)
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)] (x : E) :
    prox[((((1 / L : PosReal) : EReal) • g))] (x - (1 / (L : ℝ)) • ∇ f x) =
      {T[L; f, g] x} := by
  simpa [proximal_gradient_step] using!
    (prox_grad_operator_eq_singleton f.toEReal g L
      (interior_effective_domain_point_of_real f x))

end
