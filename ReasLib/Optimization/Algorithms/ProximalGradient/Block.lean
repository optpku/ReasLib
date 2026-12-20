/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Group.BlockUpdate
public import ReasLib.Analysis.Convex.SeparableSum
public import ReasLib.Analysis.Convex.FunctionScaling
public import ReasLib.Optimization.Problems.CompositeProblem
public import ReasLib.Optimization.Algorithms.ProximalGradient.Iteration
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Block proximal-gradient problems

A block proximal-gradient step freezes all coordinates except one and applies the
proximal map of the corresponding penalty after a partial-gradient step. The block
gradient mapping is the scaled difference between the old and new block, and reduces
to the ordinary block gradient when that block has zero penalty.

The module records the domain and smoothness assumptions used in cyclic and randomized
block methods. It establishes properness, lower semicontinuity, and convexity for the
separable penalty under the corresponding hypotheses, and records the uniform sublevel
distance bound used in convex cyclic convergence.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapters 11 and 13.
-/

@[expose] public section

noncomputable section

universe u v

open scoped BigOperators Gradient

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, AddZeroClass (Ei i)]

/-- Fixing all blocks except the `i`-th one turns the smooth term `f` into the one-block slice
`d ↦ f(block_coordinate_update x i d)`. -/
def block_coordinate_slice (f : ((i : ι) → Ei i) → EReal)
    (x : (i : ι) → Ei i) (i : ι) : Ei i → ℝ :=
  fun d ↦ (f (block_coordinate_update x i d)).toReal

/-- Evaluating the `i`-th block slice at `d` gives
`(f (x + 𝒰[i] d)).toReal`. -/
@[simp] theorem block_coordinate_slice_apply
    (f : ((i : ι) → Ei i) → EReal) (x : (i : ι) → Ei i) (i : ι) (d : Ei i) :
    block_coordinate_slice f x i d = (f (block_coordinate_update x i d)).toReal :=
  rfl

end

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

/-- The one-block proximal-gradient update determined by the block partial gradient
`block_gradient i x`. -/
def block_partial_prox_grad_point
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : Set.Ioi (0 : ℝ)) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  let hg_scaled := scaled_function_proper_closed_convex_of_pos
    (g i) (hg_proper i) (hg_closed i) (hg_convex i)
      ⟨1 / (M : ℝ), by exact one_div_pos.mpr (show 0 < (M : ℝ) from M.2)⟩
  Classical.choose <|
    prox_eq_singleton_of_proper_closed_convex
      ((((⟨1 / (M : ℝ), by exact one_div_pos.mpr (show 0 < (M : ℝ) from M.2)⟩ : Set.Ioi (0 : ℝ)) : EReal) • g i))
      hg_scaled.1
      hg_scaled.2.1
      hg_scaled.2.2
      (x i - (1 / M : ℝ) • block_gradient i x)

/-- The block partial gradient mapping `G^i_M(x)` is the stepsize-scaled residual of the current
block and its one-block proximal-gradient update. -/
def block_partial_gradient_mapping
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : Set.Ioi (0 : ℝ)) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  (M : ℝ) •
    (x i - block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x)

/-- Evaluating the block partial gradient mapping gives the stepsize-scaled residual
`M • (x_i - T_M^i(x))`. -/
@[simp] theorem block_partial_gradient_mapping_def
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : Set.Ioi (0 : ℝ)) (x : (i : ι) → Ei i) (i : ι) [ProperSpace (Ei i)] :
    block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex M i x =
      (M : ℝ) •
        (x i -
          block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x) :=
  rfl

/-- The one-block proximal-gradient update is the unique point of the corresponding
scaled proximal singleton. -/
theorem block_partial_prox_grad_point_eq_singleton
    (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))
    (M : Set.Ioi (0 : ℝ)) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) :
    prox[((((⟨1 / (M : ℝ), by exact one_div_pos.mpr (show 0 < (M : ℝ) from M.2)⟩ : Set.Ioi (0 : ℝ)) : EReal) • g i))]
      (x i - (1 / M : ℝ) • block_gradient i x) =
        {block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex M i x} := by
  let hscaled :=
    scaled_function_proper_closed_convex_of_pos
      (g i) (hg_proper i) (hg_closed i) (hg_convex i)
      ⟨1 / (M : ℝ), by exact one_div_pos.mpr (show 0 < (M : ℝ) from M.2)⟩
  simpa [block_partial_prox_grad_point, hscaled] using
    (Classical.choose_spec <|
      prox_eq_singleton_of_proper_closed_convex
        ((((⟨1 / (M : ℝ), by exact one_div_pos.mpr (show 0 < (M : ℝ) from M.2)⟩ : Set.Ioi (0 : ℝ)) : EReal) • g i))
        hscaled.1
        hscaled.2.1
        hscaled.2.2
        (x i - (1 / M : ℝ) • block_gradient i x))

end

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)]

/-- A radius `Rα` bounds the positive `α`-sublevel of `f + separableSum g` relative to every point of `XStar`
if each sublevel point `x` satisfies `‖x - xStar‖ ≤ Rα` for every `xStar ∈ XStar`. -/
def SublevelDistanceToEachOptimalPointBound
    (f : ((i : ι) → Ei i) → EReal) (g : (i : ι) → Ei i → EReal)
    (XStar : Set ((i : ι) → Ei i)) (α Rα : PosReal) : Prop :=
  ∀ {x xStar : (i : ι) → Ei i},
    (f + separableSum g) x ≤ ((α : ℝ) : EReal) →
    xStar ∈ XStar →
      ‖x - xStar‖ ≤ (Rα : ℝ)

/-- A fixed-radius pairwise bound controls the distance from a point in the positive
`α`-sublevel of `f + separableSum g` to any point of `XStar`. -/
theorem SublevelDistanceToEachOptimalPointBound.apply
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {XStar : Set ((i : ι) → Ei i)} {α Rα : PosReal}
    (h : SublevelDistanceToEachOptimalPointBound f g XStar α Rα)
    {x xStar : (i : ι) → Ei i}
    (hx : (f + separableSum g) x ≤ ((α : ℝ) : EReal))
    (hxStar : xStar ∈ XStar) :
    ‖x - xStar‖ ≤ (Rα : ℝ) :=
  h hx hxStar

end

section

variable {ι : Type u} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

/-- A block proximal-gradient problem satisfies the blockwise penalty
assumptions, the domain-compatibility and optimizer data, and the one-block gradient/Lipschitz
clauses determined by the explicit block constants `L_i`. -/
class IsBlockProximalGradientProblem
    (f : ((i : ι) → Ei i) → EReal) (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (XStar : Set ((i : ι) → Ei i)) (FOpt : ℝ)
    (Li : (i : ι) → Set.Ioi (0 : ℝ)) : Prop where
  f_ne_bot (x) : f x ≠ ⊥
  block_g_proper (i) : IsProperExtendedRealFunction (g i)
  block_g_closed (i) : LowerSemicontinuous (g i)
  block_g_convex (i) : is_convex_function (g i)
  f_closed : LowerSemicontinuous f
  g_effective_domain_subset_interior_f_effective_domain :
    effective_domain (separableSum g) ⊆ interior (effective_domain f)
  optimal_set_eq :
    XStar =
      unconstrained_problem_solutions
        (f + separableSum g)
  optimal_set_nonempty : XStar.Nonempty
  optimal_value_isGLB :
    IsGLB
      (Set.range (f + separableSum g))
      (FOpt : EReal)
  block_partial_gradient_spec
      (i : ι) {x : (i : ι) → Ei i}
      (hx : x ∈ interior (effective_domain f)) :
      HasFDerivAt (block_coordinate_slice f x i)
        (InnerProductSpace.toDualMap ℝ (Ei i) (block_gradient i x)) 0
  block_partial_gradient_lipschitz
      (i : ι) {x : (i : ι) → Ei i} {d : Ei i}
      (hx : x ∈ interior (effective_domain f))
      (hxd : block_coordinate_update x i d ∈ interior (effective_domain f)) :
      ‖block_gradient i x - block_gradient i (block_coordinate_update x i d)‖ ≤
        (Li i : ℝ) * ‖d‖

/-- The smooth block proximal-gradient assumptions require that each
block penalty `g_i : E_i → (-∞, ∞]` is proper, closed, and convex; the smooth term
`f : (Π i, E_i) → (-∞, ∞]` never takes the value `-∞`, is closed with convex effective domain,
the effective domain of `x ↦ ∑ i, g_i(x_i)` lies in the interior of the effective domain of `f`,
and `x ↦ (f x).toReal` is differentiable and `L_f`-smooth on that interior, so these clauses imply
that `f` is proper; for each block index `i`, the chosen block gradient map
`block_gradient i x = ∇_i f(x)` is the gradient of the one-block slice
`d ↦ f(block_coordinate_update x i d)` at `d = 0` and is `L_i`-Lipschitz along the `i`-th block direction;
and `XStar = X^*` is the nonempty optimal set of the composite objective with optimal value
`FOpt = F_opt`. -/
class BlockProximalGradientAssumptions
    (f : ((i : ι) → Ei i) → EReal) (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (XStar : Set ((i : ι) → Ei i)) (FOpt : ℝ)
    (Lf : NNReal) (Li : (i : ι) → Set.Ioi (0 : ℝ)) : Prop
    extends IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li where
  f_effective_domain_convex : Convex ℝ (effective_domain f)
  f_toReal_smooth_on_interior_effective_domain :
    is_l_smooth_on (fun x ↦ (f x).toReal) (interior (effective_domain f)) Lf

/-- The convex cyclic block proximal-gradient assumptions add convexity of the smooth term
`f` to the standing block assumptions. For each positive level `α`, they also require one
positive radius bounding the distance from every point of the `α`-sublevel of
`f + separableSum g` to every optimizer in `XStar`. -/
class CyclicBlockProximalGradientConvexAssumptions
    (f : ((i : ι) → Ei i) → EReal) (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (XStar : Set ((i : ι) → Ei i)) (FOpt : ℝ)
    (Lf : NNReal) (Li : (i : ι) → PosReal) : Prop
    extends BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li where
  f_convex : is_convex_function f
  bounded_sublevel_distance_to_each_optimal_point (α : PosReal) :
    ∃ Rα : PosReal, SublevelDistanceToEachOptimalPointBound f g XStar α Rα

namespace CyclicBlockProximalGradientConvexAssumptions

variable {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}

variable {Lf : NNReal} {Li : (i : ι) → PosReal}

/-- The uniform pairwise bound on a positive sublevel of `f + separableSum g` also
bounds the distance to the nonempty optimizer set `XStar` on that sublevel. -/
theorem bounded_sublevel_distance_to_optimal_set
    (h : CyclicBlockProximalGradientConvexAssumptions f g block_gradient XStar FOpt Lf Li)
    (α : PosReal) :
    ∃ Rα : PosReal,
      ∀ ⦃x : (i : ι) → Ei i⦄,
        (f + separableSum g) x ≤ ((α : ℝ) : EReal) →
        Metric.infDist x XStar ≤ Rα := by
  rcases h.bounded_sublevel_distance_to_each_optimal_point α with ⟨Rα, hRα⟩
  refine ⟨Rα, ?_⟩
  intro x hx
  rcases h.optimal_set_nonempty with ⟨xStar, hxStar⟩
  refine (Metric.infDist_le_dist_of_mem hxStar).trans ?_
  simpa [dist_eq_norm] using hRα.apply hx hxStar

/-- If the initial objective value is at most a positive level `α`, the radius for
the `α`-sublevel bounds the distance to `XStar` throughout the initial sublevel. -/
theorem bounded_initial_sublevel_distance_to_optimal_set
    (h : CyclicBlockProximalGradientConvexAssumptions f g block_gradient XStar FOpt Lf Li)
    {x0 : (i : ι) → Ei i} {α : PosReal}
    (hx0 : (f + separableSum g) x0 ≤ ((α : ℝ) : EReal)) :
    ∃ Rα : PosReal,
      ∀ ⦃x : (i : ι) → Ei i⦄,
        (f + separableSum g) x ≤ (f + separableSum g) x0 →
        Metric.infDist x XStar ≤ Rα := by
  rcases h.bounded_sublevel_distance_to_optimal_set α with ⟨Rα, hRα⟩
  refine ⟨Rα, ?_⟩
  intro x hx
  exact hRα (hx.trans hx0)

end CyclicBlockProximalGradientConvexAssumptions

/-- Randomized block proximal-gradient assumptions extend the canonical block problem
with convexity of the smooth term and differentiability of its real-valued part
on the interior of its effective domain. -/
class RandomizedBlockProximalGradientAssumptions
    (f : ((i : ι) → Ei i) → EReal) (g : (i : ι) → Ei i → EReal)
    (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
    (XStar : Set ((i : ι) → Ei i)) (FOpt : ℝ)
    (Li : (i : ι) → PosReal) : Prop
    extends IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li where
  f_convex : is_convex_function f
  f_toReal_differentiableOn_interior_effective_domain :
    DifferentiableOn ℝ (fun x ↦ (f x).toReal) (interior (effective_domain f))

/-- The parent block problem carried by randomized block proximal-gradient assumptions. -/
instance RandomizedBlockProximalGradientAssumptions.randomizedProblem
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    [h : RandomizedBlockProximalGradientAssumptions f g block_gradient XStar FOpt Li] :
    IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li :=
  h.toIsBlockProximalGradientProblem

namespace RandomizedBlockProximalGradientAssumptions

/-- Construct randomized assumptions from the canonical block problem and the two additional laws. -/
theorem ofIsBlockProximalGradientProblem
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (hf_convex : is_convex_function f)
    (hfdiff : DifferentiableOn ℝ (fun x ↦ (f x).toReal)
      (interior (effective_domain f))) :
    RandomizedBlockProximalGradientAssumptions f g block_gradient XStar FOpt Li where
  toIsBlockProximalGradientProblem := h
  f_convex := hf_convex
  f_toReal_differentiableOn_interior_effective_domain := hfdiff

/-- A block proximal-gradient problem for a continuous linear pullback inherits the randomized
assumptions when the original function is convex and its real representative is differentiable
on its open effective domain. -/
theorem ofPullback
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → PosReal}
    (L : ((i : ι) → Ei i) →L[ℝ] E)
    (h : IsBlockProximalGradientProblem (fun y ↦ f (L y)) g block_gradient XStar FOpt Li)
    (hf_convex : is_convex_function f)
    (hf_open : IsOpen (effective_domain f))
    (hf_diff : DifferentiableOn ℝ (fun z ↦ (f z).toReal) (effective_domain f)) :
    RandomizedBlockProximalGradientAssumptions
      (fun y ↦ f (L y)) g block_gradient XStar FOpt Li := by
  refine ofIsBlockProximalGradientProblem h ?_ ?_
  · simpa only [is_convex_function, Convex, StarConvex, add_zero, ContinuousLinearMap.coe_coe]
      using!
      is_convex_function_precompose_linearMap_add hf_convex L.toLinearMap 0
  · have hdom : effective_domain (fun y ↦ f (L y)) = L ⁻¹' effective_domain f := by
      ext y
      simp only [mem_effective_domain, Set.mem_preimage]
    rw [hdom, (hf_open.preimage L.continuous).interior_eq]
    exact hf_diff.comp L.differentiable.differentiableOn (fun _ hy ↦ hy)

end RandomizedBlockProximalGradientAssumptions

namespace BlockProximalGradientAssumptions

/-- Forget global smoothness while retaining the randomized block-proximal assumptions. -/
theorem toRandomizedBlockProximalGradientAssumptions
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → PosReal}
    (h : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (hf_convex : is_convex_function f) :
    RandomizedBlockProximalGradientAssumptions f g block_gradient XStar FOpt Li :=
  RandomizedBlockProximalGradientAssumptions.ofIsBlockProximalGradientProblem
    h.toIsBlockProximalGradientProblem hf_convex
    (by
      intro x hx
      exact (h.f_toReal_smooth_on_interior_effective_domain.1 x hx).differentiableWithinAt)

end BlockProximalGradientAssumptions

/-- Smooth block proximal-gradient assumptions imply the block proximal-gradient problem laws. -/
theorem instIsBlockProximalGradientProblemOfBlockProximalGradientAssumptions
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li :=
  h.toIsBlockProximalGradientProblem

namespace IsBlockProximalGradientProblem

/-- The canonical one-block proximal-gradient update attached to a block proximal-gradient problem.
-/
abbrev prox_point
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : Set.Ioi (0 : ℝ)) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  block_partial_prox_grad_point
    g
    block_gradient
    h.block_g_proper
    h.block_g_closed
    h.block_g_convex
    M
    i
    x

/-- The canonical one-block partial gradient mapping attached to a block proximal-gradient problem.
-/
abbrev gradient_mapping
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : Set.Ioi (0 : ℝ)) (i : ι) [ProperSpace (Ei i)] (x : (i : ι) → Ei i) : Ei i :=
  block_partial_gradient_mapping
    g
    block_gradient
    h.block_g_proper
    h.block_g_closed
    h.block_g_convex
    M
    i
    x

/-- Evaluating the problem-level one-block residual map gives the textbook formula
`M • (x_i - T_M^i(x))`. -/
@[simp] theorem gradient_mapping_def
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : Set.Ioi (0 : ℝ)) (x : (i : ι) → Ei i) (i : ι) [ProperSpace (Ei i)] :
    h.gradient_mapping M i x = (M : ℝ) • (x i - h.prox_point M i x) :=
  rfl

/-- The one-block proximal set is the singleton containing the specified block proximal point. -/
theorem prox_point_eq_singleton
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : Set.Ioi (0 : ℝ)) (i : ι) [ProperSpace (Ei i)] (x : (j : ι) → Ei j) :
    prox[((((⟨1 / (M : ℝ), by exact one_div_pos.mpr (show 0 < (M : ℝ) from M.2)⟩ : Set.Ioi (0 : ℝ)) : EReal) • g i))]
      (x i - (1 / M : ℝ) • block_gradient i x) =
        {h.prox_point M i x} := by
  simpa [IsBlockProximalGradientProblem.prox_point] using
    block_partial_prox_grad_point_eq_singleton
      g
      block_gradient
      h.block_g_proper
      h.block_g_closed
      h.block_g_convex
      M
      i
      x

/-- The problem-level one-block prox point lies in the effective domain of the selected block
penalty. -/
theorem prox_point_mem_effective_domain
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : Set.Ioi (0 : ℝ)) (i : ι) [ProperSpace (Ei i)] (x : (j : ι) → Ei j) :
    h.prox_point M i x ∈ effective_domain (g i) := by
  let invM : Set.Ioi (0 : ℝ) := ⟨1 / (M : ℝ), by exact one_div_pos.mpr (show 0 < (M : ℝ) from M.2)⟩
  have hscaled := scaled_function_proper_closed_convex_of_pos
    (g i) (h.block_g_proper i) (h.block_g_closed i) (h.block_g_convex i) invM
  have hmem : h.prox_point M i x ∈
      prox[((invM : EReal) • g i)] (x i - (1 / (M : ℝ)) • block_gradient i x) := by
    rw [show prox[((invM : EReal) • g i)]
        (x i - (1 / (M : ℝ)) • block_gradient i x) = {h.prox_point M i x} from
      h.prox_point_eq_singleton M i x]
    exact Set.mem_singleton _
  have hfinite := proximal_point_mem_effective_domain
    ((invM : EReal) • g i) hscaled.1
    (x i - (1 / (M : ℝ)) • block_gradient i x) hmem
  apply mem_effective_domain.mpr
  apply lt_top_iff_ne_top.mpr
  intro htop
  have hlt := mem_effective_domain.mp hfinite
  simpa [Pi.smul_apply, smul_eq_mul, htop, EReal.coe_mul_top_of_pos invM.2] using hlt

/-- Replacing one block by the problem-level prox point preserves the effective domain of the
block-separable regularizer. -/
theorem block_coordinate_update_prox_point_mem_effective_domain
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (M : Set.Ioi (0 : ℝ)) (x : effective_domain (separableSum g)) (i : ι) [ProperSpace (Ei i)] :
    let x' : (j : ι) → Ei j := x.1
    block_coordinate_update x' i (h.prox_point M i x' - x' i) ∈
      effective_domain (separableSum g) := by
  let x' : (j : ι) → Ei j := x.1
  let xPlus : (j : ι) → Ei j :=
    block_coordinate_update x' i (h.prox_point M i x' - x' i)
  have hx_top : ∀ j, g j (x' j) < ⊤ := by
    intro j
    exact
      mem_effective_domain.mp
        (block_mem_effective_domain_of_mem_separableSum_effective_domain g h.block_g_proper x.2 j)
  have hxPlus_top : ∀ j, g j (xPlus j) < ⊤ := by
    intro j
    by_cases hji : j = i
    · subst j
      have hi_mem : h.prox_point M i x' ∈ effective_domain (g i) :=
        h.prox_point_mem_effective_domain M i x'
      simpa [xPlus, block_coordinate_update] using mem_effective_domain.mp hi_mem
    · simpa [xPlus, block_coordinate_update, hji] using hx_top j
  rw [mem_effective_domain, separableSum_apply]
  exact ereal_sum_lt_top Finset.univ (fun j ↦ g j (xPlus j)) (fun j _ ↦ hxPlus_top j)

/-- Under blockwise completeness, the primitive Fréchet-derivative specification recovers the
usual gradient formulation for the one-block slice. -/

theorem block_partial_gradient_hasGradientAt
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (i : ι) [CompleteSpace (Ei i)] {x : (i : ι) → Ei i}
    (hx : x ∈ interior (effective_domain f)) :
    HasGradientAt (block_coordinate_slice f x i) (block_gradient i x) 0 := by

  rw [hasGradientAt_iff_hasFDerivAt]
  simpa using! h.block_partial_gradient_spec i hx

/-- The blockwise properness assumptions and the domain-compatibility clause force
`effective_domain f` to be nonempty. -/

theorem f_effective_domain_nonempty
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) :
    (effective_domain f).Nonempty := by
  rcases (separableSum_proper g h.block_g_proper).effective_domain_nonempty with ⟨x, hx⟩

  exact ⟨x, interior_subset (h.g_effective_domain_subset_interior_f_effective_domain hx)⟩

/-- Under the block proximal-gradient assumptions, every point of the effective domain
of the block-separable regularizer lies in `interior (effective_domain f)`. -/
theorem mem_interior_effective_domain_of_mem_g_effective_domain
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    {x : (i : ι) → Ei i} (hx : x ∈ effective_domain (separableSum g)) :
    x ∈ interior (effective_domain f) :=
  h.g_effective_domain_subset_interior_f_effective_domain hx

/-- A point in the effective domain of the block-separable regularizer canonically determines a
point of `interior (effective_domain f)` under the block proximal-gradient assumptions. -/
def interior_effective_domain_point
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : effective_domain (separableSum g)) : interior (effective_domain f) :=
  ⟨x, h.mem_interior_effective_domain_of_mem_g_effective_domain x.2⟩

/-- Coercing the canonical interior-domain point attached to
`x ∈ effective_domain (separableSum g)` recovers `x`. -/
@[simp] theorem interior_effective_domain_point_coe
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (x : effective_domain (separableSum g)) :
    ((h.interior_effective_domain_point x : interior (effective_domain f)) :
        ((i : ι) → Ei i)) = x :=
  rfl

/-- The block proximal-gradient assumptions canonically provide properness of `f`. -/

theorem f_proper
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) :
    IsProperExtendedRealFunction f := by
  refine ⟨h.f_ne_bot, h.f_effective_domain_nonempty⟩

/-- The smooth term of a block proximal-gradient problem is proper. -/
theorem instIsProperExtendedRealFunctionOfIsBlockProximalGradientProblem
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li) :
    IsProperExtendedRealFunction f :=
  h.f_proper

end IsBlockProximalGradientProblem

namespace BlockProximalGradientAssumptions

/-- Smooth block proximal-gradient assumptions imply the composite smooth minimization laws
for the aggregate regularizer
`x ↦ ∑ i, g_i(x_i)`. -/

theorem toIsCompositeSmoothMinimizationProblem
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsCompositeSmoothMinimizationProblem
      f (separableSum g) XStar FOpt Lf := by

  refine
    { f_ne_bot := h.f_ne_bot
      g_proper := separableSum_proper g h.block_g_proper
      f_closed := h.f_closed
      g_closed := separableSum_closed g h.block_g_closed
      g_convex := separableSum_convex g h.block_g_proper h.block_g_convex
      f_effective_domain_convex := h.f_effective_domain_convex
      g_effective_domain_subset_interior_f_effective_domain :=
        h.g_effective_domain_subset_interior_f_effective_domain
      f_toReal_smooth_on_interior_effective_domain :=
        h.f_toReal_smooth_on_interior_effective_domain
      optimal_set_eq := h.optimal_set_eq
      optimal_set_nonempty := h.optimal_set_nonempty
      optimal_value_isGLB := h.optimal_value_isGLB }

/-- The induced aggregate regularizer `x ↦ ∑ i, g_i(x_i)` is proper. -/
theorem separableSum_proper
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsProperExtendedRealFunction (separableSum g) :=
  (toIsCompositeSmoothMinimizationProblem h).g_proper

/-- The aggregate regularizer `separableSum g` is proper under the block proximal-gradient assumptions.
-/
theorem instProperSeparableSum
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsProperExtendedRealFunction (separableSum g) :=
  h.separableSum_proper

/-- The induced aggregate regularizer `x ↦ ∑ i, g_i(x_i)` is lower semicontinuous. -/
theorem separableSum_closed
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    LowerSemicontinuous (separableSum g) :=
  (toIsCompositeSmoothMinimizationProblem h).g_closed

/-- The aggregate regularizer `separableSum g` is lower semicontinuous under the block proximal-gradient
assumptions. -/
theorem instFactLowerSemicontinuousSeparableSum
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    Fact (LowerSemicontinuous (separableSum g)) :=
  ⟨h.separableSum_closed⟩

/-- The induced aggregate regularizer `x ↦ ∑ i, g_i(x_i)` is convex. -/
theorem separableSum_convex
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    is_convex_function (separableSum g) :=
  (toIsCompositeSmoothMinimizationProblem h).g_convex

/-- The aggregate regularizer `separableSum g` is convex under the block proximal-gradient assumptions.
-/
theorem instFactIsConvexFunctionSeparableSumOfBlockProximalGradientAssumptions
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    Fact (is_convex_function (separableSum g)) :=
  ⟨h.separableSum_convex⟩

/-- The aggregate `PiLp` regularizer `x ↦ ∑ i, g_i(x_i)` is proper under the block proximal-gradient
assumptions. -/
theorem piLp_separableSum_proper
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    IsProperExtendedRealFunction (PiLp.separableSum g) := by
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei
  refine ⟨fun z ↦ h.separableSum_proper.ne_bot (e z), ?_⟩
  rcases h.separableSum_proper.effective_domain_nonempty with ⟨z, hz⟩
  refine ⟨e.symm z, ?_⟩
  simpa [PiLp.separableSum, e, mem_effective_domain] using hz

/-- The aggregate `PiLp` regularizer `x ↦ ∑ i, g_i(x_i)` is lower semicontinuous under the
block proximal-gradient assumptions. -/
theorem piLp_separableSum_closed
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    Fact (LowerSemicontinuous (PiLp.separableSum g)) := by
  exact ⟨h.separableSum_closed.comp
    (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei).continuous⟩

/-- The aggregate `PiLp` regularizer `x ↦ ∑ i, g_i(x_i)` is convex under the block proximal-gradient
assumptions. -/
theorem piLp_separableSum_convex
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    Fact (is_convex_function (PiLp.separableSum g)) := by
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ Ei
  exact ⟨by simpa [PiLp.separableSum, e] using
    is_convex_function_precompose_linearMap_add h.separableSum_convex e.toLinearMap 0⟩

/-- The aggregate proximal-gradient operator evaluates the canonical proximal-gradient operator
with the separable penalty on the finite L² product. -/
abbrev aggregate_prox_grad_operator
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    [ProperSpace (PiLp 2 Ei)]
    (h : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (L : Set.Ioi (0 : ℝ)) : PiLp 2 Ei → PiLp 2 Ei :=
  -- Local instance justification (proof-local temporary data): h.piLp_separableSum_proper supplies
  -- IsProperExtendedRealFunction (PiLp.separableSum g) required by prox_gradient_operator.
  let _ : IsProperExtendedRealFunction (PiLp.separableSum g) := h.piLp_separableSum_proper
  -- Local instance justification (proof-local temporary data): h.piLp_separableSum_closed supplies
  -- Fact (LowerSemicontinuous (PiLp.separableSum g)) required by prox_gradient_operator.
  let _ : Fact (LowerSemicontinuous (PiLp.separableSum g)) := h.piLp_separableSum_closed
  -- Local instance justification (proof-local temporary data): h.piLp_separableSum_convex supplies
  -- Fact (is_convex_function (PiLp.separableSum g)) required by prox_gradient_operator.
  let _ : Fact (is_convex_function (PiLp.separableSum g)) := h.piLp_separableSum_convex
  prox_gradient_operator (fun z ↦ (f z).toReal) (PiLp.separableSum g) L

/-- The aggregate gradient mapping is the curvature-scaled residual of the aggregate
proximal-gradient operator. -/
abbrev aggregate_gradient_mapping
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    [ProperSpace (PiLp 2 Ei)]
    (h : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (L : Set.Ioi (0 : ℝ)) : PiLp 2 Ei → PiLp 2 Ei :=
  fun z ↦ (L : ℝ) • (z - h.aggregate_prox_grad_operator L z)

/-- The smoothness assumptions imply differentiability
of `x ↦ (f x).toReal` on `interior (effective_domain f)`. -/

theorem f_toReal_differentiableOn_interior_effective_domain
    {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
    {Lf : NNReal} {Li : (i : ι) → Set.Ioi (0 : ℝ)}
    (h :
      BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li) :
    DifferentiableOn ℝ (fun x ↦ (f x).toReal) (interior (effective_domain f)) := by
  intro x hx

  have hsmooth :
      is_l_smooth_on (fun y ↦ (f y).toReal) (interior (effective_domain f)) Lf :=
    (toIsCompositeSmoothMinimizationProblem h).f_toReal_smooth_on_interior_effective_domain
  exact (hsmooth.1 x hx).differentiableWithinAt

end BlockProximalGradientAssumptions


namespace BlockProximalGradient

section
variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
variable (hg_closed : ∀ i, LowerSemicontinuous (g i))
variable (hg_convex : ∀ i, is_convex_function (g i))
variable (i : ι) [ProperSpace (Ei i)]

/-- The block proximal point equals the current block minus the reciprocal-stepsize residual of the block gradient mapping. -/
lemma block_partial_prox_grad_point_eq_sub_gradient_mapping
    (L : PosReal) (x : ((j : ι) → Ei j)) :
    block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex L i x =
      x i - (1 / (L : ℝ)) • block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L i x := by
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt L.2
  have hL : (1 / (L : ℝ)) * (L : ℝ) = 1 := by
    field_simp [hL_ne]
  -- Solve the defining residual identity `G_L^i(x) = L • (x_i - T_L^i(x))` for `T_L^i(x)`.
  calc
    block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex L i x =
        x i - (x i - block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex L i x) := by
          exact
            (sub_sub_cancel
              (x i)
              (block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex L i x)).symm
    _ =
        x i - (1 / (L : ℝ)) • block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L i x := by
          rw [block_partial_gradient_mapping_def, smul_smul, hL, one_smul]

/-- The block gradient mapping satisfies the real-valued affine support inequality induced by proximal optimality. -/
lemma block_partial_gradient_mapping_support_ineq_real
    (L : PosReal) (x : ((j : ι) → Ei j)) :
    block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex L i x ∈ effective_domain (g i) ∧
      ∀ y ∈ effective_domain (g i),
        inner ℝ
            (block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L i x - block_gradient i x)
            (y - block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex L i x) ≤
          (g i y).toReal -
            (g i (block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex L i x)).toReal := by
  let μ : PosReal := 1 / L
  let z : Ei i := x i - (1 / (L : ℝ)) • block_gradient i x
  let Tpoint := block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex L i x
  have hscaled :=
    scaled_function_proper_closed_convex_of_pos
      (g i)
      (hg_proper i)
      (hg_closed i)
      (hg_convex i)
      μ
  have hprox :
      prox[(((μ : EReal) • g i))] z = {Tpoint} := by
    -- The Chapter 11 block prox point is defined as the unique point of this singleton.
    simpa [μ, z, Tpoint] using
      block_partial_prox_grad_point_eq_singleton
        g block_gradient hg_proper hg_closed hg_convex L i x
  rcases proximal_singleton_support
      (((μ : EReal) • g i))
      hscaled.1
      hscaled.2.2
      z
      Tpoint
      hprox with
    ⟨hTx_eff_scaled, hsupport⟩
  have hTx_eff : Tpoint ∈ effective_domain (g i) := by
    rw [mem_effective_domain] at hTx_eff_scaled ⊢
    refine lt_top_iff_ne_top.mpr ?_
    intro hTx_top
    have hscaled_top : (((μ : EReal) • g i) Tpoint) = ⊤ := by
      rw [Pi.smul_apply, smul_eq_mul, hTx_top]
      exact EReal.coe_mul_top_of_pos μ.2
    exact (lt_irrefl (⊤ : EReal)) (hscaled_top ▸ hTx_eff_scaled)
  refine ⟨hTx_eff, ?_⟩
  intro y hy
  have hy_scaled : y ∈ effective_domain (((μ : EReal) • g i)) := by
    rw [mem_effective_domain] at hy ⊢
    rw [Pi.smul_apply, smul_eq_mul]
    have hμ_nonneg : (0 : EReal) ≤ (μ : ℝ) := by
      exact_mod_cast (show 0 ≤ (μ : ℝ) by exact le_of_lt μ.2)
    exact
      lt_top_iff_ne_top.mpr <|
        (EReal.mul_ne_top _ _).2
          ⟨Or.inl (EReal.coe_ne_bot _), Or.inl hμ_nonneg,
            Or.inl (EReal.coe_ne_top _), Or.inr (mem_effective_domain.mp hy).ne⟩
  have hy_ne_bot : g i y ≠ ⊥ := (hg_proper i).ne_bot y
  have hy_val :
      g i y = (((g i y).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hy).ne
        hy_ne_bot).symm
  have hTx_ne_bot : g i Tpoint ≠ ⊥ :=
    (hg_proper i).ne_bot _
  have hTx_val : g i Tpoint = (((g i Tpoint).toReal : ℝ) : EReal) := by
    exact
      (EReal.coe_toReal (mem_effective_domain.mp hTx_eff).ne
        hTx_ne_bot).symm
  have hTx_scaled_val :
      (((μ : EReal) • g i) Tpoint) = ((((μ : ℝ) * (g i Tpoint).toReal : ℝ)) : EReal) := by
    have htoReal : ((((μ : EReal) • g i) Tpoint).toReal) = (μ : ℝ) * (g i Tpoint).toReal := by
      rw [Pi.smul_apply, smul_eq_mul, EReal.toReal_mul, EReal.toReal_coe]
    calc
      (((μ : EReal) • g i) Tpoint) = ((((((μ : EReal) • g i) Tpoint).toReal : ℝ)) : EReal) := by
        rw [EReal.coe_toReal (mem_effective_domain.mp hTx_eff_scaled).ne (hscaled.1.ne_bot Tpoint)]
      _ = ((((μ : ℝ) * (g i Tpoint).toReal : ℝ)) : EReal) := by
        exact congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal)) htoReal
  have hy_scaled_val :
      (((μ : EReal) • g i) y) = ((((μ : ℝ) * (g i y).toReal : ℝ)) : EReal) := by
    have htoReal : ((((μ : EReal) • g i) y).toReal) = (μ : ℝ) * (g i y).toReal := by
      rw [Pi.smul_apply, smul_eq_mul, EReal.toReal_mul, EReal.toReal_coe]
    calc
      (((μ : EReal) • g i) y) = ((((((μ : EReal) • g i) y).toReal : ℝ)) : EReal) := by
        rw [EReal.coe_toReal (mem_effective_domain.mp hy_scaled).ne (hscaled.1.ne_bot y)]
      _ = ((((μ : ℝ) * (g i y).toReal : ℝ)) : EReal) := by
        exact congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal)) htoReal
  have hsupport_real :
      inner ℝ (z - Tpoint) (y - Tpoint) ≤ (μ : ℝ) * ((g i y).toReal - (g i Tpoint).toReal) := by
    have hsupportE := hsupport y hy_scaled
    rw [hTx_scaled_val, hy_scaled_val] at hsupportE
    have hsupportE' :
        (((inner ℝ (z - Tpoint) (y - Tpoint) : ℝ)) : EReal) ≤
          ((((μ : ℝ) * ((g i y).toReal - (g i Tpoint).toReal) : ℝ)) : EReal) := by
      simpa [EReal.coe_sub, mul_sub_left_distrib] using hsupportE
    exact EReal.coe_le_coe_iff.mp hsupportE'
  have hsupport_div :
      inner ℝ ((1 / μ : ℝ) • (z - Tpoint)) (y - Tpoint) ≤
        (g i y).toReal - (g i Tpoint).toReal := by
    have hscaled_le :
        (1 / μ : ℝ) * inner ℝ (z - Tpoint) (y - Tpoint) ≤
          (1 / μ : ℝ) * ((μ : ℝ) * ((g i y).toReal - (g i Tpoint).toReal)) := by
      have hμ_inv_nonneg : 0 ≤ (1 / μ : ℝ) := by
        simpa [one_div] using inv_nonneg.mpr (show 0 ≤ (μ : ℝ) by exact le_of_lt μ.2)
      exact mul_le_mul_of_nonneg_left hsupport_real hμ_inv_nonneg
    have hcancel :
        (1 / μ : ℝ) * ((μ : ℝ) * ((g i y).toReal - (g i Tpoint).toReal)) =
          (g i y).toReal - (g i Tpoint).toReal := by
      have hμ_ne : (μ : ℝ) ≠ 0 := ne_of_gt μ.2
      field_simp [hμ_ne]
    rw [show inner ℝ ((1 / μ : ℝ) • (z - Tpoint)) (y - Tpoint) =
        (1 / μ : ℝ) * inner ℝ (z - Tpoint) (y - Tpoint) by
          simpa using inner_smul_left (z - Tpoint) (y - Tpoint) (1 / μ : ℝ)]
    rw [hcancel] at hscaled_le
    exact hscaled_le
  have hGdef :
      block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L i x =
        (L : ℝ) • (x i - Tpoint) := by
    -- Use the defining residual formula for the Chapter 11 block gradient mapping.
    simpa [Tpoint] using
      (block_partial_gradient_mapping_def
        g
        block_gradient
        hg_proper
        hg_closed
        hg_convex
        L
        x
        i)
  have hz :
      z - Tpoint =
        (1 / (L : ℝ)) •
          (block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L i x - block_gradient i x) := by
    have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt L.2
    have hLinvL : (1 / (L : ℝ)) * (L : ℝ) = 1 := by
      field_simp [hL_ne]
    -- Rewrite the forward point using the defining residual formula for `G_L^i(x)`.
    calc
      z - Tpoint = (x i - Tpoint) - (1 / (L : ℝ)) • block_gradient i x := by
        dsimp [z]
        abel
      _ =
          ((1 / (L : ℝ)) * (L : ℝ)) • (x i - Tpoint) -
            (1 / (L : ℝ)) • block_gradient i x := by
              rw [hLinvL, one_smul]
      _ =
          (1 / (L : ℝ)) • ((L : ℝ) • (x i - Tpoint)) -
            (1 / (L : ℝ)) • block_gradient i x := by
              rw [smul_smul]
      _ =
          (1 / (L : ℝ)) •
            block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L i x -
              (1 / (L : ℝ)) • block_gradient i x := by
                rw [← hGdef]
      _ =
          (1 / (L : ℝ)) •
            (block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L i x - block_gradient i x) := by
              rw [smul_sub]
  have hvector :
      ((1 / μ : ℝ) • (z - Tpoint)) =
        block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L i x - block_gradient i x := by
    have hμinv : (1 / μ : ℝ) = (L : ℝ) := by
      simp [μ, one_div]
    have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt L.2
    have hcancel : (L : ℝ) * (1 / (L : ℝ)) = 1 := by
      field_simp [hL_ne]
    -- The Chapter 6 scaling exactly cancels the reciprocal stepsize.
    rw [hz, hμinv, smul_smul, hcancel, one_smul]
  -- Rewriting the scaled support inequality gives the residual support estimate in real form.
  rw [hvector] at hsupport_div
  simpa [Tpoint] using hsupport_div

/-- Support inequalities at two stepsizes imply a quadratic norm bound for the block gradient mappings. -/
lemma block_partial_gradient_mapping_quadratic_bound
    (L₁ L₂ : PosReal) (x : ((j : ι) → Ei j)) :
    (1 / (L₁ : ℝ)) *
          ‖block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₁ i x‖ ^ (2 : ℕ) +
        (1 / (L₂ : ℝ)) *
          ‖block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₂ i x‖ ^ (2 : ℕ) ≤
      ((1 / (L₁ : ℝ)) + (1 / (L₂ : ℝ))) *
        ‖block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₁ i x‖ *
        ‖block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₂ i x‖ := by
  let grad := block_gradient i x
  let G₁ := block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₁ i x
  let G₂ := block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₂ i x
  let T₁ := block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex L₁ i x
  let T₂ := block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex L₂ i x
  rcases block_partial_gradient_mapping_support_ineq_real
      (hg_proper := hg_proper)
      (hg_closed := hg_closed)
      (hg_convex := hg_convex)
      (i := i)
      L₁
      x with
    ⟨hT₁_eff, hsupport₁⟩
  rcases block_partial_gradient_mapping_support_ineq_real
      (hg_proper := hg_proper)
      (hg_closed := hg_closed)
      (hg_convex := hg_convex)
      (i := i)
      L₂
      x with
    ⟨hT₂_eff, hsupport₂⟩
  have h₁ :
      inner ℝ (G₁ - grad) (T₂ - T₁) ≤
        (g i T₂).toReal - (g i T₁).toReal := by
    simpa [G₁, T₁, T₂, grad] using hsupport₁ T₂ hT₂_eff
  have h₂ :
      inner ℝ (G₂ - grad) (T₁ - T₂) ≤
        (g i T₁).toReal - (g i T₂).toReal := by
    simpa [G₂, T₁, T₂, grad] using hsupport₂ T₁ hT₁_eff
  have hsum :
      0 ≤ inner ℝ (G₁ - G₂) (T₁ - T₂) := by
    have hsum0 :
        inner ℝ (G₁ - grad) (T₂ - T₁) +
            inner ℝ (G₂ - grad) (T₁ - T₂) ≤
          0 := by
      linarith
    have hleft :
        inner ℝ (G₁ - grad) (T₂ - T₁) +
            inner ℝ (G₂ - grad) (T₁ - T₂) =
          -inner ℝ (G₁ - G₂) (T₁ - T₂) := by
      have hneg : T₂ - T₁ = -(T₁ - T₂) := by
        abel
      have hsub : (G₂ - grad) - (G₁ - grad) = -(G₁ - G₂) := by
        abel
      -- Adding the two inequalities cancels the common block-gradient term.
      calc
        inner ℝ (G₁ - grad) (T₂ - T₁) + inner ℝ (G₂ - grad) (T₁ - T₂) =
            inner ℝ (-(G₁ - grad)) (T₁ - T₂) + inner ℝ (G₂ - grad) (T₁ - T₂) := by
              rw [hneg, inner_neg_right, inner_neg_left]
        _ = inner ℝ (-(G₁ - grad) + (G₂ - grad)) (T₁ - T₂) := by
              rw [← inner_add_left]
        _ = inner ℝ ((G₂ - grad) - (G₁ - grad)) (T₁ - T₂) := by
              abel
        _ = -inner ℝ (G₁ - G₂) (T₁ - T₂) := by
              rw [hsub, inner_neg_left]
    rw [hleft] at hsum0
    linarith
  have hstep :
      T₁ - T₂ = (1 / (L₂ : ℝ)) • G₂ - (1 / (L₁ : ℝ)) • G₁ := by
    -- Rewrite both prox points as the current block minus the scaled residual.
    dsimp [T₁, T₂]
    rw [block_partial_prox_grad_point_eq_sub_gradient_mapping
      (hg_proper := hg_proper)
      (hg_closed := hg_closed)
      (hg_convex := hg_convex)
      (i := i)]
    rw [block_partial_prox_grad_point_eq_sub_gradient_mapping
      (hg_proper := hg_proper)
      (hg_closed := hg_closed)
      (hg_convex := hg_convex)
      (i := i)]
    abel
  have hinner :
      inner ℝ (G₁ - G₂) ((1 / (L₂ : ℝ)) • G₂ - (1 / (L₁ : ℝ)) • G₁) =
        ((1 / (L₁ : ℝ)) + (1 / (L₂ : ℝ))) * inner ℝ G₁ G₂ -
          (1 / (L₁ : ℝ)) * ‖G₁‖ ^ (2 : ℕ) -
          (1 / (L₂ : ℝ)) * ‖G₂‖ ^ (2 : ℕ) := by
    -- Expanding the inner product isolates the norm squares and the mixed term.
    rw [inner_sub_right, inner_smul_right, inner_smul_right]
    have hleft :
        inner ℝ (G₁ - G₂) G₂ = inner ℝ G₁ G₂ - ‖G₂‖ ^ (2 : ℕ) := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hright :
        inner ℝ (G₁ - G₂) G₁ = ‖G₁‖ ^ (2 : ℕ) - inner ℝ G₂ G₁ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hleft, hright, real_inner_comm G₂ G₁]
    ring
  have hcs : inner ℝ G₁ G₂ ≤ ‖G₁‖ * ‖G₂‖ := by
    -- Cauchy--Schwarz bounds the mixed inner product by the product of the norms.
    exact real_inner_le_norm G₁ G₂
  rw [hstep, hinner] at hsum
  have hcore :
      (1 / (L₁ : ℝ)) * ‖G₁‖ ^ (2 : ℕ) +
          (1 / (L₂ : ℝ)) * ‖G₂‖ ^ (2 : ℕ) ≤
        ((1 / (L₁ : ℝ)) + (1 / (L₂ : ℝ))) * inner ℝ G₁ G₂ := by
    nlinarith
  have hcoeff_nonneg : 0 ≤ (1 / (L₁ : ℝ)) + (1 / (L₂ : ℝ)) := by
    exact add_nonneg
      (one_div_nonneg.mpr (le_of_lt L₁.2))
      (one_div_nonneg.mpr (le_of_lt L₂.2))
  have hmul := mul_le_mul_of_nonneg_left hcs hcoeff_nonneg
  exact le_trans hcore <| by
    simpa [G₁, G₂, mul_assoc, mul_left_comm, mul_comm] using! hmul

/-- The quadratic estimate yields norm monotonicity and normalized norm antitonicity in the stepsize. -/
lemma block_partial_gradient_mapping_norm_ratio_bounds
    {L₁ L₂ : PosReal}
    (hL : L₂ ≤ L₁)
    (x : ((j : ι) → Ei j)) :
    ‖block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₂ i x‖ ≤
        ‖block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₁ i x‖ ∧
      ‖block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₁ i x‖ / (L₁ : ℝ) ≤
        ‖block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₂ i x‖ / (L₂ : ℝ) := by
  let a : ℝ := ‖block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₁ i x‖
  let b : ℝ := ‖block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₂ i x‖
  have ha : 0 ≤ a := by
    dsimp [a]
    exact norm_nonneg _
  have hb : 0 ≤ b := by
    dsimp [b]
    exact norm_nonneg _
  have hquad :=
    block_partial_gradient_mapping_quadratic_bound
      (g := g)
      (block_gradient := block_gradient)
      (hg_proper := hg_proper)
      (hg_closed := hg_closed)
      (hg_convex := hg_convex)
      (i := i)
      L₁
      L₂
      x
  have hquad_ab :
      (1 / (L₁ : ℝ)) * a ^ (2 : ℕ) + (1 / (L₂ : ℝ)) * b ^ (2 : ℕ) ≤
        ((1 / (L₁ : ℝ)) + (1 / (L₂ : ℝ))) * a * b := by
    simpa [a, b] using hquad
  have hL₁_ne : (L₁ : ℝ) ≠ 0 := ne_of_gt L₁.2
  have hL₂_ne : (L₂ : ℝ) ≠ 0 := ne_of_gt L₂.2
  have hquad' :
      (L₂ : ℝ) * a ^ (2 : ℕ) + (L₁ : ℝ) * b ^ (2 : ℕ) ≤
        ((L₁ : ℝ) + (L₂ : ℝ)) * a * b := by
    have hclear := hquad_ab
    -- Clearing the positive denominators exposes the scalar quadratic inequality.
    field_simp [hL₁_ne, hL₂_ne] at hclear
    nlinarith
  have hmono : b ≤ a := by
    by_contra hba
    have hba' : a < b := lt_of_not_ge hba
    have hLb : (L₂ : ℝ) * a < (L₁ : ℝ) * b := by
      have h₁ : (L₂ : ℝ) * a < (L₂ : ℝ) * b := by
        exact mul_lt_mul_of_pos_left hba' L₂.2
      have h₂ : (L₂ : ℝ) * b ≤ (L₁ : ℝ) * b := by
        exact mul_le_mul_of_nonneg_right hL hb
      exact lt_of_lt_of_le h₁ h₂
    have hcontr :
        ((L₁ : ℝ) + (L₂ : ℝ)) * a * b <
          (L₂ : ℝ) * a ^ (2 : ℕ) + (L₁ : ℝ) * b ^ (2 : ℕ) := by
      nlinarith
    exact (not_lt_of_ge hquad') hcontr
  have hratio_num : (L₂ : ℝ) * a ≤ (L₁ : ℝ) * b := by
    by_contra hratio
    have hratio' : (L₁ : ℝ) * b < (L₂ : ℝ) * a := lt_of_not_ge hratio
    have hab_strict : b < a := by
      by_contra hab
      have hab' : a ≤ b := le_of_not_gt hab
      have h₁ : (L₂ : ℝ) * a ≤ (L₂ : ℝ) * b := by
        exact mul_le_mul_of_nonneg_left hab' (le_of_lt L₂.2)
      have h₂ : (L₂ : ℝ) * b ≤ (L₁ : ℝ) * b := by
        exact mul_le_mul_of_nonneg_right hL hb
      exact (not_lt_of_ge (le_trans h₁ h₂)) hratio'
    have hcontr :
        ((L₁ : ℝ) + (L₂ : ℝ)) * a * b <
          (L₂ : ℝ) * a ^ (2 : ℕ) + (L₁ : ℝ) * b ^ (2 : ℕ) := by
      nlinarith
    exact (not_lt_of_ge hquad') hcontr
  refine ⟨?_, ?_⟩
  · simpa [a, b] using hmono
  · -- Divide the numerator inequality by the positive product `L₁ L₂`.
    refine (div_le_div_iff₀ L₁.2 L₂.2).2 ?_
    simpa [a, b, mul_comm] using hratio_num

/-- The norm of the block gradient mapping is monotone in the positive stepsize. -/
theorem block_partial_gradient_mapping_norm_monotone
    (L₁ L₂ : PosReal) (hL : L₂ ≤ L₁) (x : ((j : ι) → Ei j)) :
    ‖block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₂ i x‖ ≤
      ‖block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₁ i x‖ :=
  (block_partial_gradient_mapping_norm_ratio_bounds
    (g := g) (block_gradient := block_gradient) (hg_proper := hg_proper)
    (hg_closed := hg_closed) (hg_convex := hg_convex) (i := i) hL x).1

/-- The norm of the block gradient mapping divided by the stepsize is antitone. -/
theorem block_partial_gradient_mapping_norm_div_stepsize_antitone
    (L₁ L₂ : PosReal) (hL : L₂ ≤ L₁) (x : ((j : ι) → Ei j)) :
    ‖block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₁ i x‖ / (L₁ : ℝ) ≤
      ‖block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L₂ i x‖ / (L₂ : ℝ) :=
  (block_partial_gradient_mapping_norm_ratio_bounds
    (g := g) (block_gradient := block_gradient) (hg_proper := hg_proper)
    (hg_closed := hg_closed) (hg_convex := hg_convex) (i := i) hL x).2



section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]
variable (f : ((i : ι) → Ei i) → EReal) (g : (i : ι) → Ei i → EReal)
variable (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
variable (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
variable (hg_closed : ∀ i, LowerSemicontinuous (g i))
variable (hg_convex : ∀ i, is_convex_function (g i))

/-- The one-block proximal-gradient point is the unique proximal point of `(1 / L) g_i` at
`x_i - (1 / L) • block_gradient i x`. -/
theorem block_partial_prox_grad_point_eq_singleton_on_interior
    (L : PosReal) (i : ι) (x : ((j : ι) → Ei j)) :
    prox[((((1 / L : PosReal) : EReal) • g i))]
      (x i - (1 / L : ℝ) • block_gradient i x) =
      {block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex L i x} := by
  exact block_partial_prox_grad_point_eq_singleton
    g block_gradient hg_proper hg_closed hg_convex L i x

/-- Evaluating the block gradient mapping at a positive stepsize gives the residual
`L • (x_i - T_L^i(x))`. -/
@[simp] theorem partial_gradient_mapping_apply
    (L : PosReal) (i : ι) (x : ((j : ι) → Ei j)) :
    block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L i x =
      (L : ℝ) •
        (x i -
          block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex L i x) := by
  exact block_partial_gradient_mapping_def
    g block_gradient hg_proper hg_closed hg_convex L x i

/-- If the `i`th penalty is zero, its scaled proximal set at a translated block point
is the singleton containing that point. -/
theorem scaled_zero_block_penalty_prox_eq_singleton
    (L : PosReal) (i : ι) (hgi_zero : g i = 0) (x : ((j : ι) → Ei j)) :
    prox[((((1 / L : PosReal) : EReal) • g i))]
      (x i - (1 / L : ℝ) • block_gradient i x) =
      {x i - (1 / L : ℝ) • block_gradient i x} := by
  rw [hgi_zero]
  simpa using (prox_zero_eq_singleton (x i - (1 / L : ℝ) • block_gradient i x))

/-- If the `i`th penalty vanishes, the one-block proximal-gradient point is the translated
block gradient step. -/
theorem block_partial_prox_grad_point_eq_gradient_step_of_block_penalty_eq_zero
    (L : PosReal) (i : ι) (hgi_zero : g i = 0) (x : ((j : ι) → Ei j)) :
    block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex L i x =
      x i - (1 / L : ℝ) • block_gradient i x := by
  apply Set.singleton_injective
  calc
    {block_partial_prox_grad_point g block_gradient hg_proper hg_closed hg_convex L i x} =
        prox[((((1 / L : PosReal) : EReal) • g i))]
          (x i - (1 / L : ℝ) • block_gradient i x) := by
      symm
      exact block_partial_prox_grad_point_eq_singleton_on_interior
        g block_gradient hg_proper hg_closed hg_convex L i x
    _ = {x i - (1 / L : ℝ) • block_gradient i x} :=
      scaled_zero_block_penalty_prox_eq_singleton
        g block_gradient L i hgi_zero x

/-- If the `i`th penalty vanishes, the partial gradient mapping equals the chosen block gradient. -/
theorem partial_gradient_mapping_apply_eq_block_gradient
    (L : PosReal) (i : ι) (hgi_zero : g i = 0) (x : ((j : ι) → Ei j)) :
    block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L i x =
      block_gradient i x := by
  rw [partial_gradient_mapping_apply,
    block_partial_prox_grad_point_eq_gradient_step_of_block_penalty_eq_zero
      g block_gradient hg_proper hg_closed hg_convex L i hgi_zero x]
  rw [sub_sub_cancel]
  simp [smul_smul, (PosReal.coe_pos L).ne']

/-- On the interior of the effective domain, vanishing the `i`th penalty makes the
partial gradient mapping function equal the chosen block gradient function. -/
theorem partial_gradient_mapping_eq_block_gradient_of_block_penalty_eq_zero
    (L : PosReal) (i : ι) (hgi_zero : g i = 0) :
    (fun x : interior (effective_domain f) ↦
      block_partial_gradient_mapping g block_gradient hg_proper hg_closed hg_convex L i (x : ((j : ι) → Ei j))) =
      fun x : interior (effective_domain f) ↦ block_gradient i (x : ((j : ι) → Ei j)) := by
  funext x
  exact partial_gradient_mapping_apply_eq_block_gradient
    g block_gradient hg_proper hg_closed hg_convex L i hgi_zero (x : ((j : ι) → Ei j))

end

end
end BlockProximalGradient

end
