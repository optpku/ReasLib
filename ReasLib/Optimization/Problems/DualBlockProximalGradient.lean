/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import ReasLib.Optimization.Algorithms.ProximalGradient.Dual
public import ReasLib.Optimization.Algorithms.ProximalGradient.Block
public import ReasLib.Optimization.Algorithms.ProximalGradient.DualBlock
public import ReasLib.Optimization.Proximal.Optimality
public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.SeparableSum
public import ReasLib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Normed.Lp.PiLp
import ReasLib.Data.EReal.FiniteSum
import ReasLib.Analysis.Convex.SubdifferentialAffine
public import ReasLib.Analysis.Convex.IntrinsicInterior
public import ReasLib.Analysis.Convex.Conjugate.Smooth
public import ReasLib.Analysis.Convex.EuclideanSubdifferentialGradient
public import ReasLib.Optimization.Problems.DualProximalGradient
public import ReasLib.Order.Minimizer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Dual block proximal-gradient problems

The primal objective adds a strongly convex function to a finite sum of convex
penalties, with a common point in the intrinsic interiors of their effective
domains. In the sign-reversed dual, the smooth term is the conjugate of the primal
function evaluated at the sum of the blocks, and the regularizer sums the penalty
conjugates evaluated at the negated blocks. The module relates the two dual
formulations and shows that the partial gradient in each block is Lipschitz with
constant bounded by the reciprocal of the primal strong-convexity modulus.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/


@[expose] public section

universe u

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A dual block proximal-gradient problem has a proper, lower semicontinuous,
strongly convex primal term with positive modulus, proper lower semicontinuous convex
block terms, and a point common to the intrinsic interiors of all effective domains. -/
class IsDualBlockProximalGradientProblem
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) (σ : Set.Ioi (0 : ℝ)) : Prop
    extends IsProperExtendedRealFunction f where
  f_closed : LowerSemicontinuous f
  f_strongly_convex :
    StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal)
  g_proper (i : Fin p) : IsProperExtendedRealFunction (g i)
  g_closed (i : Fin p) : LowerSemicontinuous (g i)
  g_convex (i : Fin p) : is_convex_function (g i)
  qualification :
    (intrinsicInterior ℝ (effective_domain f) ∩
      ⋂ i : Fin p, intrinsicInterior ℝ (effective_domain (g i))).Nonempty

/-- The intersection of the intrinsic interiors of a primal effective domain and all block
effective domains is nonempty exactly when one point belongs to every such intrinsic interior. -/
theorem qualification_nonempty_iff_exists_mem_intrinsicInterior
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) :
    (intrinsicInterior ℝ (effective_domain f) ∩
      ⋂ i : Fin p, intrinsicInterior ℝ (effective_domain (g i))).Nonempty ↔
      ∃ xHat,
        xHat ∈ intrinsicInterior ℝ (effective_domain f) ∧
        ∀ i : Fin p, xHat ∈ intrinsicInterior ℝ (effective_domain (g i)) := by
  constructor
  · rintro ⟨xHat, hxHat⟩
    exact ⟨xHat, hxHat.1, by simpa [Set.mem_iInter] using hxHat.2⟩
  · rintro ⟨xHat, hxHat, hxHatBlocks⟩
    refine ⟨xHat, ?_⟩
    exact ⟨hxHat, by simpa [Set.mem_iInter] using hxHatBlocks⟩

namespace IsDualBlockProximalGradientProblem

/-- A dual block proximal-gradient problem has a point in the intrinsic interior of the primal
effective domain and in the intrinsic interior of every block effective domain. -/
theorem exists_mem_intrinsicInterior
    {p : ℕ} {f : E → EReal} {g : Fin p → E → EReal} {σ : Set.Ioi (0 : ℝ)}
    (h : IsDualBlockProximalGradientProblem f g σ) :
    ∃ xHat,
      xHat ∈ intrinsicInterior ℝ (effective_domain f) ∧
      ∀ i : Fin p, xHat ∈ intrinsicInterior ℝ (effective_domain (g i)) :=
  (qualification_nonempty_iff_exists_mem_intrinsicInterior f g).1 h.qualification

end IsDualBlockProximalGradientProblem

noncomputable section

open scoped BigOperators
open Metric

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- For the finite-sum primal model `min_x {f x + ∑ i : Fin p, g i x}`,
the block dual objective is `q(y) = -f*(∑ i, y_i) - ∑ i, g_i*(-y_i)`. Its optimal
value is the supremum of its range and its optimal set consists of its global maximizers.
The Lagrange dual formulation uses the separable block sum and diagonal duplication. -/

/-- the block dual objective
`q(y) = -f*(∑ i, y_i) - ∑ i, g_i*(-y_i)` for the finite-sum dual block proximal-gradient model. -/
def dual_block_proximal_gradient_dual_objective
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) : (Fin p → E) → EReal :=
  fun y ↦ -(conjugate_function_primal f (∑ i : Fin p, y i)) - ∑ i : Fin p, (conjugate_function_primal (g i)) (-y i)

/-- Evaluating the block dual objective at `y` gives the conjugate formula
`-f*(∑ i, y_i) - ∑ i, g_i*(-y_i)`. -/
@[simp] theorem dual_block_proximal_gradient_dual_objective_apply
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) (y : Fin p → E) :
    dual_block_proximal_gradient_dual_objective f g y =
      -(conjugate_function_primal f (∑ i : Fin p, y i)) - ∑ i : Fin p, (conjugate_function_primal (g i)) (-y i) :=
  rfl

/-- the block dual problem value `q_opt` is the supremum of the range of the
block dual objective `q`. -/
def dual_block_proximal_gradient_dual_problem_value
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) : EReal :=
  sSup (Set.range (dual_block_proximal_gradient_dual_objective f g))

/-- Expanding `q_opt` gives the supremum of the attained values of the block dual objective `q`. -/
theorem dual_block_proximal_gradient_dual_problem_value_eq_sSup
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) :
    dual_block_proximal_gradient_dual_problem_value f g =
      sSup (Set.range (dual_block_proximal_gradient_dual_objective f g)) :=
  rfl

/-- The canonical optimal-set owner `Λ*` for the block dual objective `q`. -/
def dual_block_proximal_gradient_dual_optimal_set
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) : Set (Fin p → E) :=
  {yStar | IsMaxOn (dual_block_proximal_gradient_dual_objective f g) Set.univ yStar}

end

@[inherit_doc dual_block_proximal_gradient_dual_objective]
notation "q(" f ", " g ")" => dual_block_proximal_gradient_dual_objective f g

@[inherit_doc dual_block_proximal_gradient_dual_problem_value]
notation "q_opt(" f ", " g ")" => dual_block_proximal_gradient_dual_problem_value f g

@[inherit_doc dual_block_proximal_gradient_dual_optimal_set]
notation "Λ*(" f ", " g ")" => dual_block_proximal_gradient_dual_optimal_set f g

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Proof sketch: unfold `dual_block_proximal_gradient_dual_optimal_set`; membership is
-- definitionally the `IsMaxOn` condition for the block dual objective on all of `E^p`.
/-- Membership in the block dual optimal set means being a global maximizer of the dual objective
`q`. -/
@[simp] theorem mem_dual_block_proximal_gradient_dual_optimal_set
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) (yStar : Fin p → E) :
    yStar ∈ Λ*(f, g) ↔
      IsMaxOn (q(f, g)) Set.univ yStar :=
  Iff.rfl

/-- Any optimal dual point attains the canonical block dual problem value `q_opt`. -/
theorem dual_objective_eq_of_mem_optimal_set
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal)
    {yStar : Fin p → E} (hyStar : yStar ∈ Λ*(f, g)) :
    q(f, g) yStar = q_opt(f, g) := by
  have hmax :
      ∀ yBar : Fin p → E, q(f, g) yBar ≤ q(f, g) yStar := by
    simpa [mem_dual_block_proximal_gradient_dual_optimal_set, isMaxOn_univ_iff] using hyStar
  rw [dual_block_proximal_gradient_dual_problem_value_eq_sSup]
  refine Eq.symm <|
    (show IsGreatest (Set.range (q(f, g))) (q(f, g) yStar) from ?_).csSup_eq
  refine ⟨Set.mem_range_self yStar, ?_⟩
  intro z hz
  rcases hz with ⟨yBar, rfl⟩
  exact hmax yBar

/-- For once both the optimal dual point and the
sampled dual point are finite, the `EReal` dual gap rewrites to the scalar gap after applying
`toReal`. -/
theorem dual_gap_toReal_eq_of_mem_finite_domain
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal)
    {yBar yStar : Fin p → E}
    (hyStar : yStar ∈ Λ*(f, g))
    (hyStar_finite : yStar ∈ finite_domain (q(f, g)))
    (hyBar_finite : yBar ∈ finite_domain (q(f, g))) :
    (q_opt(f, g) - q(f, g) yBar).toReal =
      EReal.toReal (q_opt(f, g)) - (q(f, g) yBar).toReal := by
  have hqOpt_ne_top : q_opt(f, g) ≠ ⊤ := by
    rw [← dual_objective_eq_of_mem_optimal_set
      f g hyStar]
    exact (mem_finite_domain.mp hyStar_finite).1.ne
  have hqOpt_ne_bot : q_opt(f, g) ≠ ⊥ := by
    rw [← dual_objective_eq_of_mem_optimal_set
      f g hyStar]
    exact (mem_finite_domain.mp hyStar_finite).2
  have hyBar_ne_top : q(f, g) yBar ≠ ⊤ := by
    exact (mem_finite_domain.mp hyBar_finite).1.ne
  have hyBar_ne_bot : q(f, g) yBar ≠ ⊥ := by
    exact (mem_finite_domain.mp hyBar_finite).2
  rw [EReal.toReal_sub hqOpt_ne_top hqOpt_ne_bot hyBar_ne_top hyBar_ne_bot]

/-- For every dual value is bounded
above by the canonical dual optimum `q_opt`. -/
theorem dual_objective_le_dual_problem_value
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) (v : Fin p → E) :
    q(f, g) v ≤ q_opt(f, g) := by
  rw [dual_block_proximal_gradient_dual_problem_value_eq_sSup]
  exact le_sSup ⟨v, rfl⟩

section

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The Riesz functional of a negated block vector is the coordinate
sum functional after transporting `PiLp` points to ordinary block families. -/
theorem toDualMap_neg_eq_lsum_comp_continuousLinearEquiv
    {p : ℕ} (y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) :
    (InnerProductSpace.toDualMap ℝ (PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) (-y) :
        Module.Dual ℝ (PiLp (2 : ENNReal) (fun _ : Fin p ↦ E))) =
      (((LinearMap.lsum ℝ (fun _ : Fin p ↦ E) ℝ
          (fun i : Fin p ↦ InnerProductSpace.toDualMap ℝ E (-y i))).comp
        (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin p ↦ E)).toLinearMap) :
          Module.Dual ℝ (PiLp (2 : ENNReal) (fun _ : Fin p ↦ E))) := by
  -- Evaluate both linear functionals on an arbitrary test block vector and expand the product inner
  -- product into the coordinate sum.
  ext z
  simp [LinearMap.lsum_apply, InnerProductSpace.toDualMap_apply_apply, PiLp.inner_apply]

omit [FiniteDimensional ℝ E] in
/-- Transporting the `PiLp` block-separable conjugate through the
coordinate equivalence gives the finite-product conjugate with the same coordinate pairing. -/
theorem conjugate_function_separableSum_eq_conjugate_function_coordinate_sum
    {p : ℕ} (g : Fin p → E → EReal)
    (y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) :
    conjugate_function (PiLp.separableSum g)
      ((((LinearMap.lsum ℝ (fun _ : Fin p ↦ E) ℝ
          (fun i : Fin p ↦ InnerProductSpace.toDualMap ℝ E (-y i))).comp
        (PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin p ↦ E)).toLinearMap) :
          Module.Dual ℝ (PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)))) =
      conjugate_function (fun z : Fin p → E ↦ ∑ i : Fin p, g i (z i))
        (LinearMap.lsum ℝ (fun _ : Fin p ↦ E) ℝ
          (fun i : Fin p ↦ InnerProductSpace.toDualMap ℝ E (-y i))) := by
  let e : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E) ≃L[ℝ] (Fin p → E) :=
    PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin p ↦ E)
  -- Rewrite the conjugate supremum on `PiLp` and transport its range through the coordinate
  -- equivalence `e`.
  rw [conjugate_function_apply, conjugate_function_apply]
  have hrange :
      Set.range (fun x : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E) ↦
        ((((LinearMap.lsum ℝ (fun _ : Fin p ↦ E) ℝ
            (fun i : Fin p ↦ InnerProductSpace.toDualMap ℝ E (-y i))).comp e.toLinearMap)
            x : ℝ) : EReal) - PiLp.separableSum g x) =
        Set.range (fun z : Fin p → E ↦
          (((LinearMap.lsum ℝ (fun _ : Fin p ↦ E) ℝ
              (fun i : Fin p ↦ InnerProductSpace.toDualMap ℝ E (-y i))) z : ℝ) : EReal) -
            ∑ i : Fin p, g i (z i)) := by
    -- The coordinate equivalence is bijective, so composing with it does not change the set of
    -- attainable affine-perturbation values in the conjugate formula.
    ext r
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨e x, ?_⟩
      simp [e]
    · rintro ⟨z, rfl⟩
      refine ⟨e.symm z, ?_⟩
      simp [e]
  rw [hrange]

omit [FiniteDimensional ℝ E] in
/-- The conjugate of the block-separable sum at `-y` is the sum of
the coordinate conjugates. -/
theorem conjugate_function_primal_separableSum_neg_eq_sum
    {p : ℕ} (g : Fin p → E → EReal)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    (y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) :
    (conjugate_function_primal (PiLp.separableSum g)) (-y) =
      ∑ i : Fin p, (conjugate_function_primal (g i)) (-y i) := by
  -- Rewrite the primal conjugate through the Riesz map and transport the `PiLp` supremum to the
  -- coordinate product.
  rw [conjugate_function_primal_apply, toDualMap_neg_eq_lsum_comp_continuousLinearEquiv]
  rw [conjugate_function_separableSum_eq_conjugate_function_coordinate_sum]
  simpa [conjugate_function_primal_apply] using
    (conjugate_function_separable_sum_eq_sum_conjugate_function g hg_proper
      (fun i : Fin p ↦ InnerProductSpace.toDualMap ℝ E (-y i)))

-- Proof sketch: evaluate the primal-space dual objective on the diagonal
-- duplication operator `dual_block_duplication E p`, then identify the adjoint term with
-- `∑ i, y i` and rewrite the separable conjugate term with
-- `conjugate_function_separable_sum_eq_sum_conjugate_function`, which now uses the canonical
-- properness owner on the block functions `g i`.
/-- For proper block penalties, the Lagrange dual objective for the separable block sum
and diagonal duplication equals the block dual objective. -/
theorem lagrange_dual_objective_primal_eq_dual_objective
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    (y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)) :
    dual_based_proximal_gradient_lagrange_dual_objective_primal f
      (PiLp.separableSum g) (dual_block_duplication E p) y =
      q(f, g) y := by
  rw [dual_based_proximal_gradient_lagrange_dual_objective_primal_apply,
    dual_block_proximal_gradient_dual_objective_apply]
  -- The two bridge lemmas exactly match the source proof: the duplication adjoint sums the blocks,
  -- and the conjugate of the separable sum splits coordinatewise.
  rw [dual_block_duplication_linear_adjoint_apply,
    conjugate_function_primal_separableSum_neg_eq_sum (g := g) hg_proper]

end
@[inherit_doc dual_objective_eq_of_mem_optimal_set]
notation "dual_block_proximal_gradient_dual_objective_eq_dual_problem_value_of_mem_optimal_set" => dual_objective_eq_of_mem_optimal_set

@[inherit_doc lagrange_dual_objective_primal_eq_dual_objective]
notation "dual_block_proximal_gradient_lagrange_dual_objective_primal_eq_dual_objective" => lagrange_dual_objective_primal_eq_dual_objective

end

namespace DualBlockProximalGradient

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A positive real `R` bounds the distance between every dual point above level `α`
and every optimal dual point for the block dual objective. -/
def IsSuperlevelRadius
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) (α R : PosReal) : Prop :=
  ∀ (y yStar : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E))
    (_ : ((α : ℝ) : EReal) ≤ q(f, g) y.ofLp)
    (_ : yStar.ofLp ∈ Λ*(f, g)),
    ‖y - yStar‖ ≤ (R : ℝ)

end

end DualBlockProximalGradient

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A dual block proximal-gradient problem whose optimal dual set is nonempty and whose
positive objective superlevel sets have uniformly bounded distance to every optimum. -/
class IsDualBlockProximalGradientSuperlevelDistanceBoundedProblem
    {p : ℕ} (f : E → EReal) (g : Fin p → E → EReal) (σ : PosReal) : Prop
    extends IsDualBlockProximalGradientProblem f g σ where
  dual_optimal_set_nonempty :
    (Λ*(f, g)).Nonempty
  bounded_dual_superlevel_distance_to_each_optimal_point (α : PosReal) :
    ∃ Rα : PosReal,
      DualBlockProximalGradient.IsSuperlevelRadius f g α Rα

end

namespace DualBlockProximalGradient

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p : ℕ} {f : E → EReal} {g : Fin p → E → EReal} {σ : PosReal}

/-- The pairwise superlevel radius bound yields a corresponding bound on distance to the
optimal dual set. -/
theorem bounded_dual_superlevel_distance_to_optimal_set
    (h : IsDualBlockProximalGradientSuperlevelDistanceBoundedProblem f g σ) (α : PosReal) :
    ∃ Rα : PosReal,
      ∀ (y : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E))
        (_ : ((α : ℝ) : EReal) ≤ q(f, g) y.ofLp),
        infDist y {yStar | yStar.ofLp ∈ Λ*(f, g)} ≤ Rα := by
  rcases h.bounded_dual_superlevel_distance_to_each_optimal_point α with ⟨Rα, hRα⟩
  refine ⟨Rα, ?_⟩
  intro y hy
  rcases h.dual_optimal_set_nonempty with ⟨yStar, hyStar⟩
  let yStarLp : PiLp (2 : ENNReal) (fun _ : Fin p ↦ E) := WithLp.toLp 2 yStar
  have hyStarLp : yStarLp.ofLp ∈ Λ*(f, g) := by
    simpa [yStarLp] using hyStar
  have hyStarLp_mem : yStarLp ∈ {yStar | yStar.ofLp ∈ Λ*(f, g)} := hyStarLp
  refine (Metric.infDist_le_dist_of_mem hyStarLp_mem).trans ?_
  simpa [dist_eq_norm] using hRα y yStarLp hy hyStarLp

end

end DualBlockProximalGradient

section

variable {E : Type u} {p : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped Pointwise RealInnerProductSpace

namespace DualBlockMinimizationView

/-- The smooth term of the block dual minimization objective evaluates the primal
conjugate of `f` at the sum of the dual blocks. -/
abbrev smoothTerm (f : E → EReal) : (Fin p → E) → EReal :=
  fun w ↦ conjugate_function_primal f (∑ i : Fin p, w i)

/-- The separable regularizer of the block dual minimization objective sums the
conjugates of the block penalties evaluated at the negated dual coordinates. -/
abbrev regularizer (g : Fin p → E → EReal) : (Fin p → E) → EReal :=
  separableSum (fun i z ↦ conjugate_function_primal (g i) (-z))

/-- The block dual minimization objective is the pointwise sum of the smooth
conjugate term and the separable conjugate regularizer. -/
abbrev objective (f : E → EReal) (g : Fin p → E → EReal) : (Fin p → E) → EReal :=
  smoothTerm f + regularizer g

/-- The smooth term at a block vector is the conjugate value at the sum of its coordinates. -/
@[simp] lemma smoothTerm_apply
    (f : E → EReal) (v : Fin p → E) :
    smoothTerm f v = conjugate_function_primal f (∑ i : Fin p, v i) :=
  rfl

/-- The regularizer at a block vector is the sum of the conjugate penalties at its negated coordinates. -/
@[simp] lemma regularizer_apply
    (g : Fin p → E → EReal) (v : Fin p → E) :
    regularizer g v = ∑ i : Fin p, conjugate_function_primal (g i) (-v i) := by
  simp [regularizer]

/-- The minimization objective at a block vector adds the smooth term to the regularizer. -/
@[simp] lemma objective_apply
    (f : E → EReal) (g : Fin p → E → EReal) (v : Fin p → E) :
    objective f g v = smoothTerm f v + regularizer g v :=
  rfl

end DualBlockMinimizationView

/-- For proper primal and block terms, the block dual minimization objective is
pointwise the negation of the block dual maximization objective. -/
lemma dual_block_dual_minimization_view_apply
    (f : E → EReal) (g : Fin p → E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    (v : Fin p → E) :
    DualBlockMinimizationView.objective f g v =
      - q(f, g) v := by
  let a : EReal := conjugate_function_primal f (∑ i : Fin p, v i)
  let b : EReal := ∑ i : Fin p, conjugate_function_primal (g i) (-v i)
  have ha_ne_bot : a ≠ ⊥ := by
    simpa [a, conjugate_function_primal_apply] using
      conjugate_function_ne_bot_of_proper
        f
        hf_proper
        (InnerProductSpace.toDualMap ℝ E (∑ i : Fin p, v i))
  have hb_ne_bot : b ≠ ⊥ := by
    refine EReal.finset_sum_ne_bot Finset.univ (fun i ↦ conjugate_function_primal (g i) (-v i)) ?_
    intro i _
    simpa [conjugate_function_primal_apply] using
      conjugate_function_ne_bot_of_proper
        (g i)
        (hg_proper i)
        (InnerProductSpace.toDualMap ℝ E (-v i))
  have ha_top : -a ≠ ⊤ := by
    intro ha_top
    have : a = ⊥ := by
      simpa [a] using congrArg Neg.neg ha_top
    exact ha_ne_bot this
  have hneg : -(-a - b) = a + b := by
    have hraw : -(-a - b) = -(-a) + b := by
      exact EReal.neg_sub (Or.inr hb_ne_bot) (Or.inl ha_top)
    simpa [a, b] using hraw
  rw [DualBlockMinimizationView.objective_apply,
    DualBlockMinimizationView.smoothTerm_apply,
    DualBlockMinimizationView.regularizer_apply,
    dual_block_proximal_gradient_dual_objective_apply]
  change a + b = -(-a - b)
  simpa [a, b] using hneg.symm

/-- For proper primal and block terms, if a dual maximizer and the comparison point
have finite dual values, the real minimization gap equals the real dual maximization gap. -/
lemma dual_block_minimization_view_gap_toReal_eq_dual_gap
    (f : E → EReal) (g : Fin p → E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    {yBar yStar : Fin p → E}
    (hyStar : yStar ∈ Λ*(f, g))
    (hyStar_finite : yStar ∈ finite_domain (q(f, g)))
    (hyBar_finite : yBar ∈ finite_domain (q(f, g))) :
    (DualBlockMinimizationView.objective f g yBar).toReal -
        (-EReal.toReal (q_opt(f, g))) =
      (q_opt(f, g) - q(f, g) yBar).toReal := by
  have hyBar_ne_top : q(f, g) yBar ≠ ⊤ := by
    exact (mem_effective_domain.mp (mem_finite_domain.mp hyBar_finite).1).ne
  have hyBar_ne_bot : q(f, g) yBar ≠ ⊥ := by
    exact (mem_finite_domain.mp hyBar_finite).2
  have hobj_real :
      DualBlockMinimizationView.objective f g yBar =
        (((-(q(f, g) yBar).toReal : ℝ)) : EReal) := by
    rw [dual_block_dual_minimization_view_apply f g hf_proper hg_proper yBar]
    simpa using congrArg Neg.neg (EReal.coe_toReal hyBar_ne_top hyBar_ne_bot).symm
  have hgap :
      (q_opt(f, g) - q(f, g) yBar).toReal =
        EReal.toReal (q_opt(f, g)) - (q(f, g) yBar).toReal :=
    dual_gap_toReal_eq_of_mem_finite_domain f g hyStar hyStar_finite hyBar_finite
  calc
    (DualBlockMinimizationView.objective f g yBar).toReal -
        (-EReal.toReal (q_opt(f, g)))
        =
      (-(q(f, g) yBar).toReal) - (-EReal.toReal (q_opt(f, g))) := by
        rw [hobj_real]
        simp
    _ = EReal.toReal (q_opt(f, g)) - (q(f, g) yBar).toReal := by
        ring
    _ = (q_opt(f, g) - q(f, g) yBar).toReal := by
        symm
        exact hgap

namespace DualBlockMinimizationView

/-- For proper block penalties, a block vector is in the effective domain of the
separable regularizer exactly when every negated coordinate is in its conjugate domain. -/
theorem mem_effective_domain_regularizer_iff
    (g : Fin p → E → EReal)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    {v : Fin p → E} :
    v ∈ effective_domain (regularizer g) ↔
      ∀ i : Fin p, v i ∈ effective_domain (fun z : E ↦ conjugate_function_primal (g i) (-z)) := by
  constructor
  · intro hv i
    -- A single `⊤` block would force the entire separable regularizer to be `⊤`.
    refine mem_effective_domain.mpr <| lt_top_iff_ne_top.mpr ?_
    intro hi_top
    have hrest_ne_bot :
        Finset.sum (Finset.univ.erase i) (fun j ↦ conjugate_function_primal (g j) (-v j)) ≠ ⊥ := by
      exact
        EReal.finset_sum_ne_bot
          (Finset.univ.erase i)
          (fun j ↦ conjugate_function_primal (g j) (-v j))
          (fun j _ ↦ by
            simpa [conjugate_function_primal_apply] using
              conjugate_function_ne_bot_of_proper
                (g j)
                (hg_proper j)
                (InnerProductSpace.toDualMap ℝ E (-v j)))
    have hsum :
        Finset.sum Finset.univ (fun j ↦ conjugate_function_primal (g j) (-v j)) =
          conjugate_function_primal (g i) (-v i) +
            Finset.sum (Finset.univ.erase i) (fun j ↦ conjugate_function_primal (g j) (-v j)) := by
      symm
      exact Finset.add_sum_erase Finset.univ
        (fun j ↦ conjugate_function_primal (g j) (-v j)) (Finset.mem_univ i)
    have hreg_top : regularizer g v = ⊤ := by
      rw [regularizer_apply, hsum, hi_top, EReal.top_add_of_ne_bot hrest_ne_bot]
    exact (lt_top_iff_ne_top.mp (mem_effective_domain.mp hv)) hreg_top
  · intro hv
    -- Coordinatewise finiteness makes the finite separable sum stay below `⊤`.
    rw [mem_effective_domain, regularizer_apply]
    exact
      ereal_sum_lt_top
        Finset.univ
        (fun i ↦ conjugate_function_primal (g i) (-v i))
        (fun i _ ↦ mem_effective_domain.mp (hv i))

end DualBlockMinimizationView

/-- For proper primal and block terms, the dual value is finite if the conjugate of
the primal term at the sum of the dual blocks and all conjugate penalties at negated blocks
are finite above. -/
lemma dual_value_mem_finite_domain_of_smooth_conjugate_mem_effective_domain
    (f : E → EReal) (g : Fin p → E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    {v : Fin p → E}
    (hsmooth : (∑ i : Fin p, v i) ∈ effective_domain (conjugate_function_primal f))
    (hv : ∀ i : Fin p, v i ∈ effective_domain (fun z : E ↦ conjugate_function_primal (g i) (-z))) :
    v ∈ finite_domain (q(f, g)) := by
  let a : EReal := conjugate_function_primal f (∑ i : Fin p, v i)
  let b : EReal := DualBlockMinimizationView.regularizer g v
  have ha_ne_bot : a ≠ ⊥ := by
    -- Properness rules out `⊥` for the smooth conjugate block at every aggregated dual vector.
    simpa [a, conjugate_function_primal_apply] using
      conjugate_function_ne_bot_of_proper
        f
        hf_proper
        (InnerProductSpace.toDualMap ℝ E (∑ i : Fin p, v i))
  have ha_lt_top : a < ⊤ := by
    -- The helper hypothesis contributes exactly the missing upper finiteness of the smooth term.
    simpa [a] using mem_effective_domain.mp hsmooth
  have hb_eff : v ∈ effective_domain (DualBlockMinimizationView.regularizer g) := by
    -- The coordinatewise conjugate-domain hypotheses exactly reassemble into
    -- regularizer finiteness.
    exact
      (DualBlockMinimizationView.mem_effective_domain_regularizer_iff
        g hg_proper).2 hv
  have hb_lt_top : b < ⊤ := by
    simpa [b] using mem_effective_domain.mp hb_eff
  have hb_ne_bot : b ≠ ⊥ := by
    -- Properness of each block penalty keeps every conjugate term, hence their finite sum, above
    -- `⊥`.
    rw [show b = ∑ i : Fin p, conjugate_function_primal (g i) (-v i) by simp [b]]
    refine EReal.finset_sum_ne_bot Finset.univ (fun i ↦ conjugate_function_primal (g i) (-v i)) ?_
    intro i _
    simpa [conjugate_function_primal_apply] using
      conjugate_function_ne_bot_of_proper
        (g i)
        (hg_proper i)
        (InnerProductSpace.toDualMap ℝ E (-v i))
  have hobj_ne_bot : DualBlockMinimizationView.objective f g v ≠ ⊥ := by
    -- The minimization-view objective is a sum of two non-`⊥` terms.
    rw [DualBlockMinimizationView.objective_apply]
    change a + b ≠ ⊥
    exact EReal.add_ne_bot_iff.mpr ⟨ha_ne_bot, hb_ne_bot⟩
  have hobj_ne_top : DualBlockMinimizationView.objective f g v ≠ ⊤ := by
    -- The same decomposition stays below `⊤` because both summands are finite above.
    rw [DualBlockMinimizationView.objective_apply]
    change a + b ≠ ⊤
    exact ne_of_lt <| EReal.add_lt_top (ne_of_lt ha_lt_top) (ne_of_lt hb_lt_top)
  have hq_ne_top : q(f, g) v ≠ ⊤ := by
    -- The sign relation transfers the exclusion of `⊥` for the minimization objective to
    -- the exclusion of `⊤` for `q`.
    intro hq_top
    have hobj_bot : DualBlockMinimizationView.objective f g v = ⊥ := by
      rw [dual_block_dual_minimization_view_apply f g hf_proper hg_proper v, hq_top]
      simp
    exact hobj_ne_bot hobj_bot
  have hq_ne_bot : q(f, g) v ≠ ⊥ := by
    -- The same transport turns non-`⊤` of the minimization view into non-`⊥` of `q`.
    intro hq_bot
    have hobj_top : DualBlockMinimizationView.objective f g v = ⊤ := by
      rw [dual_block_dual_minimization_view_apply f g hf_proper hg_proper v, hq_bot]
      simp
    exact hobj_ne_top hobj_top
  exact
    mem_finite_domain.mpr
      ⟨mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hq_ne_top), hq_ne_bot⟩

/-- In a finite-dimensional dual block proximal-gradient problem, the dual value is
finite if every conjugate penalty evaluated at its negated dual block is finite above. -/
lemma dual_value_mem_finite_domain_of_coordinatewise_dual_term
    [FiniteDimensional ℝ E]
    (σ : PosReal) (f : E → EReal) (g : Fin p → E → EReal)
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    {v : Fin p → E}
    (hv : ∀ i : Fin p, v i ∈ effective_domain (fun z : E ↦ conjugate_function_primal (g i) (-z))) :
    v ∈ finite_domain (q(f, g)) := by
  have hconj_finite :
      ∀ z : E, conjugate_function_primal f z ≠ ⊥ ∧ conjugate_function_primal f z < ⊤ := by
    intro z
    have hfin :=
      conjugate_function_finite_of_proper_closed_strongConvexOn
        (σ : ℝ)
        σ.2
        f
        h_problem.toIsProperExtendedRealFunction
        h_problem.f_closed
        h_problem.f_strongly_convex
        (InnerProductSpace.toDual ℝ E z)
    simpa [conjugate_function_strongDual, conjugate_function_primal_apply, conjugate_function]
      using hfin
  have hsmooth :
      (∑ i : Fin p, v i) ∈ effective_domain (conjugate_function_primal f) := by
    exact mem_effective_domain.mpr (hconj_finite _).2
  exact
    dual_value_mem_finite_domain_of_smooth_conjugate_mem_effective_domain
      f
      g
      h_problem.toIsProperExtendedRealFunction
      h_problem.g_proper
      hsmooth
      hv

/-- For proper primal and block terms, a finite dual value implies that each
negated dual coordinate belongs to the effective domain of its block conjugate. -/
lemma block_dual_term_mem_effective_domain_of_mem_finite_domain
    (f : E → EReal) (g : Fin p → E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    {v : Fin p → E} (hv : v ∈ finite_domain (q(f, g))) (i : Fin p) :
    v i ∈ effective_domain (fun z : E ↦ conjugate_function_primal (g i) (-z)) := by
  let a : EReal := conjugate_function_primal f (∑ j : Fin p, v j)
  have ha_ne_bot : a ≠ ⊥ := by
    -- Properness already keeps the smooth conjugate block away from `⊥`.
    simpa [a, conjugate_function_primal_apply] using
      conjugate_function_ne_bot_of_proper
        f
        hf_proper
        (InnerProductSpace.toDualMap ℝ E (∑ j : Fin p, v j))
  have hobj_ne_top : DualBlockMinimizationView.objective f g v ≠ ⊤ := by
    -- Rewriting `objective = -q` turns the `⊥`-exclusion for `q` into the needed `⊤`-exclusion.
    rw [dual_block_dual_minimization_view_apply f g hf_proper hg_proper v]
    simpa [EReal.neg_eq_top_iff] using (mem_finite_domain.mp hv).2
  have hreg_ne_top : DualBlockMinimizationView.regularizer g v ≠ ⊤ := by
    intro hreg_top
    have hobj_top : DualBlockMinimizationView.objective f g v = ⊤ := by
      have hreg_top' : ∑ j : Fin p, conjugate_function_primal (g j) (-v j) = ⊤ := by
        simpa [DualBlockMinimizationView.regularizer_apply] using hreg_top
      rw [DualBlockMinimizationView.objective_apply,
        DualBlockMinimizationView.smoothTerm_apply,
        DualBlockMinimizationView.regularizer_apply]
      rw [hreg_top', EReal.add_top_of_ne_bot ha_ne_bot]
    exact hobj_ne_top hobj_top
  have hreg :
      v ∈ effective_domain (DualBlockMinimizationView.regularizer g) := by
    -- Finiteness of the whole minimization-view objective forces the regularizer below `⊤`.
    exact mem_effective_domain.mpr (lt_top_iff_ne_top.mpr hreg_ne_top)
  -- Once the regularizer is finite, the coordinatewise bridge recovers the requested block.
  exact
    (DualBlockMinimizationView.mem_effective_domain_regularizer_iff
      g hg_proper).1 hreg i

/-- For proper primal and block terms, an initial point with finite dual value
belongs to the effective domain of the separable conjugate regularizer. -/
lemma initial_dual_point_mem_effective_domain_minimization_view
    (f : E → EReal) (g : Fin p → E → EReal)
    (y0 : Fin p → E)
    (hf_proper : IsProperExtendedRealFunction f)
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    (hy0_finite : y0 ∈ finite_domain (q(f, g))) :
    y0 ∈ effective_domain (DualBlockMinimizationView.regularizer g) := by
  have hy0_blocks :
      ∀ i : Fin p, y0 i ∈ effective_domain (fun z : E ↦ conjugate_function_primal (g i) (-z)) := by
    -- Recover each coordinatewise conjugate-domain condition from the finite dual value.
    intro i
    exact
      block_dual_term_mem_effective_domain_of_mem_finite_domain
        f
        g
        hf_proper
        hg_proper
        hy0_finite
        i
  -- Reassemble the separable regularizer domain from the blockwise data.
  exact
    (DualBlockMinimizationView.mem_effective_domain_regularizer_iff
      g hg_proper).2 hy0_blocks

/-- In a finite-dimensional dual block proximal-gradient problem, every point
in a single primal-representation block update from a finite dual point has finite dual value. -/
lemma dual_block_primal_y_step_mem_finite_domain
    [FiniteDimensional ℝ E]
    (σ : PosReal) (f : E → EReal) (g : Fin p → E → EReal)
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    {xTilde : E} {v yNext : Fin p → E} {i : Fin p}
    (hv : v ∈ finite_domain (q(f, g)))
    (hyNext : yNext ∈ dual_block_proximal_gradient_primal_y_step g σ xTilde v i) :
    yNext ∈ finite_domain (q(f, g)) := by
  rcases (mem_dual_block_proximal_gradient_primal_y_step_iff.mp hyNext) with
    ⟨yiNext, hyiNext, hyupdate⟩
  have hcoords :
      ∀ j : Fin p, yNext j ∈ effective_domain (fun z : E ↦ conjugate_function_primal (g j) (-z)) := by
    intro j
    by_cases hji : j = i
    · subst j
      rcases (mem_dual_proximal_gradient_primal_y_step_iff.mp hyiNext) with
        ⟨u, hu, hyiEq⟩
      have hp_support :=
        scaled_proximal_support_of_mem
          (g i)
          (h_problem.g_proper i)
          (h_problem.g_convex i)
          (σ⁻¹)
          hu
      rcases hp_support with ⟨hp_eff, hsupport⟩
      have hσ_ne : (σ : ℝ) ≠ 0 := ne_of_gt σ.2
      have hvector :
          (1 / (σ⁻¹ : PosReal) : ℝ) •
              ((xTilde - ((σ⁻¹ : PosReal) : ℝ) • v i) - u) =
            -yiNext := by
        -- Normalize the active-block proximal displacement to the final dual variable `-yiNext`.
        rw [hyiEq]
        have hσ :
            (1 / (σ⁻¹ : PosReal) : ℝ) = (σ : ℝ) := by
          change (1 : ℝ) / ((σ : ℝ)⁻¹) = (σ : ℝ)
          field_simp [hσ_ne]
        rw [hσ, smul_sub, smul_sub, smul_smul]
        have hcancel : (σ : ℝ) * (((σ⁻¹ : PosReal) : ℝ)) = 1 := by
          change (σ : ℝ) * ((σ : ℝ)⁻¹) = 1
          field_simp [hσ_ne]
        rw [hcancel, one_smul]
        simp [LinearMap.id_apply]
        abel
      have hsub :
          (InnerProductSpace.toDualMap ℝ E (-yiNext) : Module.Dual ℝ E) ∈
            subdifferential (g i) u := by
        -- Convert the scaled proximal support inequality into an unscaled subgradient witness.
        have hshift : (u - yiNext) - u = -yiNext := by
          abel
        have hsupport_shift :
            u ∈ effective_domain (g i) ∧
              ∀ y ∈ effective_domain (g i),
                ((inner ℝ ((u - yiNext) - u) (y - u) : ℝ) : EReal) ≤ g i y - g i u := by
          refine ⟨hp_eff, ?_⟩
          intro y hy
          calc
            ((inner ℝ ((u - yiNext) - u) (y - u) : ℝ) : EReal)
                = ((inner ℝ (-yiNext) (y - u) : ℝ) : EReal) := by
                    rw [hshift]
            _ =
                ((inner ℝ
                    ((1 / (σ⁻¹ : PosReal) : ℝ) •
                      ((xTilde - ((σ⁻¹ : PosReal) : ℝ) • v i) - u))
                    (y - u) : ℝ) : EReal) := by
                      rw [← hvector]
            _ ≤ g i y - g i u := hsupport y hy
        have hstrong :
            InnerProductSpace.toDualMap ℝ E (-yiNext) ∈ strongDualSubdifferential (g i) u := by
          simpa only [hshift] using
            (toDualMap_sub_mem_strongDualSubdifferential_iff_forall_inner_le
              (g i) (h_problem.g_proper i) (u - yiNext) u).2 hsupport_shift
        exact mem_strongDualSubdifferential.mp hstrong
      have hyi_eff :
          yiNext ∈ effective_domain (fun z : E ↦ conjugate_function_primal (g i) (-z)) := by
        -- A subgradient witness at the active proximal point places `-yiNext` in the conjugate
        -- domain.
        simpa [conjugate_function_primal_apply] using
          mem_effective_domain_conjugate_function_of_mem_subdifferential
            (g i)
            (h_problem.g_proper i)
            hsub
      have hsame : yNext i = yiNext := by
        -- The selected coordinate is exactly the updated active block.
        have hsame' := congrArg (fun y : Fin p → E ↦ y i) hyupdate
        simpa [block_coordinate_update_apply_same] using hsame'.symm
      simpa [hsame] using hyi_eff
    · have hrest : yNext j = v j := by
        -- All inactive coordinates remain unchanged by the block update.
        have hrest' := congrArg (fun y : Fin p → E ↦ y j) hyupdate
        have hupdatej : block_coordinate_update v i (yiNext - v i) j = v j := by
          simp [block_coordinate_update_apply_ne, hji]
        exact hrest'.symm.trans hupdatej
      simpa [hrest] using
        block_dual_term_mem_effective_domain_of_mem_finite_domain
          f
          g
          h_problem.toIsProperExtendedRealFunction
          h_problem.g_proper
          hv
          j
  -- Reassemble the coordinatewise conjugate-domain invariant into finiteness of the full dual
  -- value.
  exact
    dual_value_mem_finite_domain_of_coordinatewise_dual_term
      σ
      f
      g
      h_problem
      hcoords

end

open scoped Gradient ENNReal RealInnerProductSpace

section

variable {E : Type u} {p : ℕ}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (σ : PosReal) (f : E → EReal) (g : Fin p → E → EReal)
variable (y0 yStar : Fin p → E)

/-- For a dual block proximal-gradient problem, evaluation at an identity-coupled primal argmax
is a conjugate subgradient at the dual functional represented by v. -/
lemma eval_mem_conjugate_subdifferential_of_mem_dual_primal_x_argmax
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    {v xBar : E}
    (hx : xBar ∈ dual_proximal_gradient_primal_x_argmax f LinearMap.id v) :
    Module.Dual.eval ℝ E xBar ∈
      subdifferential (conjugate_function f)
        (InnerProductSpace.toDualMap ℝ E v) := by
  have hf_convex_toReal :
      ConvexOn ℝ (effective_domain f) (fun z : E ↦ (f z).toReal) := by
    -- Strong convexity of `f` on its effective domain implies convexity of its real-valued part.
    exact (h_problem.f_strongly_convex.strictConvexOn σ.2).convexOn
  have hf_convex : is_convex_function f := by
    -- Convert the domainwise convexity statement back to the project owner `is_convex_function`.
    rw [is_convex_function_iff_convexOn_toReal (fun z _ ↦ h_problem.toIsProperExtendedRealFunction.ne_bot z)]
    exact hf_convex_toReal
  have hmax :
      IsMaxOn
        (fun x' : E ↦
          (((InnerProductSpace.toDualMap ℝ E v) x' : EReal) - f x'))
        Set.univ xBar := by
    -- Unfold the source argmax owner and rewrite the dual pairing as the Hilbert inner product.
    simpa [mem_dual_proximal_gradient_primal_x_argmax_iff,
      InnerProductSpace.toDualMap_apply_apply, real_inner_comm] using hx
  -- The argmax characterization of the conjugate subdifferential gives the evaluation functional.
  rw [subdifferential_conjugate_eq_eval_image_argmax_affine_minus
    f
    h_problem.toIsProperExtendedRealFunction
    h_problem.f_closed
    hf_convex
    (InnerProductSpace.toDualMap ℝ E v)]
  exact ⟨xBar, hmax, rfl⟩

/-- For a dual block proximal-gradient problem, a conjugate subgradient given by evaluation
at xBar identifies xBar with the gradient of the real-valued primal conjugate at v. -/
lemma conjugate_subgradient_eval_eq_gradient_point
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    {v xBar : E}
    (hx :
      Module.Dual.eval ℝ E xBar ∈
        subdifferential (conjugate_function f) (InnerProductSpace.toDualMap ℝ E v)) :
    xBar = ∇ (fun z : E ↦ (conjugate_function_primal f z).toReal) v := by
  let φ : E →ₗ[ℝ] Module.Dual ℝ E :=
    ((LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E).symm).toLinearMap.comp
      ((InnerProductSpace.toDual ℝ E).toLinearEquiv.toLinearMap)
  let xDual : Module.Dual ℝ E :=
    (LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E).symm
      (InnerProductSpace.toDual ℝ E xBar)
  have hconj_finite :
      ∀ z : E, (conjugate_function_primal f) z ≠ ⊥ ∧ (conjugate_function_primal f) z < ⊤ := by
    intro z
    -- Strong convexity of `f` makes its conjugate finite-valued everywhere.
    simpa using
      dual_based_proximal_gradient_dual_F_primal_finite_valued
        (σ := σ)
        (f := f)
        (A := (LinearMap.id : E →ₗ[ℝ] E))
        h_problem.toIsProperExtendedRealFunction
        h_problem.f_closed
        h_problem.f_strongly_convex
        z
  have hconj_convex : is_convex_function (conjugate_function_primal f) := by
    -- The conjugate objective is convex on the primal space.
    simpa using
      dual_based_proximal_gradient_dual_F_primal_convex
        (f := f)
        (A := (LinearMap.id : E →ₗ[ℝ] E))
  have hconj_diff :
      DifferentiableAt ℝ (fun z : E ↦ (conjugate_function_primal f z).toReal) v := by
    -- The conjugate is differentiable everywhere by strong convexity.
    exact
      (conjugate_function_primal.isLSmoothOn_of_strongConvexOn
        σ f
        h_problem.toIsProperExtendedRealFunction
        h_problem.f_closed
        h_problem.f_strongly_convex).1 v (by simp)
  have hv_interior : v ∈ interior (finite_domain (conjugate_function_primal f)) := by
    have hfinite_domain_univ : finite_domain (conjugate_function_primal f) = Set.univ := by
      ext z
      constructor
      · intro _
        simp
      · intro _
        rcases hconj_finite z with ⟨hz_ne_bot, hz_lt_top⟩
        exact ⟨hz_lt_top, hz_ne_bot⟩
    -- Finite-valuedness everywhere identifies the interior with `Set.univ`.
    simpa [hfinite_domain_univ]
  have hx_primal : xDual ∈ subdifferential (conjugate_function_primal f) v := by
    have hφ_apply (z : E) : φ z = (InnerProductSpace.toDualMap ℝ E z : Module.Dual ℝ E) := by
      ext w
      simp [φ, InnerProductSpace.toDual_apply_eq_toDualMap_apply]
    have hφdual :
        φ.dualMap (Module.Dual.eval ℝ E xBar) = xDual := by
      ext z
      simp [xDual, φ, InnerProductSpace.toDual_apply_eq_toDualMap_apply, real_inner_comm]
    have hpullback :
        φ.dualMap (Module.Dual.eval ℝ E xBar) ∈
          subdifferential (fun z : E ↦ conjugate_function f (φ z)) v := by
      -- Pull the given conjugate subgradient back through the Riesz identification.
      exact
        (subdifferential_precompose_affineMap_subset
          (f := conjugate_function f)
          (φ := φ.toAffineMap)
          (x := v))
          ⟨Module.Dual.eval ℝ E xBar, hx, rfl⟩
    have hsubset :
        (fun z : E ↦ conjugate_function f (φ z)) = (conjugate_function_primal f) := by
      funext z
      simpa [hφ_apply z] using (conjugate_function_primal_apply f z).symm
    simpa [hsubset, hφdual] using hpullback
  have hx_strong :
      InnerProductSpace.toDual ℝ E xBar ∈ strongDualSubdifferential (conjugate_function_primal f) v := by
    have hx_image :
        InnerProductSpace.toDual ℝ E xBar ∈
          (LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E) ''
            subdifferential (conjugate_function_primal f) v := by
      refine ⟨xDual, hx_primal, ?_⟩
      ext z
      simp [xDual, InnerProductSpace.toDual_apply_eq_toDualMap_apply]
    simpa [strongDualSubdifferential_eq_image_subdifferential] using hx_image
  have hsingleton :=
    subdifferential_eq_singleton_gradient_of_differentiableAt
      (f := (conjugate_function_primal f))
      v
      hconj_convex
      ⟨hv_interior, hconj_diff⟩
  have hx_eq_dual :
      InnerProductSpace.toDual ℝ E xBar =
        InnerProductSpace.toDual ℝ E
          (∇ (fun z : E ↦ (conjugate_function_primal f z).toReal) v) := by
    have :
        InnerProductSpace.toDual ℝ E xBar ∈
          ({InnerProductSpace.toDual ℝ E
              (∇ (fun z : E ↦ (conjugate_function_primal f z).toReal) v)} : Set (StrongDual ℝ E)) := by
      simpa [hsingleton] using hx_strong
    simpa using this
  -- Injectivity of the Riesz map identifies the primal point with the canonical gradient point.
  exact (InnerProductSpace.toDual ℝ E).injective hx_eq_dual

/-- For a dual block proximal-gradient problem, an identity-coupled primal argmax at v is the
gradient of the real-valued primal conjugate at v. -/
lemma dual_primal_argmax_eq_conjugate_gradient
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    {v xBar : E}
    (hx : xBar ∈ dual_proximal_gradient_primal_x_argmax f LinearMap.id v) :
    xBar = ∇ (fun z : E ↦ (conjugate_function_primal f z).toReal) v := by
  -- Follow the source route: argmax gives a conjugate subgradient, and differentiability of `f∗`
  -- collapses that subgradient to the singleton gradient point.
  exact
    conjugate_subgradient_eval_eq_gradient_point
      (f := f)
      (g := g)
      (σ := σ)
      h_problem
      (eval_mem_conjugate_subdifferential_of_mem_dual_primal_x_argmax
        (f := f)
        (g := g)
        (σ := σ)
        h_problem
        hx)

/-- For a dual block problem, a maximizer of the dual objective minimizes its sign-reversed view. -/
lemma optimal_dual_point_mem_unconstrained_problem_solutions_minimization_view
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    {yStar : Fin p → E}
    (hyStar : yStar ∈ Λ*(f, g)) :
    yStar ∈
      unconstrained_problem_solutions (DualBlockMinimizationView.objective f g) := by
  -- Rewrite the minimization surface to `-q`, then use the global maximality of
  -- `yStar` for the dual objective.
  rw [mem_unconstrained_problem_solutions_iff_forall_le]
  intro yBar
  have hmax_all : ∀ yBar' : Fin p → E, q(f, g) yBar' ≤ q(f, g) yStar := by
    simpa [mem_dual_block_proximal_gradient_dual_optimal_set, isMaxOn_univ_iff] using hyStar
  have hmax : q(f, g) yBar ≤ q(f, g) yStar := by
    exact hmax_all yBar
  -- Replace the objective by `-q` on both points and negate the source inequality.
  rw [dual_block_dual_minimization_view_apply
      f g h_problem.toIsProperExtendedRealFunction h_problem.g_proper yStar,
    dual_block_dual_minimization_view_apply
      f g h_problem.toIsProperExtendedRealFunction h_problem.g_proper yBar]
  simpa using (EReal.neg_le_neg_iff.mpr hmax)

/-- For a dual block problem with finite initial and optimal dual values, the negative of the
real dual optimum is the greatest lower bound of the minimization-view objective. -/
lemma dual_block_minimization_view_optimal_value_isGLB
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    (hyStar : yStar ∈ Λ*(f, g))
    (hy0_finite : y0 ∈ finite_domain (q(f, g)))
    (hyStar_finite : yStar ∈ finite_domain (q(f, g))) :
    IsGLB
      (Set.range (DualBlockMinimizationView.objective f g))
      (((-EReal.toReal (q_opt(f, g)) : ℝ)) : EReal) := by
  have hqOpt_ne_bot : q_opt(f, g) ≠ ⊥ := by
    intro hqOpt_bot
    have hle : q(f, g) y0 ≤ q_opt(f, g) :=
      dual_objective_le_dual_problem_value (f := f) (g := g) y0
    have hy0_ne_bot : q(f, g) y0 ≠ ⊥ := (mem_finite_domain.mp hy0_finite).2
    exact hy0_ne_bot (by simpa [hqOpt_bot] using hle)
  have hqOpt_ne_top : q_opt(f, g) ≠ ⊤ := by
    rw [← dual_objective_eq_of_mem_optimal_set
      f g hyStar]
    exact (mem_finite_domain.mp hyStar_finite).1.ne
  have hqOpt_coe :
      (((EReal.toReal (q_opt(f, g)) : ℝ)) : EReal) = q_opt(f, g) :=
    EReal.coe_toReal hqOpt_ne_top hqOpt_ne_bot
  have hneg_qOpt_coe :
      (((-EReal.toReal (q_opt(f, g)) : ℝ)) : EReal) = -q_opt(f, g) := by
    -- Coerce the finite optimal value to `ℝ`, then negate on both sides.
    simpa using congrArg Neg.neg hqOpt_coe
  constructor
  · rintro _ ⟨yBar, rfl⟩
    have hmax : q(f, g) yBar ≤ q_opt(f, g) :=
      dual_objective_le_dual_problem_value (f := f) (g := g) yBar
    -- Rewrite the minimization-view value to `-q(yBar)` and compare it against `-q_opt`.
    calc
      (((-EReal.toReal (q_opt(f, g)) : ℝ)) : EReal) = -q_opt(f, g) := hneg_qOpt_coe
      _ ≤ -q(f, g) yBar := by
        simpa using (EReal.neg_le_neg_iff.mpr hmax)
      _ = DualBlockMinimizationView.objective f g yBar := by
            rw [dual_block_dual_minimization_view_apply
              f g h_problem.toIsProperExtendedRealFunction h_problem.g_proper yBar]
  · intro b hb
    have hyStar_lb :
        b ≤ DualBlockMinimizationView.objective f g yStar :=
      hb ⟨yStar, rfl⟩
    -- Evaluate the lower bound at the chosen optimizer and rewrite the value back to `-q_opt`.
    calc
      b ≤ DualBlockMinimizationView.objective f g yStar := hyStar_lb
      _ = -q(f, g) yStar := by
            rw [dual_block_dual_minimization_view_apply
              f g h_problem.toIsProperExtendedRealFunction h_problem.g_proper yStar]
      _ = -q_opt(f, g) := by
            rw [dual_objective_eq_of_mem_optimal_set
              f g hyStar]
      _ = (((-EReal.toReal (q_opt(f, g)) : ℝ)) : EReal) := hneg_qOpt_coe.symm

/-- A point in the effective domain of every proper block function maps under duplication into
the effective domain of the separable sum on the L² block space. -/
lemma constant_block_mem_effective_domain_piLp_separableSum
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    {xHat : E}
    (hxHat_g : ∀ i : Fin p, xHat ∈ effective_domain (g i)) :
    (dual_block_duplication E p).toLinearMap xHat ∈ effective_domain (PiLp.separableSum g) := by
  -- The duplicated block vector has every coordinate equal to `xHat`, so the coordinatewise
  -- effective-domain criterion closes immediately.
  rw [PiLp.mem_effective_domain_separableSum_iff g hg_proper]
  simpa [dual_block_duplication_apply] using hxHat_g

/-- If a point lies in the intrinsic interior of every proper block function’s effective domain,
its duplication lies in the intrinsic interior of the L² separable sum’s effective domain. -/
lemma dual_block_duplication_mem_intrinsicInterior_separableSum
    (hg_proper : ∀ i : Fin p, IsProperExtendedRealFunction (g i))
    {xHat : E}
    (hxHat_g : ∀ i : Fin p, xHat ∈ intrinsicInterior ℝ (effective_domain (g i))) :
    (dual_block_duplication E p).toLinearMap xHat ∈
      intrinsicInterior ℝ (effective_domain (PiLp.separableSum g)) := by
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin p ↦ E)
  have hraw :
      e ((dual_block_duplication E p).toLinearMap xHat) ∈
        intrinsicInterior ℝ (Set.pi Set.univ (fun i ↦ effective_domain (g i))) := by
    -- First build the raw product intrinsic-interior witness from the coordinatewise data.
    simpa [e, dual_block_duplication_apply] using!
      (mem_intrinsicInterior_univ_pi_of_forall hxHat_g)
  -- Then transport that raw witness back to the `PiLp` owner through the coordinate equivalence.
  rw [PiLp.effective_domain_separableSum_eq_preimage g hg_proper]
  exact mem_intrinsicInterior_preimage_of_continuousLinearEquiv e hraw

/-- A dual block proximal-gradient problem induces a linearly coupled problem with the same
primal function and modulus, the duplication map, and the separable sum of the block terms. -/
lemma dual_block_problem_to_dual_based_problem :
    IsDualBlockProximalGradientProblem f g σ →
    IsDualBasedProximalGradientProblem
      f
      (PiLp.separableSum g)
      (dual_block_duplication E p).toLinearMap
      σ := by
  intro h_problem
  -- Transport the block problem data and qualification witness to the L² product.
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ (fun _ : Fin p ↦ E)
  have hsum_proper :
      IsProperExtendedRealFunction (separableSum g) :=
    separableSum_proper g h_problem.g_proper
  have hsum_closed :
      LowerSemicontinuous (separableSum g) :=
    separableSum_closed g h_problem.g_closed
  have hsum_convex :
      is_convex_function (separableSum g) :=
    separableSum_convex g h_problem.g_proper h_problem.g_convex
  refine
    { toIsProperExtendedRealFunction := h_problem.toIsProperExtendedRealFunction
      f_closed := h_problem.f_closed
      f_strongly_convex := h_problem.f_strongly_convex
      g_proper := by
        refine
          { ne_bot := ?_
            effective_domain_nonempty := ?_ }
        · intro z
          simpa [PiLp.separableSum, e] using hsum_proper.ne_bot (e z)
        · rcases hsum_proper.effective_domain_nonempty with ⟨z, hz⟩
          refine ⟨e.symm z, ?_⟩
          simpa [PiLp.separableSum, e, mem_effective_domain] using hz
      g_closed := by
        -- Lower semicontinuity transports along the coordinate equivalence to the `PiLp` owner.
        simpa [Function.comp, PiLp.separableSum, e] using! hsum_closed.comp e.continuous
      g_convex := by
        -- Convexity is invariant under precomposition with the coordinate linear equivalence.
        simpa [PiLp.separableSum, e] using
          is_convex_function_precompose_linearMap_add hsum_convex e.toLinearMap 0
      qualification := ?_ }
  rcases IsDualBlockProximalGradientProblem.exists_mem_intrinsicInterior h_problem with
    ⟨xHat, hxHat_f, hxHat_g⟩
  refine ⟨xHat, hxHat_f, ?_⟩
  exact dual_block_duplication_mem_intrinsicInterior_separableSum
    g h_problem.g_proper hxHat_g

/-- For a dual block problem, the optimized dual value equals the Lagrange dual value of the
linearly coupled problem with block duplication and the L² separable sum. -/
lemma dual_block_problem_value_eq_duplicated_dual_problem_value
    (h_problem : IsDualBlockProximalGradientProblem f g σ) :
    dual_based_proximal_gradient_lagrange_dual_problem_value
        f
        (PiLp.separableSum g)
        (dual_block_duplication E p) =
      q_opt(f, g) := by
  let Y := PiLp (2 : ENNReal) (fun _ : Fin p ↦ E)
  -- Compare the two optimal values as suprema of the same pointwise objective, viewed once on the
  -- duplicated-owner dual space and once on the source block-dual owner.
  rw [dual_based_proximal_gradient_lagrange_dual_problem_value,
    dual_block_proximal_gradient_dual_problem_value_eq_sSup]
  apply le_antisymm
  · refine sSup_le ?_
    rintro z ⟨φ, rfl⟩
    let φc : StrongDual ℝ Y := LinearMap.toContinuousLinearMap φ
    rcases (InnerProductSpace.toDual ℝ Y).surjective φc with ⟨v, hv⟩
    have hφ : φ = InnerProductSpace.toDualMap ℝ Y v := by
      ext w
      have hw := congrArg (fun ψ : StrongDual ℝ Y ↦ ψ w) hv.symm
      simpa [φc, Y, InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hw
    rw [hφ]
    have hobj :
        dual_based_proximal_gradient_lagrange_dual_objective
            f
            (PiLp.separableSum g)
            (dual_block_duplication E p)
            (InnerProductSpace.toDualMap ℝ Y v) =
          q(f, g) v := by
      calc
        dual_based_proximal_gradient_lagrange_dual_objective
            f
            (PiLp.separableSum g)
            (dual_block_duplication E p)
            (InnerProductSpace.toDualMap ℝ Y v) =
          dual_based_proximal_gradient_lagrange_dual_objective_primal
            f
            (PiLp.separableSum g)
            (dual_block_duplication E p)
            v := by
              simpa [Y] using
                (primalDualObjective_eq_dualOwner
                  (f := f)
                  (g := PiLp.separableSum g)
                  (A := dual_block_duplication E p)
                  (y := v)).symm
        _ = q(f, g) v := by
              simpa [Y] using
                (dual_block_proximal_gradient_lagrange_dual_objective_primal_eq_dual_objective
                  (f := f)
                  (g := g)
                  (hg_proper := h_problem.g_proper)
                  v)
    have hs :
        q(f, g) v ≤ sSup (Set.range (q(f, g))) :=
      le_sSup ⟨v, rfl⟩
    exact hobj.le.trans hs
  · refine sSup_le ?_
    rintro z ⟨v, rfl⟩
    have hobj :
        dual_based_proximal_gradient_lagrange_dual_objective
            f
            (PiLp.separableSum g)
            (dual_block_duplication E p)
            (InnerProductSpace.toDualMap ℝ Y (WithLp.toLp 2 v)) =
          q(f, g) v := by
      calc
        dual_based_proximal_gradient_lagrange_dual_objective
            f
            (PiLp.separableSum g)
            (dual_block_duplication E p)
            (InnerProductSpace.toDualMap ℝ Y (WithLp.toLp 2 v)) =
          dual_based_proximal_gradient_lagrange_dual_objective_primal
            f
            (PiLp.separableSum g)
            (dual_block_duplication E p)
            (WithLp.toLp 2 v) := by
              simpa [Y] using
                (primalDualObjective_eq_dualOwner
                  (f := f)
                  (g := PiLp.separableSum g)
                  (A := dual_block_duplication E p)
                  (y := WithLp.toLp 2 v)).symm
        _ = q(f, g) v := by
              simpa [PiLp.toLp_apply] using
                (dual_block_proximal_gradient_lagrange_dual_objective_primal_eq_dual_objective
                  (f := f)
                  (g := g)
                  (hg_proper := h_problem.g_proper)
                  (WithLp.toLp 2 v))
    have hs :
        q(f, g) v ≤
          sSup
            (Set.range
              (dual_based_proximal_gradient_lagrange_dual_objective
                f
                (PiLp.separableSum g)
                (dual_block_duplication E p))) := by
      calc
        q(f, g) v =
            dual_based_proximal_gradient_lagrange_dual_objective
              f
              (PiLp.separableSum g)
              (dual_block_duplication E p)
              (InnerProductSpace.toDualMap ℝ Y (WithLp.toLp 2 v)) := hobj.symm
        _ ≤
            sSup
              (Set.range
                (dual_based_proximal_gradient_lagrange_dual_objective
                  f
                  (PiLp.separableSum g)
                  (dual_block_duplication E p))) := by
              exact le_sSup ⟨InnerProductSpace.toDualMap ℝ Y (WithLp.toLp 2 v), rfl⟩
    exact hs

/-- Under the dual block problem assumptions, the derivative of the minimization-view smooth
term at zero block displacement is given by the conjugate gradient at the block sum. -/
lemma dual_block_minimization_view_block_partial_gradient_spec
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    (i : Fin p) (w : Fin p → E) :
    HasFDerivAt
      (block_coordinate_slice (DualBlockMinimizationView.smoothTerm f) w i)
      (InnerProductSpace.toDualMap ℝ E
        (gradient (fun z : E ↦ (conjugate_function_primal f z).toReal) (∑ j : Fin p, w j)))
      0 := by
  let φ : E → ℝ := fun z ↦ (conjugate_function_primal f z).toReal
  have hdiffAt : DifferentiableAt ℝ φ (∑ j : Fin p, w j) := by
    -- Strong convexity gives differentiability of the conjugate real lift at every aggregated dual sum.
    exact
      (conjugate_function_primal.isLSmoothOn_of_strongConvexOn
        σ f
        h_problem.toIsProperExtendedRealFunction
        h_problem.f_closed
        h_problem.f_strongly_convex).1
        (∑ j : Fin p, w j)
        (by simp)
  have hbase :
      HasFDerivAt
        φ
        (InnerProductSpace.toDualMap ℝ E (gradient φ (∑ j : Fin p, w j)))
        (∑ j : Fin p, w j) := by
    -- Rewrite differentiability into the Fréchet derivative shape used by the chain rule.
    convert! hdiffAt.hasGradientAt.hasFDerivAt using 1
  have hshift :
      HasFDerivAt
        (fun d : E ↦ (∑ j : Fin p, w j) + d)
        (ContinuousLinearMap.id ℝ E)
        0 := by
    -- The affine re-centering map `d ↦ ∑ w_j + d` has derivative `id`.
    simpa using
      ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_add (∑ j : Fin p, w j) :
        HasFDerivAt
          (fun d : E ↦ (∑ j : Fin p, w j) + (ContinuousLinearMap.id ℝ E d))
          (ContinuousLinearMap.id ℝ E)
          0)
  have hbase0 :
      HasFDerivAt
        φ
        (InnerProductSpace.toDualMap ℝ E (gradient φ (∑ j : Fin p, w j)))
        ((∑ j : Fin p, w j) + 0) := by
    simpa using hbase
  have hcomp := hbase0.comp 0 hshift
  have hslice :
      block_coordinate_slice (DualBlockMinimizationView.smoothTerm f) w i =
        fun d : E ↦ φ ((∑ j : Fin p, w j) + d) := by
    funext d
    simp [block_coordinate_slice_apply, DualBlockMinimizationView.smoothTerm_apply, φ,
      sum_block_coordinate_update, add_comm, add_left_comm, add_assoc]
  -- Route correction: rewrite the block slice through the aggregated block-sum normal form before
  -- consuming the composed derivative.
  rw [hslice]
  simpa using! hcomp

/-- Under the dual block problem assumptions, changing one block by d changes the conjugate
gradient at the block sum by at most σ⁻¹ * ‖d‖. -/
lemma dual_block_minimization_view_block_partial_gradient_lipschitz
    (h_problem : IsDualBlockProximalGradientProblem f g σ)
    (i : Fin p) (w : Fin p → E) (d : E) :
    ‖(gradient (fun z : E ↦ (conjugate_function_primal f z).toReal) (∑ j : Fin p, w j)) -
        (gradient (fun z : E ↦ (conjugate_function_primal f z).toReal)
          (∑ j : Fin p, block_coordinate_update w i d j))‖ ≤
      (σ⁻¹ : ℝ) * ‖d‖ := by
  let φ : E → ℝ := fun z ↦ (conjugate_function_primal f z).toReal
  have hsmooth :
      is_l_smooth_on φ Set.univ (Real.toNNReal (1 / (σ : ℝ))) := by
    -- Strong convexity gives the global `1 / σ` smoothness of the conjugate term on the primal space.
    simpa [φ] using
      conjugate_function_primal.isLSmoothOn_of_strongConvexOn
        σ
        f
        h_problem.toIsProperExtendedRealFunction
        h_problem.f_closed
        h_problem.f_strongly_convex
  have hgrad :=
    (is_l_smooth_on_iff_forall_norm_sub_le.mp hsmooth).2
      (∑ j : Fin p, w j)
      (by simp)
      (∑ j : Fin p, block_coordinate_update w i d j)
      (by simp)
  have hσ_nonneg : 0 ≤ 1 / (σ : ℝ) := by
    exact div_nonneg (by norm_num) (le_of_lt σ.2)
  have hgrad' :
      ‖(gradient (fun z : E ↦ (conjugate_function_primal f z).toReal) (∑ j : Fin p, w j)) -
          (gradient (fun z : E ↦ (conjugate_function_primal f z).toReal)
            (∑ j : Fin p, block_coordinate_update w i d j))‖ ≤
        (1 / (σ : ℝ)) * ‖∑ j : Fin p, w j - ∑ j : Fin p, block_coordinate_update w i d j‖ := by
    calc
      ‖(gradient (fun z : E ↦ (conjugate_function_primal f z).toReal) (∑ j : Fin p, w j)) -
          (gradient (fun z : E ↦ (conjugate_function_primal f z).toReal)
            (∑ j : Fin p, block_coordinate_update w i d j))‖
          ≤ ((Real.toNNReal (1 / (σ : ℝ)) : NNReal) : ℝ) *
              ‖∑ j : Fin p, w j - ∑ j : Fin p, block_coordinate_update w i d j‖ :=
        hgrad
      _ = (1 / (σ : ℝ)) * ‖∑ j : Fin p, w j - ∑ j : Fin p, block_coordinate_update w i d j‖ := by
          have hσ_cast :
              (((Real.toNNReal (1 / (σ : ℝ)) : NNReal) : ℝ)) = 1 / (σ : ℝ) := by
            exact congrArg (fun x : NNReal => (x : ℝ)) (Real.toNNReal_of_nonneg hσ_nonneg)
          rw [hσ_cast]
  -- After rewriting the updated aggregated sum as `∑ w_j + d`, the global smoothness bound
  -- collapses to the desired one-block estimate.
  calc
    ‖(gradient (fun z : E ↦ (conjugate_function_primal f z).toReal) (∑ j : Fin p, w j)) -
        (gradient (fun z : E ↦ (conjugate_function_primal f z).toReal)
          (∑ j : Fin p, block_coordinate_update w i d j))‖
        ≤ (1 / (σ : ℝ)) * ‖∑ j : Fin p, w j - ∑ j : Fin p, block_coordinate_update w i d j‖ :=
      hgrad'
    _ = (σ⁻¹ : ℝ) * ‖d‖ := by
      simp [sum_block_coordinate_update, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
        norm_neg]

end
