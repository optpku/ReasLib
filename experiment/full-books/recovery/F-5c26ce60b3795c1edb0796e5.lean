import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5c26ce60b3795c1edb0796e5




-- Declarations for this item will be appended below by the statement pipeline.

universe u v

noncomputable section

open scoped Gradient

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/- Algorithm 12.1 is `source-facing` in the chapter's dual proximal-gradient API.

Domain sampling against the nearby project owners identifies:
- `proximal_gradient_step` and `is_proximal_gradient_trajectory` from Chapter 10 as the
  `core/canonical` owners for the generic proximal-gradient step and trajectory;
- `prox[...]` from Chapter 6 as the canonical owner for the underlying proximal step;
- `PosReal` from Chapter 6 as the positive stepsize owner;
- the operator norm on `ContinuousLinearMap` as the canonical source of the bound
  `L_F = ‖A‖² / σ`.

Since the source algorithm specifies an initialization `y^0`, a constant admissible parameter
`L ≥ L_F`, and the usual proximal-gradient recursion for the dual objective `F + G`, the clean
public API is a thin source-facing specialization of the Chapter 10 trajectory owner together with
the small subtype of admissible constant stepsizes. The one-step owner below keeps an explicit map
parameter only as a helper layer for Chapter 12 bridge statements; the main labeled trajectory
owner reuses the canonical Chapter 10 proximal-gradient surface directly. -/

-- Semantic search note: `lean_leansearch` confirmed `gradient` as the canonical owner for the
-- explicit dual smooth term, and the surrounding owner/API choice was then verified against the
-- local Chapter 6 and Chapter 10 declarations.

/-  The dual smoothness bound `L_F = ‖A‖² / σ` attached to the dual representation. -/

def recovered_0
    (A : E →L[ℝ] V) (σ : PosReal) : ℝ :=
  ‖A‖ ^ (2 : ℕ) / (σ : ℝ)

-- Proof sketch: unfold `dual_based_proximal_gradient_dual_lipschitz_constant`; the displayed
-- scalar is exactly the textbook bound `‖A‖² / σ`.
/-  Expanding the dual smoothness bound gives the textbook value `‖A‖² / σ`. -/

example : @recovered_0 = @_root_.dual_based_proximal_gradient_dual_lipschitz_constant := rfl
#print axioms recovered_0

theorem recovered_1
    (A : E →L[ℝ] V) (σ : PosReal) :
    dual_based_proximal_gradient_dual_lipschitz_constant A σ =
      ‖A‖ ^ (2 : ℕ) / (σ : ℝ) := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_lipschitz_constant_eq
  | exact _root_.dual_based_proximal_gradient_dual_lipschitz_constant_eq (A := A) (σ := σ)
  | solve | apply _root_.dual_based_proximal_gradient_dual_lipschitz_constant_eq <;> assumption

#print axioms recovered_1

abbrev recovered_2
    (A : E →L[ℝ] V) (σ : PosReal) :=
  { L : PosReal // dual_based_proximal_gradient_dual_lipschitz_constant A σ ≤ (L : ℝ) }


example : @recovered_2 = @_root_.DualBasedProximalGradientDualStepsizeParameter := rfl
#print axioms recovered_2
namespace DualBasedProximalGradientDualStepsizeParameter

-- Proof sketch: the subtype condition in
-- `DualBasedProximalGradientDualStepsizeParameter A σ` is exactly the required lower bound.
/-  Every admissible dual proximal-gradient parameter satisfies `‖A‖² / σ ≤ L`. -/

theorem recovered_3
    {A : E →L[ℝ] V} {σ : PosReal}
    (L : DualBasedProximalGradientDualStepsizeParameter A σ) :
    dual_based_proximal_gradient_dual_lipschitz_constant A σ ≤ (L : ℝ) := by
  first
  | exact _root_.DualBasedProximalGradientDualStepsizeParameter.lower_bound
  | exact _root_.DualBasedProximalGradientDualStepsizeParameter.lower_bound (A := A) (σ := σ) (L := L)
  | solve | apply _root_.DualBasedProximalGradientDualStepsizeParameter.lower_bound <;> assumption

#print axioms DualBasedProximalGradientDualStepsizeParameter.recovered_3
end DualBasedProximalGradientDualStepsizeParameter

/-  The admissible next dual iterates from `y^k` are the proximal points of `(1 / L) G` at the
forward-gradient point `y^k - (1 / L) gradF(y^k)`, where `gradF` represents the gradient of the
smooth term `F`. -/

def recovered_4
    (G : V → EReal) (gradF : V → V) (L : PosReal) (yk : V) : Set V :=
  prox[((((1 / L : PosReal) : EReal) • G))] (yk - (1 / L : ℝ) • gradF yk)

-- Proof sketch: unfold `dual_based_proximal_gradient_dual_step`; membership is definitionally
-- proximal-set membership for the scaled nonsmooth term at the forward-gradient point.
/-  A point belongs to the dual proximal-gradient step set exactly when it is a proximal point of
`(1 / L) G` at `y^k - (1 / L) gradF(y^k)`. -/

example : @recovered_4 = @_root_.dual_based_proximal_gradient_dual_step := rfl
#print axioms recovered_4

@[simp] theorem recovered_5
    {G : V → EReal} {gradF : V → V} {L : PosReal} {yk yNext : V} :
    yNext ∈ dual_based_proximal_gradient_dual_step G gradF L yk ↔
      yNext ∈ prox[((((1 / L : PosReal) : EReal) • G))]
        (yk - (1 / L : ℝ) • gradF yk) := by
  first
  | exact _root_.mem_dual_based_proximal_gradient_dual_step_iff
  | exact _root_.mem_dual_based_proximal_gradient_dual_step_iff (G := G) (gradF := gradF) (L := L) (yk := yk) (yNext := yNext)
  | solve | apply _root_.mem_dual_based_proximal_gradient_dual_step_iff <;> assumption

#print axioms recovered_5


theorem recovered_7
    {F G : V → EReal} [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0) :
    y 0 = y0 := by
  first
  | exact _root_.is_dual_based_proximal_gradient_dual_trajectory_zero
  | exact _root_.is_dual_based_proximal_gradient_dual_trajectory_zero (F := F) (G := G) (A := A) (σ := σ) (L := L) (y := y) (y0 := y0) (h := h)
  | solve | apply _root_.is_dual_based_proximal_gradient_dual_trajectory_zero <;> assumption

#print axioms recovered_7

theorem recovered_8
    {F G : V → EReal} [InnerProductSpace ℝ V] [CompleteSpace V]
    {A : E →L[ℝ] V} {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0)
    (k : ℕ) :
    y k ∈ interior (effective_domain F) ∧
      y (k + 1) ∈ proximal_gradient_step F G (y k) (L : PosReal) := by
  first
  | exact _root_.is_dual_based_proximal_gradient_dual_trajectory_step
  | exact _root_.is_dual_based_proximal_gradient_dual_trajectory_step (F := F) (G := G) (A := A) (σ := σ) (L := L) (y := y) (y0 := y0) (h := h) (k := k)
  | solve | apply _root_.is_dual_based_proximal_gradient_dual_trajectory_step <;> assumption

#print axioms recovered_8
end

section

variable {V : Type v}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

-- Proof sketch: unfold both step owners at the canonical gradient of `F`; the proximal-point
-- sets coincide definitionally.
/-  The Chapter 12 dual-step formula with the canonical gradient of `F` is exactly the Chapter 10
proximal-gradient step for the composite objective `F + G`. -/

theorem recovered_9
    (F G : V → EReal) (L : PosReal)
    (yk : V) :
    dual_based_proximal_gradient_dual_step
        G
        (fun y : V ↦ ∇ (fun z : V ↦ (F z).toReal) y)
        L
        yk =
      proximal_gradient_step F G yk L := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_step_eq_proximal_gradient_step
  | exact _root_.dual_based_proximal_gradient_dual_step_eq_proximal_gradient_step (F := F) (G := G) (L := L) (yk := yk)
  | solve | apply _root_.dual_based_proximal_gradient_dual_step_eq_proximal_gradient_step <;> assumption

#print axioms recovered_9

theorem is_dual_based_proximal_gradient_dual_trajectory.recovered_10
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : V → EReal} {A : E →L[ℝ] V} {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A σ}
    {y : ℕ → V} {y0 : V}
    (h : is_dual_based_proximal_gradient_dual_trajectory F G L y y0) :
    is_proximal_gradient_trajectory F G y (fun _ ↦ (L : PosReal)) := by
  first
  | exact _root_.is_dual_based_proximal_gradient_dual_trajectory.toIsProximalGradientTrajectory
  | exact _root_.is_dual_based_proximal_gradient_dual_trajectory.toIsProximalGradientTrajectory (E := E) (F := F) (G := G) (A := A) (σ := σ) (L := L) (y := y) (y0 := y0) (h := h)
  | solve | apply _root_.is_dual_based_proximal_gradient_dual_trajectory.toIsProximalGradientTrajectory <;> assumption

#print axioms is_dual_based_proximal_gradient_dual_trajectory.recovered_10
end

section

variable {E : Type u}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-  The reciprocal parameter `σ⁻¹` is an admissible dual proximal-gradient stepsize for the
identity map. -/

theorem recovered_11
    (σ : PosReal) :
    dual_based_proximal_gradient_dual_lipschitz_constant
        (ContinuousLinearMap.id ℝ E) σ ≤ ((σ⁻¹ : PosReal) : ℝ) := by
  first
  | exact _root_.dual_based_proximal_gradient_identity_stepsize_parameter_lower_bound
  | exact _root_.dual_based_proximal_gradient_identity_stepsize_parameter_lower_bound (σ := σ)
  | solve | apply _root_.dual_based_proximal_gradient_identity_stepsize_parameter_lower_bound <;> assumption

#print axioms recovered_11

abbrev recovered_12
    (σ : PosReal) :
    DualBasedProximalGradientDualStepsizeParameter
      (ContinuousLinearMap.id ℝ E) σ :=
  ⟨σ⁻¹, dual_based_proximal_gradient_identity_stepsize_parameter_lower_bound σ⟩


example : @recovered_12 = @_root_.dual_based_proximal_gradient_identity_stepsize_parameter := rfl
#print axioms recovered_12
end


end


end Recovery_F_5c26ce60b3795c1edb0796e5
