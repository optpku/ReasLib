/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Ring

/-!
# Regularized maximum objectives

A smoothed primal objective adds a primal offset to the supremum of a
dual maximand. The maximand couples the primal and dual variables
bilinearly and subtracts a dual penalty and a weighted regularizer.
For fixed dual variable it is affine in the primal variable. The module
defines the argmax set, evaluates the supremum at its members, and gives
a specialization with a linear-plus-quadratic dual penalty.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 6.
* Yurii Nesterov, *Smooth Minimization of Non-Smooth Functions* (2005), Section 2.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section

universe u v

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The penalized dual maximand
`u ↦ ⟪A x, u⟫ - \hat φ(u) - μ₂ d₂(u)` appearing in the smoothed primal objective. -/
def smoothedPrimalObjectiveMaximand
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (hatφ d₂ : E₂ → ℝ) (μ₂ : ℝ) (x : E₁) : E₂ → ℝ :=
  fun u ↦ A x u - hatφ u - μ₂ * d₂ u

/-- The smoothed primal objective at `x` is
`hatf x + sSup (smoothedPrimalObjectiveMaximand A hatφ d₂ μ₂ x '' Q₂)`.
In the smoothing setting, `μ₂` is positive and `d₂` is a prox-function on `Q₂`.
Whenever the penalized maximand has a feasible maximizer on `Q₂`, the objective equals
`\hat f(x) + max_{u ∈ Q₂} {⟪A x, u⟫ - \hat φ(u) - μ₂ d₂(u)}`. -/
def smoothedPrimalObjective
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q₂ : Set E₂)
    (hatf : E₁ → ℝ) (hatφ d₂ : E₂ → ℝ) (μ₂ : ℝ) : E₁ → ℝ :=
  fun x ↦ hatf x + sSup (smoothedPrimalObjectiveMaximand A hatφ d₂ μ₂ x '' Q₂)

-- Proof sketch: unfold `smoothedPrimalObjective`; the right-hand side is exactly the defining
-- formula `\hat f(x) + sup_{u ∈ Q₂} (⟪A x, u⟫ - \hat φ(u) - μ₂ d₂(u))`.
/-- Evaluating `smoothedPrimalObjective` recovers the defining sum of `\hat f(x)` and the
supremum of the penalized dual maximand over `Q₂`. -/
@[simp]
theorem smoothedPrimalObjective_apply
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q₂ : Set E₂)
    (hatf : E₁ → ℝ) (hatφ d₂ : E₂ → ℝ) (μ₂ : ℝ) (x : E₁) :
    smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂ x =
      hatf x + sSup (smoothedPrimalObjectiveMaximand A hatφ d₂ μ₂ x '' Q₂) :=
  rfl

/-- The argmax set of the penalized dual maximand at `x`, encoding the admissible choices of the
dual optimizer `u_{μ₂}(x)` as feasible maximizers on `Q₂`. -/
abbrev smoothedPrimalObjectiveArgmax
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q₂ : Set E₂) (hatφ d₂ : E₂ → ℝ) (μ₂ : ℝ) :
    E₁ → Set E₂ :=
  fun x ↦ {u | u ∈ Q₂ ∧ IsMaxOn (smoothedPrimalObjectiveMaximand A hatφ d₂ μ₂ x) Q₂ u}

-- Proof sketch: unfold `smoothedPrimalObjectiveArgmax`; membership is definitionally the
-- statement that `u` belongs to `Q₂` and maximizes the penalized dual maximand on `Q₂`.
/-- A point belongs to `smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ x` exactly when it lies in
the feasible argmax set of `u ↦ ⟪A x, u⟫ - \hat φ(u) - μ₂ d₂(u)` over `Q₂`. -/
@[simp]
theorem mem_smoothedPrimalObjectiveArgmax_iff
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q₂ : Set E₂) (hatφ d₂ : E₂ → ℝ) (μ₂ : ℝ)
    (x : E₁) (u : E₂) :
    u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ x ↔
      u ∈ Q₂ ∧ IsMaxOn (smoothedPrimalObjectiveMaximand A hatφ d₂ μ₂ x) Q₂ u :=
  Iff.rfl

/-- If `u` maximizes the penalized dual maximand at `xhat` on `Q₂`, then the smoothed
primal objective at `xhat` equals the offset `hatf xhat` plus the attained value
`A xhat u - hatφ u - μ₂ * d₂ u`. -/
theorem smoothedPrimalObjective_eq_of_mem_argmax
    (A : E₁ →L[ℝ] StrongDual ℝ E₂)
    {Q₂ : Set E₂} {hatf : E₁ → ℝ} {hatφ d₂ : E₂ → ℝ} {μ₂ : ℝ} {xhat : E₁} {u : E₂}
    (hu : u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ xhat) :
    smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂ xhat =
      hatf xhat + (A xhat u - hatφ u - μ₂ * d₂ u) := by
  have hgreatest :
      IsGreatest
        (smoothedPrimalObjectiveMaximand A hatφ d₂ μ₂ xhat '' Q₂)
        (smoothedPrimalObjectiveMaximand A hatφ d₂ μ₂ xhat u) := by
    rcases (mem_smoothedPrimalObjectiveArgmax_iff A Q₂ hatφ d₂ μ₂ xhat u).mp hu with
      ⟨hu_mem, hu_max⟩
    refine ⟨⟨u, hu_mem, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (isMaxOn_iff.mp hu_max) v hv
  rw [smoothedPrimalObjective_apply]
  exact congrArg (hatf xhat + ·) hgreatest.csSup_eq

/-- At a feasible maximizer of the penalized dual maximand, the zero-offset
smoothed objective equals the attained maximand value. -/
theorem smoothedPrimalObjectiveArgmax.value_eq
    {A : E₁ →L[ℝ] StrongDual ℝ E₂} {Q : Set E₂} {phiHat d2 : E₂ → ℝ} {μ : ℝ}
    {x : E₁} {u : E₂}
    (hu : u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x) :
    smoothedPrimalObjective A Q 0 phiHat d2 μ x =
      smoothedPrimalObjectiveMaximand A phiHat d2 μ x u := by
  simpa only [Pi.zero_apply, zero_add, smoothedPrimalObjectiveMaximand] using
    smoothedPrimalObjective_eq_of_mem_argmax A (hatf := 0) hu

/-- If the penalized dual maximand has a unique feasible maximizer at every point,
then at each `x` there is a unique feasible maximizer realizing the smoothed objective value. -/
theorem smoothedObjective_existsUnique_attained
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q : Set E₂) (phiHat d2 : E₂ → ℝ) (μ : ℝ)
    (hargmax_unique : ∀ x, ∃! u, u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x)
    (x : E₁) :
    ∃! u,
      u ∈ smoothedPrimalObjectiveArgmax A Q phiHat d2 μ x ∧
        smoothedPrimalObjective A Q 0 phiHat d2 μ x =
          smoothedPrimalObjectiveMaximand A phiHat d2 μ x u := by
  -- Choose the unique canonical argmax point at `x`.
  rcases hargmax_unique x with ⟨u, hu, hu_unique⟩
  refine ⟨u, ⟨hu, smoothedPrimalObjectiveArgmax.value_eq hu⟩, ?_⟩
  intro v hv
  -- Uniqueness is inherited directly from the source-facing unique-maximizer hypothesis.
  exact hu_unique v hv.1

/-- For fixed `u`, the penalized dual maximand is affine in `x` and hence convex
on the whole primal space. -/
lemma smoothedPrimalObjectiveMaximand_convexOn
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (phiHat d2 : E₂ → ℝ) (μ : ℝ) (u : E₂) :
    ConvexOn ℝ Set.univ (fun x : E₁ ↦ smoothedPrimalObjectiveMaximand A phiHat d2 μ x u) := by
  have hlinear : ConvexOn ℝ Set.univ (fun x : E₁ ↦ A x u) :=
    (A.flip u).toLinearMap.convexOn convex_univ
  have hslice :
      (fun x : E₁ ↦ smoothedPrimalObjectiveMaximand A phiHat d2 μ x u) =
        (fun x ↦ A x u) + (fun _ ↦ -phiHat u - μ * d2 u) := by
    funext x
    change A x u - phiHat u - μ * d2 u = A x u + (-phiHat u - μ * d2 u)
    ring
  rw [hslice]
  exact hlinear.add_const (-phiHat u - μ * d2 u)

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The single-space smoothed primal objective with zero primal offset and linear-plus-quadratic
dual penalty `u ↦ b u + B u u`. The same operator `B` supplies the coupling `B x u` and
the quadratic term `B u u`, and the regularized supremum ranges over `Q`. -/
abbrev primalFormSmoothedObjective
    (B : E →L[ℝ] StrongDual ℝ E) (Q : Set E) (b : StrongDual ℝ E) (d : E → ℝ) (μ : ℝ) :
    E → ℝ :=
  smoothedPrimalObjective B Q 0 (fun u ↦ b u + B u u) d μ

/-- The smoothed objective at `x` is the supremum over `Q` of the coupling `B x u`
minus the grouped dual penalty `b u + B u u` and the regularization term `μ * d u`. -/
@[simp] theorem primalFormSmoothedObjective_def
    (B : E →L[ℝ] StrongDual ℝ E) (Q : Set E) (b : StrongDual ℝ E) (d : E → ℝ) (μ : ℝ) (x : E) :
    primalFormSmoothedObjective B Q b d μ x =
      sSup ((fun u : E ↦ B x u - (b u + B u u) - μ * d u) '' Q) := by
  simpa [primalFormSmoothedObjective, smoothedPrimalObjectiveMaximand] using
    smoothedPrimalObjective_apply B Q (0 : E → ℝ) (fun u : E ↦ b u + B u u) d μ x

/-- The smoothed objective at `x` is the supremum over `Q` of
`B x u - μ * d u - b u - B u u`. This supremum equals the maximum when
a feasible maximizer exists. -/
theorem primalFormSmoothedObjective_apply
    (B : E →L[ℝ] StrongDual ℝ E) (Q : Set E) (b : StrongDual ℝ E) (d : E → ℝ) (μ : ℝ) (x : E) :
    primalFormSmoothedObjective B Q b d μ x =
      sSup ((fun u : E ↦ B x u - μ * d u - b u - B u u) '' Q) := by
  have hmaximand :
      (fun u : E ↦ B x u - (b u + B u u) - μ * d u) =
        fun u : E ↦ B x u - μ * d u - b u - B u u := by
    funext u
    ring_nf
  rw [primalFormSmoothedObjective_def, hmaximand]

end

end

/-- The zero-offset smoothed maximum at `x` is the supremum over `Q2` of the coupling
`A x u` minus the penalty `phihat u` and the regularization term `μ * d2 u`. -/
noncomputable def SmoothedMaxFunction {E1 E2 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    (Q2 : Set E2) (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ) (μ : ℝ) :
    E1 → ℝ :=
  fun x => sSup ((fun u => A x u - phihat u - μ * d2 u) '' Q2)

/-- A maximizer attains the smoothed max-function and yields a bounded-above image set. -/
lemma smoothedMaxFunction_eq_of_isSmoothedMaximizer {E1 E2 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [NormedAddCommGroup E2] [NormedSpace ℝ E2] (Q2 : Set E2)
    (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (phihat d2 : E2 → ℝ) (μ : ℝ) (x : E1) (u : E2)
    (hU : u ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x) :
    SmoothedMaxFunction Q2 A phihat d2 μ x = A x u - phihat u - μ * d2 u ∧
      BddAbove ((fun u => A x u - phihat u - μ * d2 u) '' Q2) := by
  have hGreatest : IsGreatest ((fun v => A x v - phihat v - μ * d2 v) '' Q2)
      (A x u - phihat u - μ * d2 u) := by
    refine ⟨⟨u, hU.1, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (isMaxOn_iff.mp hU.2) v hv
  exact ⟨by
    simpa only [smoothedPrimalObjective_apply, Pi.zero_apply, zero_add,
      smoothedPrimalObjectiveMaximand, SmoothedMaxFunction] using
      smoothedPrimalObjectiveArgmax.value_eq hU, hGreatest.bddAbove⟩
