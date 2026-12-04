module

public import ReasLib.Optimization.Algorithms.GradientDescent.TotalVariation
public import ReasLib.Optimization.Algorithms.LaggedDiffusivity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

/-!
# Newton iteration for discrete total variation

A Newton run for total-variation regularization combines the least-squares
residual gradient with the discrete penalty gradient. The full Hessian
adds the scaled penalty Hessian to the forward operator's Gram matrix.
The difference from the lagged-diffusivity Hessian is the scaled
derivative correction for the diffusion matrix.

The run conditions record the inverse-Hessian action on the negative
gradient, exact line-search comparisons over positive trial steps, and
the resulting iterate update.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 8.
-/

public section

open scoped Matrix

universe u v

namespace TVNewton

/-- At index `v`, the assigned gradient equals the residual-plus-penalty gradient and
the assigned penalty Hessian equals `L (f v) + L' (f v) (f v)`. -/
structure GradientAndPenaltyHessianStep {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (K : Matrix κ ι ℝ) (d : κ → ℝ) (α : ℝ)
    (L : (ι → ℝ) → Matrix ι ι ℝ)
    (L' : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ)
    (f g : ℕ → ι → ℝ) (HJ : ℕ → Matrix ι ι ℝ) (v : ℕ) : Prop where
  gradient_eq :
    g v = TVSteepestDescent.gradientAt K d L α (f v)
  penaltyHessian_eq : HJ v = L (f v) + L' (f v) (f v)

/-- Constructs the pointwise gradient and penalty-Hessian condition from the
gradient and penalty matrix equalities at index `v`. -/
def GradientAndPenaltyHessianStep.ofEq {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (K : Matrix κ ι ℝ) (d : κ → ℝ) (α : ℝ)
    (L : (ι → ℝ) → Matrix ι ι ℝ)
    (L' : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ)
    (f g : ℕ → ι → ℝ) (HJ : ℕ → Matrix ι ι ℝ) (v : ℕ)
    (h_gradient : g v = TVSteepestDescent.gradientAt K d L α (f v))
    (h_penaltyHessian : HJ v = L (f v) + L' (f v) (f v)) :
    GradientAndPenaltyHessianStep K d α L L' f g HJ v :=
  { gradient_eq := h_gradient, penaltyHessian_eq := h_penaltyHessian }

/-- At every iterate, the gradient is `Kᵀ (K f_v - d) + α • L(f_v) f_v` and the
penalty Hessian is `L(f_v) + L' (f_v) (f_v)`. -/
abbrev HasGradientAndPenaltyHessian {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (K : Matrix κ ι ℝ) (d : κ → ℝ) (α : ℝ)
    (L : (ι → ℝ) → Matrix ι ι ℝ)
    (L' : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ)
    (f g : ℕ → ι → ℝ) (HJ : ℕ → Matrix ι ι ℝ) : Prop :=
  ∀ v : ℕ, GradientAndPenaltyHessianStep K d α L L' f g HJ v

/-- The displayed penalty-Hessian assignment `H_J := L(f_v) + L' (f_v) (f_v)`.
-/
abbrev HasPenaltyHessianFormula {ι : Type u}
    (L : (ι → ℝ) → Matrix ι ι ℝ)
    (L' : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ)
    (f : ℕ → ι → ℝ) (HJ : ℕ → Matrix ι ι ℝ) : Prop :=
  ∀ v : ℕ, HJ v = L (f v) + L' (f v) (f v)

/-- Extracts the displayed penalty-Hessian equality from
`TVNewton.HasPenaltyHessianFormula`. -/
theorem HasPenaltyHessianFormula.eq {ι : Type u}
    {L : (ι → ℝ) → Matrix ι ι ℝ}
    {L' : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ}
    {f : ℕ → ι → ℝ} {HJ : ℕ → Matrix ι ι ℝ}
    (h : HasPenaltyHessianFormula L L' f HJ) (v : ℕ) :
    HJ v = L (f v) + L' (f v) (f v) :=
  h v

/-- The independent gradient and penalty-Hessian assignments imply the paired
condition at every iterate. -/
theorem HasGradientAndPenaltyHessian.ofClauses {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {d : κ → ℝ} {α : ℝ}
    {L : (ι → ℝ) → Matrix ι ι ℝ}
    {L' : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ}
    {f g : ℕ → ι → ℝ} {HJ : ℕ → Matrix ι ι ℝ}
    (h_gradient : TVSteepestDescent.HasGradientFormula K d L α f g)
    (h_penaltyHessian : HasPenaltyHessianFormula L L' f HJ) :
    HasGradientAndPenaltyHessian K d α L L' f g HJ := by
  intro v
  -- The iterate-wise Newton clause is exactly the pair of displayed formulas.
  refine GradientAndPenaltyHessianStep.ofEq K d α L L' f g HJ v ?_ ?_
  · -- Reuse the steepest-descent gradient owner for the gradient component.
    exact TVSteepestDescent.HasGradientFormula.eq h_gradient v
  · -- Reuse the standalone penalty-Hessian owner for the Hessian component.
    exact HasPenaltyHessianFormula.eq h_penaltyHessian v

/-- The paired gradient and penalty-Hessian condition holds exactly when both
assignments hold independently at every iterate. -/
theorem hasGradientAndPenaltyHessian_iff {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {d : κ → ℝ} {α : ℝ}
    {L : (ι → ℝ) → Matrix ι ι ℝ}
    {L' : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ}
    {f g : ℕ → ι → ℝ} {HJ : ℕ → Matrix ι ι ℝ} :
    HasGradientAndPenaltyHessian K d α L L' f g HJ ↔
      TVSteepestDescent.HasGradientFormula K d L α f g ∧
        HasPenaltyHessianFormula L L' f HJ := by
  constructor
  · -- Split the paired clause into the two reusable clause owners.
    intro h
    exact ⟨
      (fun v ↦ (h v).gradient_eq),
      (fun v ↦ (h v).penaltyHessian_eq)
    ⟩
  · -- Reassemble the paired clause from the already separated owners.
    rintro ⟨h_gradient, h_penaltyHessian⟩
    exact HasGradientAndPenaltyHessian.ofClauses h_gradient h_penaltyHessian

/-- Extracts the displayed gradient equality from
`TVNewton.HasGradientAndPenaltyHessian`. -/
theorem HasGradientAndPenaltyHessian.gradientAt_eq {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {d : κ → ℝ} {α : ℝ}
    {L : (ι → ℝ) → Matrix ι ι ℝ}
    {L' : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ}
    {f g : ℕ → ι → ℝ} {HJ : ℕ → Matrix ι ι ℝ}
    (h : HasGradientAndPenaltyHessian K d α L L' f g HJ) (v : ℕ) :
    g v = TVSteepestDescent.gradientAt K d L α (f v) :=
  (h v).gradient_eq

/-- The paired gradient and penalty-Hessian condition implies the gradient
assignment at every iterate. -/
theorem HasGradientAndPenaltyHessian.hasGradientFormula {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {d : κ → ℝ} {α : ℝ}
    {L : (ι → ℝ) → Matrix ι ι ℝ}
    {L' : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ}
    {f g : ℕ → ι → ℝ} {HJ : ℕ → Matrix ι ι ℝ}
    (h : HasGradientAndPenaltyHessian K d α L L' f g HJ) :
    TVSteepestDescent.HasGradientFormula K d L α f g :=
  fun v ↦ HasGradientAndPenaltyHessian.gradientAt_eq h v

/-- The paired condition gives the gradient at `v` as the sum of the transposed
residual term and the scaled penalty term. -/
theorem HasGradientAndPenaltyHessian.gradient_eq {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {d : κ → ℝ} {α : ℝ}
    {L : (ι → ℝ) → Matrix ι ι ℝ}
    {L' : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ}
    {f g : ℕ → ι → ℝ} {HJ : ℕ → Matrix ι ι ℝ}
    (h : HasGradientAndPenaltyHessian K d α L L' f g HJ) (v : ℕ) :
    g v =
      Matrix.mulVec Kᵀ (Matrix.mulVec K (f v) - d) +
        α • Matrix.mulVec (L (f v)) (f v) :=
  TVSteepestDescent.HasGradientFormula.eq_expanded
    (HasGradientAndPenaltyHessian.hasGradientFormula h) v

/-- Extracts the displayed penalty-Hessian equality from
`TVNewton.HasGradientAndPenaltyHessian`. -/
theorem HasGradientAndPenaltyHessian.penaltyHessian_eq {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {d : κ → ℝ} {α : ℝ}
    {L : (ι → ℝ) → Matrix ι ι ℝ}
    {L' : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ}
    {f g : ℕ → ι → ℝ} {HJ : ℕ → Matrix ι ι ℝ}
    (h : HasGradientAndPenaltyHessian K d α L L' f g HJ) (v : ℕ) :
    HJ v = L (f v) + L' (f v) (f v) :=
  (h v).penaltyHessian_eq

/-- The paired gradient and penalty-Hessian condition implies the penalty-Hessian
assignment at every iterate. -/
theorem HasGradientAndPenaltyHessian.hasPenaltyHessianFormula
    {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {d : κ → ℝ} {α : ℝ}
    {L : (ι → ℝ) → Matrix ι ι ℝ}
    {L' : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ}
    {f g : ℕ → ι → ℝ} {HJ : ℕ → Matrix ι ι ℝ}
    (h : HasGradientAndPenaltyHessian K d α L L' f g HJ) :
    HasPenaltyHessianFormula L L' f HJ :=
  fun v ↦ HasGradientAndPenaltyHessian.penaltyHessian_eq h v

/-- At index `v`, the total Hessian is the Gram matrix plus the scaled penalty
Hessian, and the direction is the negative action of its totalized inverse
on the gradient. -/
structure HessianAndNewtonStep {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (K : Matrix κ ι ℝ) (α : ℝ) (g s : ℕ → ι → ℝ)
    (HJ H : ℕ → Matrix ι ι ℝ) (v : ℕ) : Prop where
  hessian_eq : H v = Kᵀ * K + α • HJ v
  newtonStep_eq : s v = -Matrix.mulVec ((H v)⁻¹) (g v)

/-- Constructs the pointwise Hessian and direction condition from the assembly
and signed inverse-action equalities at index `v`. -/
def HessianAndNewtonStep.ofEq {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (K : Matrix κ ι ℝ) (α : ℝ) (g s : ℕ → ι → ℝ)
    (HJ H : ℕ → Matrix ι ι ℝ) (v : ℕ)
    (h_hessian : H v = Kᵀ * K + α • HJ v)
    (h_newtonStep : s v = -Matrix.mulVec ((H v)⁻¹) (g v)) :
    HessianAndNewtonStep K α g s HJ H v :=
  { hessian_eq := h_hessian, newtonStep_eq := h_newtonStep }

/-- At every iterate, the total Hessian and direction satisfy
`H := Kᵀ K + α • H_J` and `s_v := -H⁻¹ g_v`, using the totalized matrix inverse. -/
abbrev HasHessianAndNewtonStep {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (K : Matrix κ ι ℝ) (α : ℝ) (g s : ℕ → ι → ℝ)
    (HJ H : ℕ → Matrix ι ι ℝ) : Prop :=
  ∀ v : ℕ, HessianAndNewtonStep K α g s HJ H v

/-- At every iterate, the Newton direction `s_v := -H⁻¹ g_v` uses the totalized
inverse of the Hessian at that iterate. -/
abbrev HasNewtonStepFormula {ι : Type u}
    [Fintype ι] [DecidableEq ι]
    (g s : ℕ → ι → ℝ) (H : ℕ → Matrix ι ι ℝ) : Prop :=
  ∀ v : ℕ, s v = -Matrix.mulVec ((H v)⁻¹) (g v)

/-- Extracts the displayed Newton-step equality from
`TVNewton.HasNewtonStepFormula`. -/
theorem HasNewtonStepFormula.eq {ι : Type u}
    [Fintype ι] [DecidableEq ι]
    {g s : ℕ → ι → ℝ} {H : ℕ → Matrix ι ι ℝ}
    (h : HasNewtonStepFormula g s H) (v : ℕ) :
    s v = -Matrix.mulVec ((H v)⁻¹) (g v) :=
  h v

/-- Extracts the displayed total-Hessian equality from
`TVNewton.HasHessianAndNewtonStep`. -/
theorem HasHessianAndNewtonStep.hessian_eq {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {α : ℝ} {g s : ℕ → ι → ℝ}
    {HJ H : ℕ → Matrix ι ι ℝ}
    (h : HasHessianAndNewtonStep K α g s HJ H) (v : ℕ) :
    H v = Kᵀ * K + α • HJ v :=
  (h v).hessian_eq

/-- The paired Hessian and direction condition implies the Gram-plus-scaled-penalty
assembly formula at every iterate. -/
theorem HasHessianAndNewtonStep.hasHessianFormula {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {α : ℝ} {g s : ℕ → ι → ℝ}
    {HJ H : ℕ → Matrix ι ι ℝ}
    (h : HasHessianAndNewtonStep K α g s HJ H) :
    LaggedDiffusivity.HasApproximateHessianFormula K α HJ H :=
  fun v ↦ HasHessianAndNewtonStep.hessian_eq h v

/-- At each iterate, the true Newton Hessian equals the lagged-diffusivity
approximate Hessian plus `α • L' (f v) (f v)`. The exact and approximate
assemblies use the same Gram matrix, with the penalty Hessian
`L (f v) + L' (f v) (f v)` in the exact assembly and the assigned diffusion
matrix `L (f v)` in the approximate assembly. -/
theorem trueHessian_eq_approximate_add_correction
    {κ : Type u} {ι : Type v}
    [Fintype κ]
    [DecidableEq κ]
    [Fintype ι]
    [DecidableEq ι]
    (K : Matrix κ ι ℝ)
    (α : ℝ)
    (L : (ι → ℝ) → Matrix ι ι ℝ)
    (L' : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ)
    (f : ℕ → ι → ℝ)
    (Lv HJ HApprox HTrue : ℕ → Matrix ι ι ℝ)
    (h_diffusion : LaggedDiffusivity.HasDiffusionAssignment L f Lv)
    (h_approximate : LaggedDiffusivity.HasApproximateHessianFormula K α Lv HApprox)
    (h_penaltyHessian : TVNewton.HasPenaltyHessianFormula L L' f HJ)
    (h_true : LaggedDiffusivity.HasApproximateHessianFormula K α HJ HTrue)
    (v : ℕ) :
    HTrue v = HApprox v + α • L' (f v) (f v) := by
  rw [LaggedDiffusivity.HasApproximateHessianFormula.eq h_true v,
    TVNewton.HasPenaltyHessianFormula.eq h_penaltyHessian v,
    LaggedDiffusivity.HasApproximateHessianFormula.eq h_approximate v,
    LaggedDiffusivity.HasDiffusionAssignment.eq h_diffusion v]
  simp [smul_add, add_assoc]

/-- Extracts the displayed Newton-step equality from
`TVNewton.HasHessianAndNewtonStep`. -/
theorem HasHessianAndNewtonStep.newtonStep_eq {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {α : ℝ} {g s : ℕ → ι → ℝ}
    {HJ H : ℕ → Matrix ι ι ℝ}
    (h : HasHessianAndNewtonStep K α g s HJ H) (v : ℕ) :
    s v = -Matrix.mulVec ((H v)⁻¹) (g v) :=
  (h v).newtonStep_eq

/-- The paired Hessian and direction condition implies the signed inverse-action
formula at every iterate. -/
theorem HasHessianAndNewtonStep.hasNewtonStepFormula {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {α : ℝ} {g s : ℕ → ι → ℝ}
    {HJ H : ℕ → Matrix ι ι ℝ}
    (h : HasHessianAndNewtonStep K α g s HJ H) :
    HasNewtonStepFormula g s H :=
  fun v ↦ HasHessianAndNewtonStep.newtonStep_eq h v

/-- The independent total-Hessian and Newton direction assignments imply the paired
condition at every iterate. -/
theorem HasHessianAndNewtonStep.ofClauses {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {α : ℝ} {g s : ℕ → ι → ℝ}
    {HJ H : ℕ → Matrix ι ι ℝ}
    (h_hessian : LaggedDiffusivity.HasApproximateHessianFormula K α HJ H)
    (h_newtonStep : HasNewtonStepFormula g s H) :
    HasHessianAndNewtonStep K α g s HJ H := by
  intro v
  -- The iterate-wise Newton clause packages the Hessian and step formulas together.
  refine HessianAndNewtonStep.ofEq K α g s HJ H v ?_ ?_
  · -- The first component is the displayed total-Hessian identity.
    exact LaggedDiffusivity.HasApproximateHessianFormula.eq h_hessian v
  · -- The second component is the displayed Newton-step identity.
    exact HasNewtonStepFormula.eq h_newtonStep v

/-- The paired Hessian and direction condition holds exactly when the assembly
and signed inverse-action formulas hold independently at every iterate. -/
theorem hasHessianAndNewtonStep_iff {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {K : Matrix κ ι ℝ} {α : ℝ} {g s : ℕ → ι → ℝ}
    {HJ H : ℕ → Matrix ι ι ℝ} :
    HasHessianAndNewtonStep K α g s HJ H ↔
      LaggedDiffusivity.HasApproximateHessianFormula K α HJ H ∧ HasNewtonStepFormula g s H := by
  constructor
  · -- Split the packaged iterate clause into its two reusable projections.
    intro h
    exact ⟨
      HasHessianAndNewtonStep.hasHessianFormula h,
      HasHessianAndNewtonStep.hasNewtonStepFormula h
    ⟩
  · -- Repackage the separate formulas into the paired iterate clause.
    rintro ⟨h_hessian, h_newtonStep⟩
    exact HasHessianAndNewtonStep.ofClauses h_hessian h_newtonStep

/-- At index `v`, the objective at the supplied step along `s v` is at most its
value at every strictly positive trial step, and the next iterate is obtained
by adding the scaled direction. -/
structure LineSearchAndIterateUpdateStep {ι : Type u}
    (T : (ι → ℝ) → ℝ) (f s : ℕ → ι → ℝ) (τ : ℕ → ℝ) (v : ℕ) : Prop where
  lineSearch :
    IsMinOn (LineSearch.profile T (f v) (s v)) (Set.Ioi (0 : ℝ)) (τ v)
  iterate_eq : f (v + 1) = f v + τ v • s v

/-- Constructs the pointwise line-search and update condition from the comparison
over positive trial steps and the successor equality at index `v`. -/
def LineSearchAndIterateUpdateStep.ofClauses {ι : Type u}
    (T : (ι → ℝ) → ℝ) (f s : ℕ → ι → ℝ) (τ : ℕ → ℝ) (v : ℕ)
    (h_lineSearch :
      IsMinOn (LineSearch.profile T (f v) (s v)) (Set.Ioi (0 : ℝ)) (τ v))
    (h_iterate : f (v + 1) = f v + τ v • s v) :
    LineSearchAndIterateUpdateStep T f s τ v :=
  { lineSearch := h_lineSearch, iterate_eq := h_iterate }

/-- At every iterate, the line profile `τ ↦ T (f_v + τ • s_v)` at the supplied
step is at most its value at every strictly positive trial step, and
`f_(v + 1) = f_v + τ_v • s_v`. -/
abbrev HasLineSearchAndIterateUpdate {ι : Type u}
    (T : (ι → ℝ) → ℝ) (f s : ℕ → ι → ℝ) (τ : ℕ → ℝ) : Prop :=
  ∀ v : ℕ, LineSearchAndIterateUpdateStep T f s τ v

/-- At index `v`, the line profile at `τ v` is at most its value at every
strictly positive trial step along `s v`. -/
theorem HasLineSearchAndIterateUpdate.lineSearch {ι : Type u}
    {T : (ι → ℝ) → ℝ} {f s : ℕ → ι → ℝ} {τ : ℕ → ℝ}
    (h : HasLineSearchAndIterateUpdate T f s τ) (v : ℕ) :
    IsMinOn (LineSearch.profile T (f v) (s v)) (Set.Ioi (0 : ℝ)) (τ v) :=
  (h v).lineSearch

/-- Extracts the iterate-update clause from
`TVNewton.HasLineSearchAndIterateUpdate`. -/
theorem HasLineSearchAndIterateUpdate.iterate_eq {ι : Type u}
    {T : (ι → ℝ) → ℝ} {f s : ℕ → ι → ℝ} {τ : ℕ → ℝ}
    (h : HasLineSearchAndIterateUpdate T f s τ) (v : ℕ) :
    f (v + 1) = f v + τ v • s v :=
  (h v).iterate_eq

/-- The line-profile comparison over positive trial steps and the successor
equality imply the paired line-search and update condition at every iterate. -/
theorem HasLineSearchAndIterateUpdate.ofClauses {ι : Type u}
    {T : (ι → ℝ) → ℝ} {f s : ℕ → ι → ℝ} {τ : ℕ → ℝ}
    (h_lineSearch :
      ∀ v : ℕ,
        IsMinOn (LineSearch.profile T (f v) (s v)) (Set.Ioi (0 : ℝ)) (τ v))
    (h_iterate : ∀ v : ℕ, f (v + 1) = f v + τ v • s v) :
    HasLineSearchAndIterateUpdate T f s τ := by
  intro v
  -- The closing Newton clause is obtained by pairing the two displayed conditions.
  exact LineSearchAndIterateUpdateStep.ofClauses T f s τ v
    (h_lineSearch v) (h_iterate v)

/-- The paired line-search and update condition is equivalent to the independent
line-profile comparison over positive trial steps and successor equality at
every iterate. -/
theorem hasLineSearchAndIterateUpdate_iff {ι : Type u}
    {T : (ι → ℝ) → ℝ} {f s : ℕ → ι → ℝ} {τ : ℕ → ℝ} :
    HasLineSearchAndIterateUpdate T f s τ ↔
      (∀ v : ℕ,
        IsMinOn (LineSearch.profile T (f v) (s v)) (Set.Ioi (0 : ℝ)) (τ v)) ∧
      (∀ v : ℕ, f (v + 1) = f v + τ v • s v) := by
  constructor
  · -- Project the paired closing clause to the two raw displayed conditions.
    intro h
    exact ⟨
      HasLineSearchAndIterateUpdate.lineSearch h,
      HasLineSearchAndIterateUpdate.iterate_eq h
    ⟩
  · -- Recombine the two displayed conditions into the packaged closing clause.
    rintro ⟨h_lineSearch, h_iterate⟩
    exact HasLineSearchAndIterateUpdate.ofClauses h_lineSearch h_iterate

/-- A Newton run for total variation-penalized least squares starts at `f0`.
At every iterate it satisfies the residual-plus-penalty gradient and penalty
Hessian assignments for `K`, `d`, `α`, `L`, and `L'`, the total Hessian
and signed inverse-action assignments, and the line-search and iterate-update
conditions for `T`. The line profile at the supplied step `τ v` is bounded
above by its value at every strictly positive trial step, with no positivity
requirement on `τ v` itself. -/
abbrev IsRun {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (f0 : ι → ℝ) (K : Matrix κ ι ℝ) (d : κ → ℝ)
    (L : (ι → ℝ) → Matrix ι ι ℝ)
    (L' : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ)
    (α : ℝ) (T : (ι → ℝ) → ℝ)
    (f g s : ℕ → ι → ℝ)
    (HJ H : ℕ → Matrix ι ι ℝ) (τ : ℕ → ℝ) : Prop :=
  TVSteepestDescent.IsInitialized f0 f ∧
    HasGradientAndPenaltyHessian K d α L L' f g HJ ∧
    HasHessianAndNewtonStep K α g s HJ H ∧
    HasLineSearchAndIterateUpdate T f s τ

/-- Initialization at `f0`, the paired gradient and penalty Hessian
assignments, the paired total Hessian and Newton direction assignments, and
the line-profile comparisons and successor equalities together establish a
Newton run. The comparisons range over strictly positive trial steps. -/
theorem IsRun.of_clauses {κ : Type u} {ι : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {f0 : ι → ℝ} {K : Matrix κ ι ℝ} {d : κ → ℝ}
    {L : (ι → ℝ) → Matrix ι ι ℝ}
    {L' : (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ}
    {α : ℝ} {T : (ι → ℝ) → ℝ}
    {f g s : ℕ → ι → ℝ}
    {HJ H : ℕ → Matrix ι ι ℝ} {τ : ℕ → ℝ}
    (h_init : TVSteepestDescent.IsInitialized f0 f)
    (h_gradientHessian : TVNewton.HasGradientAndPenaltyHessian K d α L L' f g HJ)
    (h_hessianStep : TVNewton.HasHessianAndNewtonStep K α g s HJ H)
    (h_lineSearchUpdate : TVNewton.HasLineSearchAndIterateUpdate T f s τ) :
    TVNewton.IsRun f0 K d L L' α T f g s HJ H τ := by
  exact ⟨h_init, h_gradientHessian, h_hessianStep, h_lineSearchUpdate⟩

end TVNewton
