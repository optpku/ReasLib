/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.PrimalUpdate
public import ReasLib.Optimization.Algorithms.ADMM.LinearComposite
public import ReasLib.Optimization.Algorithms.ADMM.SumComposition
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The linear-composite ADMM primal update

The explicit primal update for a continuous linear map `A` solves a
quadratic subproblem using the inverse of `I + A† A`, where `A†` is
the Hilbert-space adjoint. The normal equation cancels the cross term
when the objective is expanded about the computed point. The remaining
difference is the sum of squared distances in the domain and under
`A`, which proves global minimality.

This solve realizes the sum-composition ADMM primal step with the
auxiliary block set to the current primal iterate and its multiplier
set to zero.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

noncomputable section

open scoped InnerProduct
open ContinuousLinearMap

universe u v

section

variable {X : Type u} {ι : Type v}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [Fintype ι]


/-- The explicit continuous linear-composite `x`-update:
`x^(k+1) = (I + Aᵀ A)⁻¹ (Aᵀ (z^k - (1 / ρ) y₁^k) + x^k)`. -/
public def admm_linear_composite_v2_x_update
    (ρ : PosReal) (A : X →L[ℝ] EuclideanSpace ℝ ι) (zk y1k : EuclideanSpace ℝ ι) (xk : X) : X :=
  ((1 + A† ∘L A).inverse) (A.adjoint (zk - (1 / (ρ : ℝ)) • y1k) + xk)

/-- Expanding `admm_linear_composite_v2_x_update` gives the displayed linear-solve formula for
The linear-composite ADMM scheme. -/
@[simp] public theorem admm_linear_composite_v2_x_update_eq
    (ρ : PosReal) (A : X →L[ℝ] EuclideanSpace ℝ ι) (zk y1k : EuclideanSpace ℝ ι) (xk : X) :
    admm_linear_composite_v2_x_update ρ A zk y1k xk =
      ((1 + A† ∘L A).inverse) (A.adjoint (zk - (1 / (ρ : ℝ)) • y1k) + xk) := by
  unfold admm_linear_composite_v2_x_update
  rfl

/-- The resolvent the normal operator `1 + A† ∘L A` is invertible, so the explicit
`x`-update resolvent is well-defined. -/
public lemma admmLinearCompositeV2_xResolvent_isInvertible
    (A : X →L[ℝ] EuclideanSpace ℝ ι) :
    (1 + A† ∘L A).IsInvertible := by
  -- The positive Gram shift gives the resolvent operator a bounded inverse.
  simpa [one_smul, add_comm] using
    (gram_shift_isInvertible_of_pos (A := A.adjoint) 1 zero_lt_one)

/-- The resolvent the explicit resolvent point satisfies the normal equation
`u - xk + A† (A u - c) = 0`. -/
public lemma admmLinearCompositeV2_xUpdate_normalEquationZero
    (A : X →L[ℝ] EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι) (xk u : X)
    (hu : u = ((1 + A† ∘L A).inverse) (A.adjoint c + xk)) :
    u - xk + A.adjoint (A u - c) = 0 := by
  have hInv : (1 + A† ∘L A).IsInvertible :=
    admmLinearCompositeV2_xResolvent_isInvertible (A := A)
  -- Apply the inverse once, then rewrite the result into the cancellation-friendly form.
  have hu_apply :
      (1 + A† ∘L A) u = A.adjoint c + xk := by
    rw [hu]
    exact hInv.self_apply_inverse (A.adjoint c + xk)
  have hu' :
      u + A.adjoint (A u) = A.adjoint c + xk := by
    simpa [add_apply, ContinuousLinearMap.comp_apply] using hu_apply
  calc
    u - xk + A.adjoint (A u - c)
        = u - xk + (A.adjoint (A u) - A.adjoint c) := by
            rw [map_sub]
    _ = (u + A.adjoint (A u)) - (A.adjoint c + xk) := by
            module
    _ = 0 := by
            exact sub_eq_zero.mpr hu'

/-- The resolvent centering the repaired quadratic `x`-objective at the explicit
resolvent point leaves only nonnegative quadratic error terms. -/
public lemma admmLinearCompositeV2_xUpdate_crossTermZero
    (A : X →L[ℝ] EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι) (xk u : X)
    (hu : u = ((1 + A† ∘L A).inverse) (A.adjoint c + xk))
    (δ : X) :
    inner ℝ (u - xk) δ + inner ℝ (A u - c) (A δ) = 0 := by
  -- Pair the normal equation with `δ` so the mixed term becomes a single inner-product identity.
  have hinner :
      inner ℝ (u - xk) δ + inner ℝ (A.adjoint (A u - c)) δ = 0 := by
    simpa [inner_add_left] using
      congrArg (fun w : X ↦ inner ℝ w δ)
        (admmLinearCompositeV2_xUpdate_normalEquationZero
          (A := A) (c := c) (xk := xk) (u := u) hu)
  -- Rewrite the adjoint term back to the residual form used in the quadratic expansion.
  calc
    inner ℝ (u - xk) δ + inner ℝ (A u - c) (A δ)
        = inner ℝ (u - xk) δ + inner ℝ (A.adjoint (A u - c)) δ := by
            rw [← A.adjoint_inner_left δ (A u - c)]
    _ = 0 := hinner

section

omit [CompleteSpace X]

/-- The resolvent centering the repaired quadratic `x`-objective at the explicit
resolvent point leaves only nonnegative quadratic error terms. -/
public lemma admmLinearCompositeV2_xUpdate_remainderNormalForm
    (A : X →L[ℝ] EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι) (x u : X) :
    (A x - c) - (A u - c) = A (x - u) := by
  -- Route correction: normalize the residual difference directly before the quadratic expansion
  -- so the final arithmetic step does not have to guess the right operator normal form.
  calc
    (A x - c) - (A u - c) = A x - A u := by
      module
    _ = A (x - u) := by
      rw [map_sub]

end

/-- The resolvent centering the repaired quadratic `x`-objective at the explicit
resolvent point leaves only nonnegative quadratic error terms. -/
public lemma admmLinearCompositeV2_xUpdate_objective_center_add_error
    (A : X →L[ℝ] EuclideanSpace ℝ ι) (c : EuclideanSpace ℝ ι) (xk u x : X)
    (hu : u = ((1 + A† ∘L A).inverse) (A.adjoint c + xk)) :
    ((1 / 2 : ℝ) * ‖x - xk‖ ^ (2 : ℕ) +
        (1 / 2 : ℝ) * ‖A x - c‖ ^ (2 : ℕ)) =
      ((1 / 2 : ℝ) * ‖u - xk‖ ^ (2 : ℕ) +
          (1 / 2 : ℝ) * ‖A u - c‖ ^ (2 : ℕ)) +
        ((1 / 2 : ℝ) * ‖x - u‖ ^ (2 : ℕ) +
          (1 / 2 : ℝ) * ‖A (x - u)‖ ^ (2 : ℕ)) := by
  let δ : X := x - u
  have hx : x = u + δ := by
    -- Recenter `x` at the explicit resolvent point plus the displacement `δ`.
    dsimp [δ]
    calc
      x = x - u + u := by
        exact (sub_add_cancel x u).symm
      _ = u + (x - u) := by
        module
  have hxShift : x - xk = (u - xk) + δ := by
    -- Rewrite the primal displacement into the centered point plus the error term.
    calc
      x - xk = (u + δ) - xk := by
        rw [hx]
      _ = (u - xk) + δ := by
        module
  have hResidualDiff : (A x - c) - (A u - c) = A δ := by
    -- Use the directed residual bridge instead of broad normalization on the operator term.
    dsimp [δ]
    exact
      admmLinearCompositeV2_xUpdate_remainderNormalForm (A := A) (c := c) (x := x) (u := u)
  have hResidualShift : A x - c = (A u - c) + A δ := by
    -- Express the residual at `x` as the centered residual plus the transported displacement.
    calc
      A x - c = (A u - c) + ((A x - c) - (A u - c)) := by
        module
      _ = (A u - c) + A δ := by
        rw [hResidualDiff]
  have hcross :
      inner ℝ (u - xk) δ + inner ℝ (A u - c) (A δ) = 0 := by
    -- The normal equation kills the mixed term in the completed-square expansion.
    exact
      admmLinearCompositeV2_xUpdate_crossTermZero
        (A := A) (c := c) (xk := xk) (u := u) hu δ
  have hexpanded :
      ((1 / 2 : ℝ) * ‖(u - xk) + δ‖ ^ (2 : ℕ) +
          (1 / 2 : ℝ) * ‖(A u - c) + A δ‖ ^ (2 : ℕ)) =
        ((1 / 2 : ℝ) * ‖u - xk‖ ^ (2 : ℕ) +
            (1 / 2 : ℝ) * ‖A u - c‖ ^ (2 : ℕ)) +
          ((1 / 2 : ℝ) * ‖δ‖ ^ (2 : ℕ) +
            (1 / 2 : ℝ) * ‖A δ‖ ^ (2 : ℕ)) := by
    -- Expand both squared norms and cancel the mixed term with the normal equation.
    rw [norm_add_sq_real, norm_add_sq_real]
    nlinarith [hcross]
  calc
    ((1 / 2 : ℝ) * ‖x - xk‖ ^ (2 : ℕ) +
        (1 / 2 : ℝ) * ‖A x - c‖ ^ (2 : ℕ)) =
      ((1 / 2 : ℝ) * ‖(u - xk) + δ‖ ^ (2 : ℕ) +
          (1 / 2 : ℝ) * ‖(A u - c) + A δ‖ ^ (2 : ℕ)) := by
            rw [hxShift, hResidualShift]
    _ =
      ((1 / 2 : ℝ) * ‖u - xk‖ ^ (2 : ℕ) +
          (1 / 2 : ℝ) * ‖A u - c‖ ^ (2 : ℕ)) +
        ((1 / 2 : ℝ) * ‖δ‖ ^ (2 : ℕ) +
          (1 / 2 : ℝ) * ‖A δ‖ ^ (2 : ℕ)) := hexpanded
    _ =
      ((1 / 2 : ℝ) * ‖u - xk‖ ^ (2 : ℕ) +
          (1 / 2 : ℝ) * ‖A u - c‖ ^ (2 : ℕ)) +
        ((1 / 2 : ℝ) * ‖x - u‖ ^ (2 : ℕ) +
          (1 / 2 : ℝ) * ‖A (x - u)‖ ^ (2 : ℕ)) := by
            simp [δ]

/-- The resolvent the explicit resolvent point globally minimizes the quadratic
`x`-subproblem from the specialized ADMM update. -/
public lemma admmLinearCompositeV2_xUpdate_isMinOnCore
    (ρ : PosReal) (A : X →L[ℝ] EuclideanSpace ℝ ι) (zk y1k : EuclideanSpace ℝ ι) (xk : X) :
    IsMinOn
      (fun x : X ↦
        ((((1 / 2 : ℝ) * ‖x - xk‖ ^ (2 : ℕ) : ℝ) : EReal)) +
          ((((1 / 2 : ℝ) * ‖A x - zk + (1 / (ρ : ℝ)) • y1k‖ ^ (2 : ℕ) : ℝ) : EReal)))
      Set.univ
      (admm_linear_composite_v2_x_update ρ A zk y1k xk) := by
  let c : EuclideanSpace ℝ ι := zk - (1 / (ρ : ℝ)) • y1k
  let u : X := admm_linear_composite_v2_x_update ρ A zk y1k xk
  have hu : u = ((1 + A† ∘L A).inverse) (A.adjoint c + xk) := by
    simp [u, c]
  rw [isMinOn_univ_iff]
  intro x
  rw [← EReal.coe_add, ← EReal.coe_add]
  have hcenter :=
    admmLinearCompositeV2_xUpdate_objective_center_add_error
      (A := A) (c := c) (xk := xk) (u := u) (x := x) hu
  have hnonneg :
      0 ≤
        (1 / 2 : ℝ) * ‖x - u‖ ^ (2 : ℕ) +
          (1 / 2 : ℝ) * ‖A (x - u)‖ ^ (2 : ℕ) := by
    have hquad₁ : 0 ≤ (1 / 2 : ℝ) * ‖x - u‖ ^ (2 : ℕ) := by
      positivity
    have hquad₂ : 0 ≤ (1 / 2 : ℝ) * ‖A (x - u)‖ ^ (2 : ℕ) := by
      positivity
    linarith
  -- Stay in the real-valued quadratic spelling until the final coercion to `EReal`.
  have hxResidual : A x - c = A x - zk + (1 / (ρ : ℝ)) • y1k := by
    simp [c, sub_eq_add_neg, add_assoc, add_comm]
  have huResidual : A u - c = A u - zk + (1 / (ρ : ℝ)) • y1k := by
    simp [c, sub_eq_add_neg, add_assoc, add_comm]
  have hrewrite :
      (1 / 2 : ℝ) * ‖x - xk‖ ^ (2 : ℕ) + (1 / 2 : ℝ) * ‖A x - zk + (1 / (ρ : ℝ)) • y1k‖ ^ (2 : ℕ) =
        ((1 / 2 : ℝ) * ‖u - xk‖ ^ (2 : ℕ) +
            (1 / 2 : ℝ) * ‖A u - zk + (1 / (ρ : ℝ)) • y1k‖ ^ (2 : ℕ)) +
          ((1 / 2 : ℝ) * ‖x - u‖ ^ (2 : ℕ) +
            (1 / 2 : ℝ) * ‖A (x - u)‖ ^ (2 : ℕ)) := by
    rw [← hxResidual, ← huResidual]
    exact hcenter
  rw [hrewrite]
  exact_mod_cast le_add_of_nonneg_right hnonneg

section

omit [CompleteSpace X]

/-- The resolvent the specialized ADMM `x`-subproblem objective is exactly the
displayed quadratic tether centered at `xk`. -/
public lemma admmLinearCompositeV2_xUpdate_argminObjective_eq
    (ρ : PosReal) (A : X →L[ℝ] EuclideanSpace ℝ ι) (zk y1k : EuclideanSpace ℝ ι) (xk : X) :
    (fun x : X ↦
      admm_primal_update_objective
        1
        (fun x : X ↦ ((((1 / 2 : ℝ) * ‖x - xk‖ ^ (2 : ℕ) : ℝ) : EReal)))
        (0 : EuclideanSpace ℝ ι → EReal)
        A
        (-LinearMap.id)
        0
        ((1 / (ρ : ℝ)) • y1k)
        (x, zk)) =
      (fun x : X ↦
        ((((1 / 2 : ℝ) * ‖x - xk‖ ^ (2 : ℕ) : ℝ) : EReal)) +
          ((((1 / 2 : ℝ) * ‖A x - zk + (1 / (ρ : ℝ)) • y1k‖ ^ (2 : ℕ) : ℝ) : EReal))) := by
  -- Expand the one-block ADMM objective at a fixed `zk`; the remaining terms are the displayed
  -- quadratic tether.
  funext x
  simp [admm_primal_update_objective_apply, sub_eq_add_neg, add_left_comm, add_comm]

end

/-- The explicit specialization `w^k = x^k`, `y₂^k = 0` realizes the canonical ADMM
`x`-argmin step for the quadratic tether
`x ↦ (1 / 2) ‖x - x^k‖²`. -/
public theorem admm_linear_composite_v2_x_update_mem_argmin_zero
    (ρ : PosReal) (A : X →L[ℝ] EuclideanSpace ℝ ι) (zk y1k : EuclideanSpace ℝ ι) (xk : X) :
    admm_linear_composite_v2_x_update ρ A zk y1k xk ∈
      admm_x_update_argmin
        1
        (fun x : X ↦ ((((1 / 2 : ℝ) * ‖x - xk‖ ^ (2 : ℕ) : ℝ) : EReal)))
        A
        (-LinearMap.id)
        0
        zk
        ((1 / (ρ : ℝ)) • y1k) := by
  -- Rewrite the ADMM `x`-argmin set to the specialized quadratic objective from the core lemma.
  rw [mem_admm_x_update_argmin_iff, admmLinearCompositeV2_xUpdate_argminObjective_eq]
  simpa
    using admmLinearCompositeV2_xUpdate_isMinOnCore
      (ρ := ρ) (A := A) (zk := zk) (y1k := y1k) (xk := xk)

/-- The specialized `x`-solve is exactly the displayed linear-composite ADMM
minimizer with the quadratic proximal tether centered at `x^k`. -/
public theorem admm_linear_composite_v2_x_update_isMinOn_zero
    (ρ : PosReal) (A : X →L[ℝ] EuclideanSpace ℝ ι) (zk y1k : EuclideanSpace ℝ ι) (xk : X) :
    IsMinOn
      (fun x : X ↦
        ((((1 / 2 : ℝ) * ‖x - xk‖ ^ (2 : ℕ) : ℝ) : EReal)) +
          ((((1 / 2 : ℝ) * ‖A x - zk + (1 / (ρ : ℝ)) • y1k‖ ^ (2 : ℕ) : ℝ) : EReal)))
      Set.univ
      (admm_linear_composite_v2_x_update ρ A zk y1k xk) := by
  -- The public statement is exactly the specialized core minimization statement.
  simpa using
    admmLinearCompositeV2_xUpdate_isMinOnCore
      (ρ := ρ) (A := A) (zk := zk) (y1k := y1k) (xk := xk)

end

