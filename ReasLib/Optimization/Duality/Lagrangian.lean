/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.NNReal.Defs
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic.Linarith
public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.Subdifferential.ContinuousDual
public import ReasLib.Analysis.Optimization.Lagrangian
public import ReasLib.Optimization.Constraints.FeasibleSet

/-!
The canonical public module supplies the Lagrangian and dual function definitions.
The additional source theorems below express weak duality and optimality through
penalties, allowing free equality multipliers.
-/

@[expose] public section

noncomputable section

open Set Matrix
/- A nonpositive Lagrangian penalty on the primal feasible set gives weak duality. -/
theorem lagrangian_dual_objective_le_sInf_of_penalty_nonpos
    {E : Type*} {m : ℕ} {X F : Set E}
    {f : E → ℝ} {g : E → EuclideanSpace ℝ (Fin m)}
    (μ : EuclideanSpace ℝ (Fin m))
    (hFX : F ⊆ X)
    (hpenalty : ∀ y ∈ F, dotProduct μ (g y) ≤ 0) :
    lagrangian_dual_objective X f g μ ≤
      sInf ((fun y : E ↦ (f y : EReal)) '' F) := by
  apply le_sInf
  rintro z ⟨y, hy, rfl⟩
  apply le_trans (sInf_le ⟨y, hFX hy, rfl⟩ :
    lagrangian_dual_objective X f g μ ≤ (lagrangian f g μ y : EReal))
  apply EReal.coe_le_coe_iff.mpr
  rw [lagrangian_apply]
  exact add_le_of_nonpos_right (hpenalty y hy)

/- A Lagrangian minimizer with zero total penalty attains a finite dual value. -/
theorem lagrangian_dual_objective_eq_of_isMinOn_of_penalty_eq_zero
    {E : Type*} {m : ℕ} {X : Set E}
    {f : E → ℝ} {g : E → EuclideanSpace ℝ (Fin m)}
    {μ : EuclideanSpace ℝ (Fin m)} {x : E}
    (hx : x ∈ X)
    (hmin : IsMinOn (lagrangian f g μ) X x)
    (hcomp : dotProduct μ (g x) = 0) :
    lagrangian_dual_objective X f g μ = (f x : EReal) := by
  have hminE : IsMinOn (fun y ↦ (lagrangian f g μ y : EReal)) X x :=
    hmin.comp_mono EReal.coe_strictMono.monotone
  rw [lagrangian_dual_objective, sInf_image', hminE.iInf_eq hx,
    lagrangian_apply, hcomp, add_zero]

/- A Lagrangian minimizer with zero penalty maximizes the dual on any multiplier
set whose penalties at that same primal point are nonpositive. The multipliers
need not all be nonnegative; free equality multipliers are allowed. -/
theorem isMaxOn_lagrangian_dual_objective_of_isMinOn
    {E : Type*} {m : ℕ} {X : Set E}
    {f : E → ℝ} {g : E → EuclideanSpace ℝ (Fin m)}
    {M : Set (EuclideanSpace ℝ (Fin m))} {μ : EuclideanSpace ℝ (Fin m)} {x : E}
    (hx : x ∈ X) (hmin : IsMinOn (lagrangian f g μ) X x)
    (hcomp : dotProduct μ (g x) = 0)
    (hpenalty : ∀ ν ∈ M, dotProduct ν (g x) ≤ 0) :
    IsMaxOn (lagrangian_dual_objective X f g) M μ := by
  have hvalue := lagrangian_dual_objective_eq_of_isMinOn_of_penalty_eq_zero hx hmin hcomp
  intro ν hν
  rw [hvalue]
  have h := sInf_le (show (lagrangian f g ν x : EReal) ∈
    ((fun y : E => (lagrangian f g ν y : EReal)) '' X) from ⟨x,hx,rfl⟩)
  apply h.trans
  apply EReal.coe_le_coe_iff.mpr
  simpa only [lagrangian_apply] using add_le_of_nonpos_right (hpenalty ν hν)

