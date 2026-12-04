/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

/-!
# Quadratic-form and adjoint bounds

An operator-norm bound `‖B‖ ≤ η` gives the two-sided quadratic-form bound
`|⟪B v, v⟫_ℝ| ≤ η * ‖v‖ ^ 2`. A lower bound `σ * ‖v‖ ≤ ‖A v‖` with
`σ > 0` also gives `‖A v‖ ≤ ‖A† (A v)‖ / σ`.

For a finite-dimensional damped normal equation with damping `β > 0`,
penalty `ρ ≥ 0`, and an adjoint bounded below by `σ > 0`, the solution
estimate separates the two forcing terms. The denominators are `β` for
the direct forcing and `β + ρ * σ ^ 2` for the adjoint forcing.
-/

public section

universe u

namespace ContinuousLinearMap

/- ReasLib/Analysis/InnerProductSpace/OperatorBounds.lean: Source module from DFP-ReasBook-4-32-1. -/
/-- A continuous linear endomorphism bounded in operator norm by `η` has quadratic form
between `-η * ‖v‖ ^ 2` and `η * ‖v‖ ^ 2`. -/
theorem inner_apply_bounds_of_norm_le {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (B : E →L[ℝ] E) (η : ℝ)
    (h_norm : ‖B‖ ≤ η) (v : E) :
    -η * ‖v‖ ^ 2 ≤ inner ℝ (B v) v ∧ inner ℝ (B v) v ≤ η * ‖v‖ ^ 2 := by
  -- First transfer the operator-norm hypothesis to the chosen vector.
  have applyNormBound : ‖B v‖ ≤ η * ‖v‖ := B.le_of_opNorm_le h_norm v
  -- Normalize the repeated norm product to the square used in the conclusion.
  have normProductNormalization : (η * ‖v‖) * ‖v‖ = η * ‖v‖ ^ 2 := by
    rw [pow_two, mul_assoc]
  -- Cauchy--Schwarz and the pointwise bound control the absolute quadratic form.
  have quadraticFormAbsBound : |inner ℝ (B v) v| ≤ η * ‖v‖ ^ 2 := by
    calc
      |inner ℝ (B v) v| ≤ ‖B v‖ * ‖v‖ := abs_real_inner_le_norm (B v) v
      _ ≤ (η * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right applyNormBound (norm_nonneg v)
      _ = η * ‖v‖ ^ 2 := normProductNormalization
  -- The absolute-value estimate supplies both requested signed inequalities.
  constructor
  · simpa only [neg_mul] using neg_le_of_abs_le quadraticFormAbsBound
  · exact le_of_abs_le quadraticFormAbsBound

open scoped InnerProductSpace

/-- A damped normal equation with positive damping `β`, nonnegative penalty `ρ`,
and an adjoint bounded below by `σ > 0` bounds the solution norm by the sum
of the primal forcing bound with denominator `β` and the adjoint forcing
bound with denominator `β + ρ * σ ^ 2`. -/
theorem norm_le_of_dampedNormalEquation
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace E] [CompleteSpace F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (T : E →L[ℝ] F) {β ρ σ : ℝ}
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (hσ : 0 < σ)
    (hT : ∀ u : F, σ * ‖u‖ ≤ ‖T.adjoint u‖)
    (p g : E) (z : F)
    (hequation : β • p + ρ • T.adjoint (T p) = -g - T.adjoint z) :
    ‖p‖ ≤ ‖g‖ / β + ‖T.adjoint‖ * ‖z‖ / (β + ρ * σ ^ 2) := by
  -- Split the forcing through the primal and dual damped normal operators.
  let primal : E →L[ℝ] E :=
    β • ContinuousLinearMap.id ℝ E + ρ • (T.adjoint.comp T)
  let dual : F →L[ℝ] F :=
    β • ContinuousLinearMap.id ℝ F + ρ • (T.comp T.adjoint)
  -- Normalize the dual energy before using coercivity in either later estimate.
  have hdualEnergy (v : F) :
      ⟪v, T (T.adjoint v)⟫_ℝ = ‖T.adjoint v‖ ^ 2 := by
    rw [real_inner_comm, ← T.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hprimalInjective : Function.Injective primal := by
    intro x y hxy
    have hzero : primal (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hinner := congrArg (fun w ↦ ⟪x - y, w⟫_ℝ) hzero
    simp only [primal, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq, inner_zero_right] at hinner
    have hpenalty := mul_nonneg hρ (sq_nonneg ‖T (x - y)‖)
    have hnonpos : ‖x - y‖ ^ 2 * β ≤ 0 := by
      rw [mul_comm, ← hinner]
      exact le_add_of_nonneg_right hpenalty
    have hnormSq : ‖x - y‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left hnonpos hβ) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnormSq))
  have hdualInjective : Function.Injective dual := by
    intro x y hxy
    have hzero : dual (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hinner := congrArg (fun w ↦ ⟪x - y, w⟫_ℝ) hzero
    simp only [dual, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_right] at hinner
    rw [hdualEnergy] at hinner
    have hpenalty := mul_nonneg hρ (sq_nonneg ‖T.adjoint (x - y)‖)
    have hnonpos : ‖x - y‖ ^ 2 * β ≤ 0 := by
      rw [mul_comm, ← hinner]
      exact le_add_of_nonneg_right hpenalty
    have hnormSq : ‖x - y‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left hnonpos hβ) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnormSq))
  have hprimalSurjective : Function.Surjective primal :=
    LinearMap.surjective_of_injective (f := primal.toLinearMap) hprimalInjective
  have hdualSurjective : Function.Surjective dual :=
    LinearMap.surjective_of_injective (f := dual.toLinearMap) hdualInjective
  obtain ⟨q, hq⟩ := hprimalSurjective (-g)
  obtain ⟨u, hu⟩ := hdualSurjective (-z)
  -- Primal coercivity controls the objective-gradient component.
  have hqBound : ‖q‖ ≤ ‖g‖ / β := by
    by_cases hqzero : ‖q‖ = 0
    · rw [hqzero]
      exact div_nonneg (norm_nonneg g) hβ.le
    · have hqpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hqzero)
      have hinner := congrArg (fun w ↦ ⟪q, w⟫_ℝ) hq
      simp only [primal, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, inner_add_right,
        real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
        real_inner_self_eq_norm_sq] at hinner
      have hupper := real_inner_le_norm q (-g)
      simp only [norm_neg] at hupper
      have hpenalty := mul_nonneg hρ (sq_nonneg ‖T q‖)
      have henergy : (β * ‖q‖) * ‖q‖ ≤ ‖g‖ * ‖q‖ := by linarith
      have hlinear : β * ‖q‖ ≤ ‖g‖ := (mul_le_mul_iff_left₀ hqpos).1 henergy
      exact (le_div_iff₀ hβ).2 (by simpa only [mul_comm] using hlinear)
  -- Dual coercivity gains the penalty contribution in the constraint-forced term.
  have hdenom : 0 < β + ρ * σ ^ 2 := add_pos_of_pos_of_nonneg hβ (mul_nonneg hρ (sq_nonneg σ))
  have huBound : ‖u‖ ≤ ‖z‖ / (β + ρ * σ ^ 2) := by
    by_cases huzero : ‖u‖ = 0
    · rw [huzero]
      exact div_nonneg (norm_nonneg z) hdenom.le
    · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm huzero)
      have hinner := congrArg (fun w ↦ ⟪u, w⟫_ℝ) hu
      simp only [dual, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, inner_add_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner
      rw [hdualEnergy] at hinner
      have hlower := hT u
      have hlowerSq : σ ^ 2 * ‖u‖ ^ 2 ≤ ‖T.adjoint u‖ ^ 2 := by
        simpa only [mul_pow] using
          (sq_le_sq₀ (mul_nonneg hσ.le (norm_nonneg _)) (norm_nonneg _)).2 hlower
      have hupper := real_inner_le_norm u (-z)
      simp only [norm_neg] at hupper
      have hpenalty := mul_le_mul_of_nonneg_left hlowerSq hρ
      have henergy : ((β + ρ * σ ^ 2) * ‖u‖) * ‖u‖ ≤ ‖z‖ * ‖u‖ := by linarith
      have hlinear : (β + ρ * σ ^ 2) * ‖u‖ ≤ ‖z‖ :=
        (mul_le_mul_iff_left₀ hupos).1 henergy
      exact (le_div_iff₀ hdenom).2 (by simpa only [mul_comm] using hlinear)
  -- The intertwining identity reconstructs the original solution from both pieces.
  have hintertwine (v : F) : primal (T.adjoint v) = T.adjoint (dual v) := by
    simp only [primal, dual, add_apply,
      smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_add, map_smul]
  have hpEquation : primal p = -g - T.adjoint z := by
    simpa only [primal, add_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] using hequation
  have hcandidate : primal (q + T.adjoint u) = -g - T.adjoint z := by
    rw [map_add, hq, hintertwine, hu, map_neg]
    simp only [sub_eq_add_neg]
  have hpDecomposition : p = q + T.adjoint u :=
    hprimalInjective (hpEquation.trans hcandidate.symm)
  have hadjointBound :
      ‖T.adjoint u‖ ≤ ‖T.adjoint‖ * ‖z‖ / (β + ρ * σ ^ 2) := by
    calc
      ‖T.adjoint u‖ ≤ ‖T.adjoint‖ * ‖u‖ := T.adjoint.le_opNorm u
      _ ≤ ‖T.adjoint‖ * (‖z‖ / (β + ρ * σ ^ 2)) :=
        mul_le_mul_of_nonneg_left huBound (norm_nonneg _)
      _ = ‖T.adjoint‖ * ‖z‖ / (β + ρ * σ ^ 2) := (mul_div_assoc _ _ _).symm
  calc
    ‖p‖ = ‖q + T.adjoint u‖ := congrArg norm hpDecomposition
    _ ≤ ‖q‖ + ‖T.adjoint u‖ := norm_add_le _ _
    _ ≤ ‖g‖ / β + ‖T.adjoint‖ * ‖z‖ / (β + ρ * σ ^ 2) :=
      add_le_add hqBound hadjointBound

/-- If `‖A v‖` is bounded below by `σ * ‖v‖` for `σ > 0`, then it is bounded above
by `‖A.adjoint (A v)‖ / σ`. -/
theorem norm_apply_le_norm_adjoint_apply_div
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (A : E →L[ℝ] F) (σ : ℝ) (v : E) (hσ : 0 < σ) (hlower : σ * ‖v‖ ≤ ‖A v‖) :
    ‖A v‖ ≤ ‖A.adjoint (A v)‖ / σ := by
  by_cases hzero : ‖A v‖ = 0
  · rw [hzero]
    exact div_nonneg (norm_nonneg _) hσ.le
  have hpositive : 0 < ‖A v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
  have henergy : ‖A v‖ ^ 2 ≤ ‖A.adjoint (A v)‖ * ‖v‖ := by
    rw [← real_inner_self_eq_norm_sq, ← A.adjoint_inner_left]
    exact real_inner_le_norm _ _
  apply (le_div_iff₀ hσ).2
  apply (mul_le_mul_iff_left₀ hpositive).1
  calc
    ‖A v‖ * σ * ‖A v‖ = σ * ‖A v‖ ^ 2 := by rw [pow_two, mul_comm ‖A v‖ σ, mul_assoc]
    _ ≤ σ * (‖A.adjoint (A v)‖ * ‖v‖) := mul_le_mul_of_nonneg_left henergy hσ.le
    _ = ‖A.adjoint (A v)‖ * (σ * ‖v‖) := by rw [← mul_assoc, mul_comm σ, mul_assoc]
    _ ≤ ‖A.adjoint (A v)‖ * ‖A v‖ := mul_le_mul_of_nonneg_left hlower (norm_nonneg _)

end ContinuousLinearMap
