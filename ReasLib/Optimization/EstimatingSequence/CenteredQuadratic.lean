/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.Quadratic
public import ReasLib.Optimization.EstimatingSequence.StrongConvex
import Mathlib.Tactic.FieldSimp

/-! # Centered quadratic estimating functions

The value, curvature, and center of each stage evolve by separate recursions. The affine
update uses a gradient model at the current sample point with a centered quadratic penalty.
The coefficient recursions allow arbitrary real weights. The centered identities require
nonzero successor curvature to cancel the reciprocal in the center update.
-/

public section

open AffineMap
open ReasLib.Analysis.Convex (gradientAffineModel)
open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The curvature sequence `γ_k` interpolates the previous curvature with `μ`
using the weight `α k` at each step. -/
@[expose] def estimatingSequenceCurvature
    (μ γ0 : ℝ)
    (α : ℕ → ℝ) :
    ℕ → ℝ
  | 0 => γ0
  | k + 1 =>
      (1 - α k) * estimatingSequenceCurvature μ γ0 α k + α k * μ

/-- The curvature sequence starts from the initial curvature `γ₀`. -/
@[simp] theorem estimatingSequenceCurvature_zero
    (μ γ0 : ℝ)
    (α : ℕ → ℝ) :
    estimatingSequenceCurvature μ γ0 α 0 = γ0 := rfl

/-- The center sequence `v_k` combines the previous center, sample point, and gradient at
each step and divides by the successor curvature. Totalized division defines it for every
coefficient sequence. -/
@[expose] def estimatingSequenceCenter
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ γ0 : ℝ)
    (v0 : E) :
    ℕ → E
  | 0 => v0
  | k + 1 =>
      let gammaCurr := estimatingSequenceCurvature μ γ0 α k
      let gammaNext := estimatingSequenceCurvature μ γ0 α (k + 1)
      let yk := y k
      let gk := ∇ f yk
      (1 / gammaNext) •
        (((1 - α k) * gammaCurr) • estimatingSequenceCenter f α y μ γ0 v0 k +
          (α k * μ) • yk -
          α k • gk)

/-- The center sequence starts from the initial center `v₀`. -/
@[simp] theorem estimatingSequenceCenter_zero
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ γ0 : ℝ)
    (v0 : E) :
    estimatingSequenceCenter f α y μ γ0 v0 0 = v0 := rfl

/-- The scalar sequence `φ_k^*` records the value at the center of each quadratic stage. The
update interpolates the previous value with the sample value and adds the corrections from
recentering. Totalized division defines the update for every coefficient sequence. -/
@[expose] def estimatingSequenceValue
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ φ0Star γ0 : ℝ)
    (v0 : E) :
    ℕ → ℝ
  | 0 => φ0Star
  | k + 1 =>
      let gammaCurr := estimatingSequenceCurvature μ γ0 α k
      let gammaNext := estimatingSequenceCurvature μ γ0 α (k + 1)
      let vCurr := estimatingSequenceCenter f α y μ γ0 v0 k
      let yk := y k
      let gk := ∇ f yk
      (1 - α k) * estimatingSequenceValue f α y μ φ0Star γ0 v0 k +
        α k * f yk -
        (α k ^ (2 : ℕ) / (2 * gammaNext)) * ‖gk‖ ^ (2 : ℕ) +
        (α k * (1 - α k) * gammaCurr / gammaNext) *
          ((μ / 2) * ‖yk - vCurr‖ ^ (2 : ℕ) + inner ℝ gk (vCurr - yk))

/-- The scalar sequence starts from the initial value `φ₀*`. -/
@[simp] theorem estimatingSequenceValue_zero
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ φ0Star γ0 : ℝ)
    (v0 : E) :
    estimatingSequenceValue f α y μ φ0Star γ0 v0 0 = φ0Star := rfl

/-- The curvature sequence satisfies its defining successor recursion. -/
-- Proof sketch: unfold `estimatingSequenceCurvature` at index `k + 1`.
theorem estimatingSequenceCurvature_succ
    (μ γ0 : ℝ)
    (α : ℕ → ℝ)
    (k : ℕ) :
    estimatingSequenceCurvature μ γ0 α (k + 1) =
      (1 - α k) * estimatingSequenceCurvature μ γ0 α k + α k * μ := rfl

/-- The center sequence satisfies its defining successor recursion. -/
-- Proof sketch: unfold `estimatingSequenceCenter` at index `k + 1`.
theorem estimatingSequenceCenter_succ
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ γ0 : ℝ)
    (v0 : E)
    (k : ℕ) :
    estimatingSequenceCenter f α y μ γ0 v0 (k + 1) =
      let gammaCurr := estimatingSequenceCurvature μ γ0 α k
      let gammaNext := estimatingSequenceCurvature μ γ0 α (k + 1)
      let yk := y k
      let gk := ∇ f yk
      (1 / gammaNext) •
        (((1 - α k) * gammaCurr) • estimatingSequenceCenter f α y μ γ0 v0 k +
          (α k * μ) • yk -
          α k • gk) := rfl

/-- The scalar sequence satisfies its defining successor recursion. -/
-- Proof sketch: unfold `estimatingSequenceValue` at index `k + 1`.
theorem estimatingSequenceValue_succ
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ φ0Star γ0 : ℝ)
    (v0 : E)
    (k : ℕ) :
    estimatingSequenceValue f α y μ φ0Star γ0 v0 (k + 1) =
      let gammaCurr := estimatingSequenceCurvature μ γ0 α k
      let gammaNext := estimatingSequenceCurvature μ γ0 α (k + 1)
      let vCurr := estimatingSequenceCenter f α y μ γ0 v0 k
      let yk := y k
      let gk := ∇ f yk
      (1 - α k) * estimatingSequenceValue f α y μ φ0Star γ0 v0 k +
        α k * f yk -
        (α k ^ (2 : ℕ) / (2 * gammaNext)) * ‖gk‖ ^ (2 : ℕ) +
        (α k * (1 - α k) * gammaCurr / gammaNext) *
          ((μ / 2) * ‖yk - vCurr‖ ^ (2 : ℕ) + inner ℝ gk (vCurr - yk)) := rfl

/-- With nonzero successor curvature, the new center relative to the current sample
point is a scaled combination of the previous relative center and the gradient. -/
-- Proof sketch: subtract `y k` from the explicit recursion for `v_{k+1}` and use the curvature
-- recursion to absorb the `y k` coefficient.
private theorem estimatingSequenceCenter_succ_sub_eq
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ γ0 : ℝ)
    (v0 : E)
    (hγ : ∀ k, estimatingSequenceCurvature μ γ0 α (k + 1) ≠ 0)
    (k : ℕ) :
    estimatingSequenceCenter f α y μ γ0 v0 (k + 1) - y k =
      (1 / estimatingSequenceCurvature μ γ0 α (k + 1)) •
        (((1 - α k) * estimatingSequenceCurvature μ γ0 α k) •
            (estimatingSequenceCenter f α y μ γ0 v0 k - y k) -
          α k • ∇ f (y k)) := by
  -- Cancel the copied basepoint term by rewriting `y k` through the nonzero next curvature.
  let gammaCurr := estimatingSequenceCurvature μ γ0 α k
  let gammaNext := estimatingSequenceCurvature μ γ0 α (k + 1)
  let vCurr := estimatingSequenceCenter f α y μ γ0 v0 k
  let yk := y k
  let gk := ∇ f yk
  have hgammaNext_ne : gammaNext ≠ 0 := by simpa [gammaNext] using hγ k
  have hyk : (1 / gammaNext) • (gammaNext • yk) = yk := by
    rw [smul_smul, one_div, inv_mul_cancel₀ hgammaNext_ne, one_smul]
  calc
    estimatingSequenceCenter f α y μ γ0 v0 (k + 1) - y k
        = (1 / gammaNext) •
            (((1 - α k) * gammaCurr) • vCurr + (α k * μ) • yk - α k • gk) - yk := by
              simp [estimatingSequenceCenter_succ, gammaCurr, gammaNext, vCurr, yk, gk]
    _ = (1 / gammaNext) •
          (((1 - α k) * gammaCurr) • vCurr + (α k * μ) • yk - α k • gk) -
            (1 / gammaNext) • (gammaNext • yk) := by rw [hyk]
    _ = (1 / gammaNext) •
          ((((1 - α k) * gammaCurr) • vCurr + (α k * μ) • yk - α k • gk) - gammaNext • yk) := by
            conv_rhs => rw [smul_sub]
    _ = (1 / gammaNext) • (((1 - α k) * gammaCurr) • (vCurr - yk) - α k • gk) := by
      congr 1
      change
        ((1 - α k) * gammaCurr) • vCurr + (α k * μ) • yk - α k • gk -
            (((1 - α k) * gammaCurr + α k * μ) • yk) =
          ((1 - α k) * gammaCurr) • (vCurr - yk) - α k • gk
      calc
        ((1 - α k) * gammaCurr) • vCurr + (α k * μ) • yk - α k • gk -
            (((1 - α k) * gammaCurr + α k * μ) • yk)
            =
            ((1 - α k) * gammaCurr) • vCurr +
              ((α k * μ) • yk - (((1 - α k) * gammaCurr + α k * μ) • yk)) -
              α k • gk := by
                abel
        _ =
            ((1 - α k) * gammaCurr) • vCurr +
              (-(((1 - α k) * gammaCurr) • yk)) -
              α k • gk := by
                rw [add_smul]
                abel
        _ = ((1 - α k) * gammaCurr) • (vCurr - yk) - α k • gk := by
          rw [smul_sub]
          abel

/-- With nonzero successor curvature, the translated quadratic has a linear term given
by the weighted previous linear term and the gradient pairing at the sample point. -/
-- Proof sketch: negate the previous center-difference formula, move the scalar inside the inner
-- product, and cancel the reciprocal with the nonzero next curvature.
private theorem estimatingSequenceCenter_succ_cross_term_eq
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ γ0 : ℝ)
    (v0 : E)
    (hγ : ∀ k, estimatingSequenceCurvature μ γ0 α (k + 1) ≠ 0)
    (k : ℕ)
    (x : E) :
    estimatingSequenceCurvature μ γ0 α (k + 1) *
        inner ℝ (x - y k) (y k - estimatingSequenceCenter f α y μ γ0 v0 (k + 1)) =
      (1 - α k) * estimatingSequenceCurvature μ γ0 α k *
        inner ℝ (x - y k) (y k - estimatingSequenceCenter f α y μ γ0 v0 k) +
        α k * inner ℝ (∇ f (y k)) (x - y k) := by
  -- Compute the linear term from the explicit center update.
  let gammaCurr := estimatingSequenceCurvature μ γ0 α k
  let gammaNext := estimatingSequenceCurvature μ γ0 α (k + 1)
  let vCurr := estimatingSequenceCenter f α y μ γ0 v0 k
  let vNext := estimatingSequenceCenter f α y μ γ0 v0 (k + 1)
  let yk := y k
  let gk := ∇ f yk
  have hgammaNext_ne : gammaNext ≠ 0 := by simpa [gammaNext] using hγ k
  have hsub :
      yk - vNext =
        (1 / gammaNext) • (((1 - α k) * gammaCurr) • (yk - vCurr) + α k • gk) := by
    calc
      yk - vNext = -(vNext - yk) := by abel
      _ = -((1 / gammaNext) • (((1 - α k) * gammaCurr) • (vCurr - yk) - α k • gk)) := by
            rw [estimatingSequenceCenter_succ_sub_eq f α y μ γ0 v0 hγ k]
      _ = (1 / gammaNext) • (((1 - α k) * gammaCurr) • (yk - vCurr) + α k • gk) := by
            simp [sub_eq_add_neg, add_comm]
  calc
    gammaNext * inner ℝ (x - yk) (yk - vNext)
        = gammaNext *
            inner ℝ (x - yk)
              ((1 / gammaNext) • (((1 - α k) * gammaCurr) • (yk - vCurr) + α k • gk)) := by
                rw [hsub]
    _ =
        (1 - α k) * gammaCurr * inner ℝ (x - yk) (yk - vCurr) +
          α k * inner ℝ gk (x - yk) := by
            rw [real_inner_smul_right, inner_add_right, real_inner_smul_right,
              real_inner_smul_right, real_inner_comm (x - yk) gk]
            field_simp [hgammaNext_ne]

/-- With nonzero successor curvature, the scaled squared distance of the new center to
the sample point expands into a previous-distance term, a cross term, and a gradient norm term. -/
-- Proof sketch: substitute the center-difference formula, scale out the nonzero next curvature, and
-- expand the remaining norm square with `norm_sub_sq_real`.
private theorem estimatingSequenceCenter_succ_norm_sq_eq
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ γ0 : ℝ)
    (v0 : E)
    (hγ : ∀ k, estimatingSequenceCurvature μ γ0 α (k + 1) ≠ 0)
    (k : ℕ) :
    (estimatingSequenceCurvature μ γ0 α (k + 1) / 2) *
        ‖estimatingSequenceCenter f α y μ γ0 v0 (k + 1) - y k‖ ^ (2 : ℕ) =
      (((1 - α k) ^ (2 : ℕ) * estimatingSequenceCurvature μ γ0 α k ^ (2 : ℕ)) /
          (2 * estimatingSequenceCurvature μ γ0 α (k + 1))) *
        ‖estimatingSequenceCenter f α y μ γ0 v0 k - y k‖ ^ (2 : ℕ) -
        (α k * (1 - α k) * estimatingSequenceCurvature μ γ0 α k /
            estimatingSequenceCurvature μ γ0 α (k + 1)) *
          inner ℝ (∇ f (y k)) (estimatingSequenceCenter f α y μ γ0 v0 k - y k) +
        (α k ^ (2 : ℕ) / (2 * estimatingSequenceCurvature μ γ0 α (k + 1))) *
          ‖∇ f (y k)‖ ^ (2 : ℕ) := by
  let gammaCurr := estimatingSequenceCurvature μ γ0 α k
  let gammaNext := estimatingSequenceCurvature μ γ0 α (k + 1)
  let vCurr := estimatingSequenceCenter f α y μ γ0 v0 k
  let yk := y k
  let gk := ∇ f yk
  have hgammaNext_ne : gammaNext ≠ 0 := by simpa [gammaNext] using hγ k
  have hscaled :
      (gammaNext / 2) *
          ‖(1 / gammaNext) • (((1 - α k) * gammaCurr) • (vCurr - yk) - α k • gk)‖ ^ (2 : ℕ) =
        (1 / (2 * gammaNext)) *
          ‖((1 - α k) * gammaCurr) • (vCurr - yk) - α k • gk‖ ^ (2 : ℕ) := by
    -- The nonzero next curvature converts the scaled norm square into the expected scalar factor.
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp [hgammaNext_ne]
  have hexpand :
      ‖((1 - α k) * gammaCurr) • (vCurr - yk) - α k • gk‖ ^ (2 : ℕ) =
        ((1 - α k) * gammaCurr) ^ (2 : ℕ) * ‖vCurr - yk‖ ^ (2 : ℕ) -
          2 * ((1 - α k) * gammaCurr) * α k * inner ℝ (vCurr - yk) gk +
          α k ^ (2 : ℕ) * ‖gk‖ ^ (2 : ℕ) := by
    -- Expand the squared norm of the difference of the two scaled vectors.
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  calc
    (estimatingSequenceCurvature μ γ0 α (k + 1) / 2) *
        ‖estimatingSequenceCenter f α y μ γ0 v0 (k + 1) - y k‖ ^ (2 : ℕ)
        =
        (gammaNext / 2) *
          ‖(1 / gammaNext) • (((1 - α k) * gammaCurr) • (vCurr - yk) - α k • gk)‖ ^ (2 : ℕ) := by
            simpa [gammaNext, gammaCurr, vCurr, yk, gk] using
              congrArg
                (fun z : E ↦ (estimatingSequenceCurvature μ γ0 α (k + 1) / 2) * ‖z‖ ^ (2 : ℕ))
                (estimatingSequenceCenter_succ_sub_eq f α y μ γ0 v0 hγ k)
    _ = (1 / (2 * gammaNext)) *
          ‖((1 - α k) * gammaCurr) • (vCurr - yk) - α k • gk‖ ^ (2 : ℕ) := hscaled
    _ =
        (1 / (2 * gammaNext)) *
          (((1 - α k) * gammaCurr) ^ (2 : ℕ) * ‖vCurr - yk‖ ^ (2 : ℕ) -
            2 * ((1 - α k) * gammaCurr) * α k * inner ℝ (vCurr - yk) gk +
            α k ^ (2 : ℕ) * ‖gk‖ ^ (2 : ℕ)) := by rw [hexpand]
    _ =
        (((1 - α k) ^ (2 : ℕ) * gammaCurr ^ (2 : ℕ)) / (2 * gammaNext)) *
          ‖vCurr - yk‖ ^ (2 : ℕ) -
          (α k * (1 - α k) * gammaCurr / gammaNext) * inner ℝ gk (vCurr - yk) +
          (α k ^ (2 : ℕ) / (2 * gammaNext)) * ‖gk‖ ^ (2 : ℕ) := by
            rw [real_inner_comm (vCurr - yk) gk]
            ring

/-- A function sequence initialized by a centered quadratic and updated by affine interpolation
with regularized gradient models retains its centered quadratic form when all successor
curvatures are nonzero. -/
-- Proof sketch: argue by induction on `k`. The base case unfolds the initial quadratic
-- `quadraticallyRegularizedObjective (fun _ ↦ φ0Star) γ0 v0`. For the induction step, rewrite
-- the owner recurrence with `lineMap_apply_module`, then unfold
-- `quadraticallyRegularizedObjective` and `gradientAffineModel`, substitute the centered
-- quadratic formula for `φₖ`, and identify the new centered coefficients with the recursive
-- formulas defining `estimatingSequenceValue`, `estimatingSequenceCurvature`, and
-- `estimatingSequenceCenter`.
private theorem estimatingSequence_eq_canonicalQuadratic_of_recurrence
    (f : E → ℝ)
    (φ : ℕ → E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ φ0Star γ0 : ℝ)
    (v0 : E)
    (hφ0 :
      φ 0 = quadraticallyRegularizedObjective (fun _ ↦ φ0Star) γ0 v0)
    (hrec : ∀ k,
      φ (k + 1) =
        lineMap
          (φ k)
          (quadraticallyRegularizedObjective (gradientAffineModel f (y k)) μ (y k))
          (α k))
    (hγ : ∀ k, estimatingSequenceCurvature μ γ0 α (k + 1) ≠ 0)
    (k : ℕ) :
    φ k =
      quadraticallyRegularizedObjective
        (fun _ ↦ estimatingSequenceValue f α y μ φ0Star γ0 v0 k)
        (estimatingSequenceCurvature μ γ0 α k)
        (estimatingSequenceCenter f α y μ γ0 v0 k) := by
  ext x
  induction k generalizing x with
  | zero =>
      -- The initial stage is exactly the given centered quadratic.
      simpa [quadraticallyRegularizedObjective_apply] using
        congrArg (fun ψ : E → ℝ ↦ ψ x) hφ0
  | succ k hk =>
      -- Complete the square by expanding both quadratics about `y k`.
      let gammaCurr := estimatingSequenceCurvature μ γ0 α k
      let gammaNext := estimatingSequenceCurvature μ γ0 α (k + 1)
      let vCurr := estimatingSequenceCenter f α y μ γ0 v0 k
      let vNext := estimatingSequenceCenter f α y μ γ0 v0 (k + 1)
      let yk := y k
      let gk := ∇ f yk
      have hrecx :
          φ (k + 1) x =
            (1 - α k) *
                (estimatingSequenceValue f α y μ φ0Star γ0 v0 k +
                  (gammaCurr / 2) * ‖x - vCurr‖ ^ (2 : ℕ)) +
              α k *
                (f yk + inner ℝ gk (x - yk) + (μ / 2) * ‖x - yk‖ ^ (2 : ℕ)) := by
        -- Evaluate the function-space recurrence at `x` and insert the induction hypothesis.
        simpa [lineMap_apply_module, quadraticallyRegularizedObjective_apply,
          firstOrderTaylorModelAt_apply, gammaCurr, yk, gk, hk x] using
          congrArg (fun ψ : E → ℝ ↦ ψ x) (hrec k)
      have hgammaNext_ne : gammaNext ≠ 0 := by
        simpa [gammaNext] using hγ k
      have hcurv :
          gammaNext = (1 - α k) * gammaCurr + α k * μ := by
        simpa [gammaCurr, gammaNext] using estimatingSequenceCurvature_succ μ γ0 α k
      have hvalue :
          estimatingSequenceValue f α y μ φ0Star γ0 v0 (k + 1) =
            (1 - α k) * estimatingSequenceValue f α y μ φ0Star γ0 v0 k +
              α k * f yk -
              (α k ^ (2 : ℕ) / (2 * gammaNext)) * ‖gk‖ ^ (2 : ℕ) +
              (α k * (1 - α k) * gammaCurr / gammaNext) *
                ((μ / 2) * ‖yk - vCurr‖ ^ (2 : ℕ) + inner ℝ gk (vCurr - yk)) := by
        simpa [gammaCurr, gammaNext, vCurr, yk, gk] using
          estimatingSequenceValue_succ f α y μ φ0Star γ0 v0 k
      have hcross :
          gammaNext * inner ℝ (x - yk) (yk - vNext) =
            (1 - α k) * gammaCurr * inner ℝ (x - yk) (yk - vCurr) +
              α k * inner ℝ gk (x - yk) := by
        simpa [gammaCurr, gammaNext, vCurr, vNext, yk, gk] using
          estimatingSequenceCenter_succ_cross_term_eq f α y μ γ0 v0 hγ k x
      have hnorm :
          (gammaNext / 2) * ‖yk - vNext‖ ^ (2 : ℕ) =
            (((1 - α k) ^ (2 : ℕ) * gammaCurr ^ (2 : ℕ)) / (2 * gammaNext)) *
              ‖vCurr - yk‖ ^ (2 : ℕ) -
              (α k * (1 - α k) * gammaCurr / gammaNext) * inner ℝ gk (vCurr - yk) +
              (α k ^ (2 : ℕ) / (2 * gammaNext)) * ‖gk‖ ^ (2 : ℕ) := by
        simpa [gammaCurr, gammaNext, vCurr, vNext, yk, gk, norm_sub_rev] using
          estimatingSequenceCenter_succ_norm_sq_eq f α y μ γ0 v0 hγ k
      -- Expand the previous and next centered quadratics about the common basepoint `y k`.
      rw [hrecx, quadraticallyRegularizedObjective_apply, hvalue,
        centered_quadratic_expand_about_point gammaCurr x yk vCurr,
        centered_quadratic_expand_about_point gammaNext x yk vNext, hcross, hnorm]
      -- The remaining goal is scalar coefficient matching using the recursive formulas.
      let commonForm :=
        (1 - α k) * estimatingSequenceValue f α y μ φ0Star γ0 v0 k +
          α k * f yk +
          (1 - α k) * (gammaCurr / 2) * ‖yk - vCurr‖ ^ (2 : ℕ) +
          ((1 - α k) * gammaCurr) * inner ℝ (x - yk) (yk - vCurr) +
          ((1 - α k) * (gammaCurr / 2) + α k * (μ / 2)) * ‖x - yk‖ ^ (2 : ℕ) +
          α k * inner ℝ gk (x - yk)
      have hconstCoeff :
          α k * (1 - α k) * gammaCurr / gammaNext * (μ / 2) +
            (1 - α k) ^ (2 : ℕ) * gammaCurr ^ (2 : ℕ) / (2 * gammaNext) =
            (1 - α k) * (gammaCurr / 2) := by
        field_simp [hgammaNext_ne]
        rw [hcurv]
        ring
      have hxCoeff :
          gammaNext / 2 = (1 - α k) * (gammaCurr / 2) + α k * (μ / 2) := by
        nlinarith [hcurv]
      have hleft :
          (1 - α k) *
              (estimatingSequenceValue f α y μ φ0Star γ0 v0 k +
                (gammaCurr / 2 * ‖yk - vCurr‖ ^ (2 : ℕ) +
                  gammaCurr * inner ℝ (x - yk) (yk - vCurr) +
                  gammaCurr / 2 * ‖x - yk‖ ^ (2 : ℕ))) +
            α k * (f yk + inner ℝ gk (x - yk) + μ / 2 * ‖x - yk‖ ^ (2 : ℕ)) =
            commonForm := by
        simp [commonForm]
        ring
      have hright :
          (1 - α k) * estimatingSequenceValue f α y μ φ0Star γ0 v0 k +
              α k * f yk -
              α k ^ (2 : ℕ) / (2 * gammaNext) * ‖gk‖ ^ (2 : ℕ) +
              α k * (1 - α k) * gammaCurr / gammaNext *
                ((μ / 2) * ‖yk - vCurr‖ ^ (2 : ℕ) + inner ℝ gk (vCurr - yk)) +
            ((1 - α k) ^ (2 : ℕ) * gammaCurr ^ (2 : ℕ) / (2 * gammaNext) *
                  ‖vCurr - yk‖ ^ (2 : ℕ) -
                α k * (1 - α k) * gammaCurr / gammaNext * inner ℝ gk (vCurr - yk) +
                α k ^ (2 : ℕ) / (2 * gammaNext) * ‖gk‖ ^ (2 : ℕ) +
              ((1 - α k) * gammaCurr * inner ℝ (x - yk) (yk - vCurr) +
                α k * inner ℝ gk (x - yk)) +
              gammaNext / 2 * ‖x - yk‖ ^ (2 : ℕ)) =
            commonForm := by
        calc
          (1 - α k) * estimatingSequenceValue f α y μ φ0Star γ0 v0 k +
                α k * f yk -
                α k ^ (2 : ℕ) / (2 * gammaNext) * ‖gk‖ ^ (2 : ℕ) +
                α k * (1 - α k) * gammaCurr / gammaNext *
                  ((μ / 2) * ‖yk - vCurr‖ ^ (2 : ℕ) + inner ℝ gk (vCurr - yk)) +
              ((1 - α k) ^ (2 : ℕ) * gammaCurr ^ (2 : ℕ) / (2 * gammaNext) *
                    ‖vCurr - yk‖ ^ (2 : ℕ) -
                  α k * (1 - α k) * gammaCurr / gammaNext * inner ℝ gk (vCurr - yk) +
                  α k ^ (2 : ℕ) / (2 * gammaNext) * ‖gk‖ ^ (2 : ℕ) +
                ((1 - α k) * gammaCurr * inner ℝ (x - yk) (yk - vCurr) +
                  α k * inner ℝ gk (x - yk)) +
                gammaNext / 2 * ‖x - yk‖ ^ (2 : ℕ))
              =
              (1 - α k) * estimatingSequenceValue f α y μ φ0Star γ0 v0 k +
                α k * f yk +
                (α k * (1 - α k) * gammaCurr / gammaNext * (μ / 2) +
                    (1 - α k) ^ (2 : ℕ) * gammaCurr ^ (2 : ℕ) / (2 * gammaNext)) *
                  ‖yk - vCurr‖ ^ (2 : ℕ) +
                ((1 - α k) * gammaCurr) * inner ℝ (x - yk) (yk - vCurr) +
                (gammaNext / 2) * ‖x - yk‖ ^ (2 : ℕ) +
                α k * inner ℝ gk (x - yk) := by
                  simp [norm_sub_rev]
                  ring
          _ = commonForm := by
            rw [hconstCoeff, hxCoeff]
      simpa [quadraticallyRegularizedObjective_apply] using hleft.trans hright.symm

/-- If each successor curvature is nonzero, the estimating-function recurrence initialized
at a centered quadratic remains centered quadratic at every stage. The curvature, center,
and value at the center are given by the three coefficient recursions. -/
theorem estimatingSequence_eq_canonicalQuadratic
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ φ0Star γ0 : ℝ)
    (v0 : E)
    (hγ : ∀ k, estimatingSequenceCurvature μ γ0 α (k + 1) ≠ 0)
    (k : ℕ) :
    strongConvexEstimatingFunction μ f
        (quadraticallyRegularizedObjective (fun _ ↦ φ0Star) γ0 v0)
        y α k =
      quadraticallyRegularizedObjective
        (fun _ ↦ estimatingSequenceValue f α y μ φ0Star γ0 v0 k)
        (estimatingSequenceCurvature μ γ0 α k)
        (estimatingSequenceCenter f α y μ γ0 v0 k) := by
  simpa using
    estimatingSequence_eq_canonicalQuadratic_of_recurrence
      f
      (strongConvexEstimatingFunction μ f
        (quadraticallyRegularizedObjective (fun _ ↦ φ0Star) γ0 v0)
        y α)
      α
      y
      μ
      φ0Star
      γ0
      v0
      rfl
      (strongConvexEstimatingFunction_succ μ f
        (quadraticallyRegularizedObjective (fun _ ↦ φ0Star) γ0 v0)
        y α)
      hγ
      k

/-- If each successor curvature is nonzero, the estimating function at `x` equals the
value at the current center plus half the current curvature times the squared distance
from `x` to that center. -/
theorem estimatingSequence_eq_canonicalQuadratic_apply
    (f : E → ℝ)
    (α : ℕ → ℝ)
    (y : ℕ → E)
    (μ φ0Star γ0 : ℝ)
    (v0 : E)
    (hγ : ∀ k, estimatingSequenceCurvature μ γ0 α (k + 1) ≠ 0)
    (k : ℕ) (x : E) :
    strongConvexEstimatingFunction μ f
        (quadraticallyRegularizedObjective (fun _ ↦ φ0Star) γ0 v0)
        y α k x =
      estimatingSequenceValue f α y μ φ0Star γ0 v0 k +
        (estimatingSequenceCurvature μ γ0 α k / 2) *
          ‖x - estimatingSequenceCenter f α y μ γ0 v0 k‖ ^ (2 : ℕ) := by
  simpa [quadraticallyRegularizedObjective_apply] using
    congrFun
      (estimatingSequence_eq_canonicalQuadratic f α y μ φ0Star γ0 v0 hγ k)
      x

end

end
