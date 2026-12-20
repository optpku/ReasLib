/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import ReasLib.Analysis.Convex.QuadraticRegularization
public import ReasLib.Optimization.EstimatingWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimating sequences and objective gaps

An estimating sequence bounds each model by the affine interpolation of the
objective and the initial model, with a nonnegative weight tending to zero.
If the iterate value is at most the attained model minimum, the objective gap
is bounded by that weight times the initial model gap at a minimizer. This
gives convergence of the objective values and an explicit bound for a
quadratic initial model. The affine update lemma derives the model bound by
interpolating the previous model with a lower bound for the objective.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 2.
-/

public section

open AffineMap

section

variable
    {X : Type*}
    {f : X → ℝ}
    {phi : ℕ → X → ℝ}
    {lam : ℕ → ℝ}

variable
    (xStar : X)
    (phiStar : ℕ → ℝ)
    (x : ℕ → X)

/-- Let `xStar` be a global minimizer of a real-valued function `f` on an arbitrary domain.
If each model `phi k` is bounded above by the affine interpolation
`lineMap f (phi 0) (lam k)` and each iterate value `f (x k)` is at most the attained model
minimum `phiStar k`, the optimality gap at stage `k` lies in the closed interval from zero to
`lam k * (phi 0 xStar - f xStar)`. -/
-- Proof sketch: use `IsMinOn f Set.univ xStar` to obtain `f xStar ≤ f (x k)`, giving the lower
-- endpoint of the interval. For the upper endpoint, combine the hypothesis `f (x k) ≤ phiStar k`
-- with the fact that `phiStar k` is the minimum value of `phi k`, use the estimating-sequence
-- upper bound `phi k ≤ lineMap f (phi 0) (lam k)`, and then evaluate that affine model at
-- `xStar`.
theorem estimatingSequence_gap_mem_Icc
    (hmin : IsMinOn f Set.univ xStar)
    (hphiUpper : ∀ k, phi k ≤ lineMap f (phi 0) (lam k))
    (hphiStar : ∀ k, IsLeast (Set.range (phi k)) (phiStar k))
    (hx : ∀ k, f (x k) ≤ phiStar k)
    (k : ℕ) :
    f (x k) - f xStar ∈ Set.Icc 0 (lam k * (phi 0 xStar - f xStar)) := by
  have hmin_le : ∀ y, f xStar ≤ f y := isMinOn_univ_iff.mp hmin
  -- The minimizer property of `xStar` gives the lower endpoint `0 ≤ f (x k) - f xStar`.
  have hLower : 0 ≤ f (x k) - f xStar := by
    exact sub_nonneg.mpr (hmin_le (x k))
  -- Evaluate the minimum value of `phi k` at `xStar`, then compare with the affine upper model.
  have hphi_at_minimizer : phiStar k ≤ phi k xStar := by
    exact (hphiStar k).2 ⟨xStar, rfl⟩
  have hphi_line : phiStar k ≤ lineMap f (phi 0) (lam k) xStar := by
    exact le_trans hphi_at_minimizer (hphiUpper k xStar)
  -- Rewrite the affine model at `xStar` into the textbook convex combination.
  have hx' : f (x k) ≤ lineMap f (phi 0) (lam k) xStar := by
    exact le_trans (hx k) hphi_line
  have hx'' : f (x k) ≤ (1 - lam k) * f xStar + lam k * phi 0 xStar := by
    simpa only [lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hx'
  have hUpper : f (x k) - f xStar ≤ lam k * (phi 0 xStar - f xStar) := by
    linarith
  exact ⟨hLower, hUpper⟩

namespace ReasLib.Optimization.EstimatingSequence

/-- If `xStar` globally minimizes `f`, each model `phi k` is bounded above by
`lineMap f (phi 0) (lam k)`, and each iterate value is at most the attained model minimum
`phiStar k`, then the optimality gap tends to zero whenever the coefficients `lam` tend to zero. -/
-- Proof sketch: the previous interval estimate gives
-- `0 ≤ f (x k) - f xStar ≤ lam k * (phi 0 xStar - f xStar)` for every `k`. Since `lam k → 0`,
-- the right-hand side tends to `0`, and the squeeze theorem yields convergence of the gap to `0`.
theorem gap_tendsto_zero
    (hmin : IsMinOn f Set.univ xStar)
    (hLam : Filter.Tendsto lam Filter.atTop (nhds 0))
    (hphiUpper : ∀ k, phi k ≤ lineMap f (phi 0) (lam k))
    (hphiStar : ∀ k, IsLeast (Set.range (phi k)) (phiStar k))
    (hx : ∀ k, f (x k) ≤ phiStar k) :
    Filter.Tendsto (fun k ↦ f (x k) - f xStar) Filter.atTop (nhds 0) := by
  -- Reuse the interval estimate to get a pointwise squeeze between `0` and the scaled model gap.
  have hgap :
      ∀ k, f (x k) - f xStar ∈ Set.Icc 0 (lam k * (phi 0 xStar - f xStar)) := fun k ↦
        estimatingSequence_gap_mem_Icc xStar phiStar x hmin hphiUpper hphiStar hx k
  -- The upper endpoint tends to `0` because it is a constant multiple of `lam k`.
  have hUpperT :
      Filter.Tendsto
        (fun k ↦ lam k * (phi 0 xStar - f xStar))
        Filter.atTop
        (nhds 0) := by
    simpa using hLam.mul_const (phi 0 xStar - f xStar)
  -- Apply the squeeze theorem with lower bound `0`.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpperT ?_ ?_
  · intro k
    exact (hgap k).1
  · intro k
    exact (hgap k).2

end ReasLib.Optimization.EstimatingSequence

end

namespace ReasLib.Optimization.EstimatingSequence

/-- If each lower model `m k` lies below `f` and each stage interpolates the preceding
stage with `m k` at a coefficient `α k ∈ [0, 1]`, then each stage lies below the affine
interpolation of `f` and the initial stage with weight `estimatingWeight α k`. -/
theorem upper_bound_of_lineMap_succ
    {X : Type*} {f : X → ℝ} {φ m : ℕ → X → ℝ} {α : ℕ → ℝ}
    (hm : ∀ k, m k ≤ f)
    (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1)
    (hstep : ∀ k, φ (k + 1) = lineMap (φ k) (m k) (α k)) :
    ∀ k, φ k ≤ lineMap f (φ 0) (estimatingWeight α k) := by
  intro k
  induction k with
  | zero =>
      intro x
      simp [estimatingWeight, lineMap_apply_module]
  | succ k ih =>
      intro x
      have hk := ih x
      simp only [lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
      rw [hstep k]
      simp only [lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        (1 - α k) * φ k x + α k * m k x ≤
            (1 - α k) * ((1 - estimatingWeight α k) * f x +
              estimatingWeight α k * φ 0 x) + α k * f x :=
          add_le_add
            (mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr (hα k).2))
            (mul_le_mul_of_nonneg_left (hm k x) (hα k).1)
        _ = (1 - estimatingWeight α (k + 1)) * f x +
              estimatingWeight α (k + 1) * φ 0 x := by
          rw [estimatingWeight]
          ring

end ReasLib.Optimization.EstimatingSequence

universe u

section

open ReasLib.Optimization

variable {E : Type u} [NormedAddCommGroup E]

/-- Suppose `xStar` globally minimizes `f`, each model `φₖ` lies below the affine interpolation
of `f` and `φ₀` with weight `λₖ`, and each value `f(xₖ)` is at most the attained minimum of `φₖ`.
If `φ₀(z) = f(x₀) + (γ₀ / 2) ‖z - x₀‖²`, then `f(xₖ) - f(xStar)` is at most
`λₖ * (f(x₀) - f(xStar) + (γ₀ / 2) ‖x₀ - xStar‖²)`. The weights satisfy `λ₀ = 1` and
`λₖ₊₁ = (1 - αₖ) λₖ`, so `λₖ = ∏_{i=0}^{k-1} (1 - αᵢ)`. -/
-- Proof sketch: use `hφmin k` and `hfx k` to get
-- `f (x k) ≤ φStar k ≤ φ k xStar`. Apply the owner gap theorem
-- `estimatingSequence_gap_mem_Icc` with `λ_k = estimatingWeight α k`, use the function-space upper
-- bound `hφupper`, and then evaluate the owner initial quadratic model from `hφ0` at `xStar`
-- using `quadraticallyRegularizedObjective_apply`. Since `xStar` minimizes `f`, simplify the
-- resulting interval upper endpoint to the displayed bound. The product formula for `λₖ` is
-- provided by `estimatingWeight_eq_prod`.
theorem estimating_sequence_suboptimality_le
    (f : E → ℝ)
    (x : ℕ → E)
    (φ : ℕ → E → ℝ)
    (φStar : ℕ → ℝ)
    (α : ℕ → ℝ)
    (xStar : E)
    (hxStar : IsMinOn f Set.univ xStar)
    (γ0 : ℝ)
    (hfx : ∀ k : ℕ, f (x k) ≤ φStar k)
    (hφmin : ∀ k : ℕ, IsLeast (Set.range (φ k)) (φStar k))
    (hφupper : ∀ k : ℕ, φ k ≤ lineMap f (φ 0) (estimatingWeight α k))
    (hφ0 : φ 0 = quadraticallyRegularizedObjective (fun _ ↦ f (x 0)) γ0 (x 0))
    (k : ℕ) :
    f (x k) - f xStar ≤
      estimatingWeight α k *
        (f (x 0) - f xStar + (γ0 / 2) * ‖x 0 - xStar‖ ^ (2 : ℕ)) := by
  -- Control the stagewise gap by the initial-model gap at `xStar`.
  have hgap :
      f (x k) - f xStar ∈
        Set.Icc 0 (estimatingWeight α k * (φ 0 xStar - f xStar)) := by
    exact estimatingSequence_gap_mem_Icc xStar φStar x hxStar hφupper hφmin hfx k
  -- Rewrite the initial-model gap using the explicit quadratic formula for `φ₀`.
  have hInitial :
      φ 0 xStar - f xStar =
        f (x 0) - f xStar + (γ0 / 2) * ‖x 0 - xStar‖ ^ (2 : ℕ) := by
    have hφ0_at_xStar :
        φ 0 xStar =
          quadraticallyRegularizedObjective (fun _ ↦ f (x 0)) γ0 (x 0) xStar := by
      exact congrFun hφ0 xStar
    calc
      φ 0 xStar - f xStar
          = quadraticallyRegularizedObjective (fun _ ↦ f (x 0)) γ0 (x 0) xStar - f xStar := by
              rw [hφ0_at_xStar]
      _ = (f (x 0) + (γ0 / 2) * ‖xStar - x 0‖ ^ (2 : ℕ)) - f xStar := by
              rw [quadraticallyRegularizedObjective_apply]
      _ = f (x 0) - f xStar + (γ0 / 2) * ‖xStar - x 0‖ ^ (2 : ℕ) := by
              ring
      _ = f (x 0) - f xStar + (γ0 / 2) * ‖x 0 - xStar‖ ^ (2 : ℕ) := by
              rw [norm_sub_rev]
  -- Extract the upper endpoint from the interval estimate and substitute the rewritten model gap.
  simpa [hInitial] using hgap.2

end

/-- A pair of sequences `φₖ : X → ℝ` and `λₖ ∈ [0, ∞)` is an estimating
sequence for `f` when `λₖ → 0` and each model `φₖ` satisfies the upper estimate
`φₖ(x) ≤ (1 - λₖ) f(x) + λₖ φ₀(x)` for every `k` and every `x`. -/
@[expose] def IsEstimatingSequence
    {X : Type u}
    (f : X → ℝ)
    (φ : ℕ → X → ℝ)
    (lam : ℕ → NNReal) : Prop :=
  Filter.Tendsto lam Filter.atTop (nhds 0) ∧
    ∀ k : ℕ,
      φ k ≤ lineMap f (φ 0) (lam k : ℝ)

namespace IsEstimatingSequence

variable {X : Type u} {f : X → ℝ} {φ : ℕ → X → ℝ} {lam : ℕ → NNReal}

section Core

/-- An estimating sequence has coefficient sequence converging to `0`. -/
theorem tendsto_zero (h : IsEstimatingSequence f φ lam) :
    Filter.Tendsto lam Filter.atTop (nhds 0) :=
  h.1

/-- An estimating sequence is bounded above by the canonical function-space line map from `f` to
`φ₀` at every index. -/
theorem upper_bound
    (h : IsEstimatingSequence f φ lam) (k : ℕ) :
    φ k ≤ lineMap f (φ 0) (lam k : ℝ) :=
  h.2 k

/-- Evaluating the function-space upper bound recovers the textbook pointwise inequality. -/
theorem upper_bound_apply
    (h : IsEstimatingSequence f φ lam) (k : ℕ) (x : X) :
    φ k x ≤ (1 - (lam k : ℝ)) * f x + (lam k : ℝ) * φ 0 x := by
  simpa only [lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h.upper_bound k x

end Core

section Gap

/-- If `xStar` globally minimizes `f` and each iterate value is at most the attained minimum of
its estimating model, then the optimality gap at stage `k` lies in the closed interval
from zero to `(lam k : ℝ) * (φ 0 xStar - f xStar)`. -/
theorem gap_mem_Icc
    (h : IsEstimatingSequence f φ lam)
    (xStar : X)
    (hmin : IsMinOn f Set.univ xStar)
    (phiStar : ℕ → ℝ)
    (hphiStar : ∀ k, IsLeast (Set.range (φ k)) (phiStar k))
    (x : ℕ → X)
    (hx : ∀ k, f (x k) ≤ phiStar k)
    (k : ℕ) :
    f (x k) - f xStar ∈ Set.Icc 0 ((lam k : ℝ) * (φ 0 xStar - f xStar)) := by
  exact estimatingSequence_gap_mem_Icc xStar phiStar x hmin h.upper_bound hphiStar hx k

/-- If `xStar` globally minimizes `f` and each iterate value is at most the attained minimum of
its estimating model, then the optimality gap converges to zero. -/
theorem gap_tendsto_zero
    (h : IsEstimatingSequence f φ lam)
    (xStar : X)
    (hmin : IsMinOn f Set.univ xStar)
    (phiStar : ℕ → ℝ)
    (hphiStar : ∀ k, IsLeast (Set.range (φ k)) (phiStar k))
    (x : ℕ → X)
    (hx : ∀ k, f (x k) ≤ phiStar k) :
    Filter.Tendsto (fun k ↦ f (x k) - f xStar) Filter.atTop (nhds 0) := by
  have hLam : Filter.Tendsto (fun k ↦ (lam k : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [NNReal.coe_zero] using NNReal.tendsto_coe.2 h.tendsto_zero
  exact ReasLib.Optimization.EstimatingSequence.gap_tendsto_zero xStar phiStar x hmin
    hLam h.upper_bound hphiStar hx

end Gap

end IsEstimatingSequence
