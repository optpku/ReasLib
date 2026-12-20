/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.LineSearch.DescentPair
import ReasLib.Order.Sublevel
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith

/-!
# Backtracking along negative-curvature paths

The search samples the quadratic path `x + a • d + a² • s` at geometrically
decreasing step lengths. Its sufficient-decrease test uses the gradient
paired with the quadratic direction and the Hessian quadratic form in the
linear direction. With descent pairs, accepting the first passing trial
makes the objective values nonincreasing and keeps the iterates in the
initial sublevel set within the domain.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 3.
-/

public section

noncomputable section

open scoped Gradient InnerProduct

section

variable {E : Type*}

/-- The weak sublevel of `f` at `f x₀` restricted to `D`. -/
@[expose]
def negativeCurvatureLevelSet (D : Set E) (f : E → ℝ) (x₀ : E) : Set E :=
  D ∩ f ⁻¹' Set.Iic (f x₀)

/-- Membership in the restricted initial sublevel requires membership in `D` and
objective value at most `f x₀`. -/
@[simp] theorem mem_negativeCurvatureLevelSet_iff {D : Set E} {f : E → ℝ} {x₀ z : E} :
    z ∈ negativeCurvatureLevelSet D f x₀ ↔ z ∈ D ∧ f z ≤ f x₀ :=
  and_congr Iff.rfl mem_levelSet_iff

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic search path `x + a • d + a² • s` for negative-curvature line searches. -/
@[expose]
def negativeCurvatureSearchPath (x s d : E) (a : ℝ) : E :=
  x + a • d + a ^ (2 : ℕ) • s

/-- The geometric trial point samples the quadratic search path at step length `γ ^ i`. -/
abbrev LineSearch.quadraticTrialPoint (x s d : E) (γ : ℝ) (i : ℕ) : E :=
  negativeCurvatureSearchPath x s d (γ ^ i)

/-- The trial point at exponent `i` evaluates the quadratic path at step length `γ ^ i`. -/
@[simp] theorem LineSearch.quadraticTrialPoint_eq_searchPath
    (x s d : E) (γ : ℝ) (i : ℕ) :
    LineSearch.quadraticTrialPoint x s d γ i =
      negativeCurvatureSearchPath x s d (γ ^ i) :=
  rfl

/-- The quadratic search path can be written as a straight
step from `x` in the perturbed direction `d + a • s`. -/
lemma LineSearch.quadraticPath_eq_perturbedRay
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x s d : E) (a : ℝ) :
    negativeCurvatureSearchPath x s d a = x + a • (d + a • s) := by
  calc
    negativeCurvatureSearchPath x s d a = x + a • d + a ^ (2 : ℕ) • s := rfl
    _ = x + (a • d + a • (a • s)) := by
      simp [pow_two, smul_smul, add_assoc]
    _ = x + a • (d + a • s) := by
      simp [smul_add]

end

section NegativeCurvatureDirectionMethod

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A quadratic negative-curvature line-search run starts at `x₀` with `ρ, γ ∈ (0, 1)`. Each
successor is the geometric trial at the accepted exponent, which satisfies sufficient decrease,
while every smaller exponent fails the test strictly. -/
@[expose]
def IsNegativeCurvatureLineSearchSequence
    (f : E → ℝ) (x s d : ℕ → E) (backtrackingExponent : ℕ → ℕ)
    (x₀ : E) (ρ γ : ℝ) : Prop :=
  ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
    γ ∈ Set.Ioo (0 : ℝ) 1 ∧
    x 0 = x₀ ∧
    ∀ k,
      x (k + 1) =
        LineSearch.quadraticTrialPoint (x k) (s k) (d k) γ (backtrackingExponent k) ∧
        f (x (k + 1)) ≤
          f (x k) + ρ * (γ ^ (2 * backtrackingExponent k : ℕ)) *
            (inner ℝ (s k) (gradient f (x k)) +
              (1 / 2 : ℝ) * hessianQuadraticAt f (x k) (d k)) ∧
        ∀ j < backtrackingExponent k,
          f (LineSearch.quadraticTrialPoint (x k) (s k) (d k) γ j) >
            f (x k) + ρ * (γ ^ (2 * j : ℕ)) *
              (inner ℝ (s k) (gradient f (x k)) +
                (1 / 2 : ℝ) * hessianQuadraticAt f (x k) (d k))

/-- A run is characterized by its parameter bounds, initial point, quadratic updates,
sufficient decrease at the accepted exponents, and strict rejection of every smaller exponent. -/
theorem IsNegativeCurvatureLineSearchSequence.iff
    (f : E → ℝ) (x s d : ℕ → E) (backtrackingExponent : ℕ → ℕ)
    (x₀ : E) (ρ γ : ℝ) :
    IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ ↔
      ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
        γ ∈ Set.Ioo (0 : ℝ) 1 ∧
        x 0 = x₀ ∧
        ∀ k,
          x (k + 1) =
            LineSearch.quadraticTrialPoint (x k) (s k) (d k) γ (backtrackingExponent k) ∧
            f (x (k + 1)) ≤
              f (x k) + ρ * (γ ^ (2 * backtrackingExponent k : ℕ)) *
                (inner ℝ (s k) (gradient f (x k)) +
                  (1 / 2 : ℝ) * hessianQuadraticAt f (x k) (d k)) ∧
            ∀ j < backtrackingExponent k,
              f (LineSearch.quadraticTrialPoint (x k) (s k) (d k) γ j) >
                f (x k) + ρ * (γ ^ (2 * j : ℕ)) *
                    (inner ℝ (s k) (gradient f (x k)) +
                      (1 / 2 : ℝ) * hessianQuadraticAt f (x k) (d k)) :=
  Iff.rfl

namespace IsNegativeCurvatureLineSearchSequence

/-- A quadratic backtracking run starts at the prescribed initial point `x₀`. -/
theorem start_eq {f : E → ℝ} {x s d : ℕ → E} {backtrackingExponent : ℕ → ℕ}
    {x₀ : E} {ρ γ : ℝ}
    (h : IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ) :
    x 0 = x₀ := by
  rcases h with ⟨_, _, hx₀, _⟩
  exact hx₀

end IsNegativeCurvatureLineSearchSequence

variable (D : Set E) (f : E → ℝ) (x s d : ℕ → E) (backtrackingExponent : ℕ → ℕ)
  (x₀ : E) (ρ γ : ℝ)

/-- The accepted sufficient-decrease step never increases the
objective value. -/
private lemma negativeCurvature_objective_step_le
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hDescentPair : ∀ k, IsDescentPairAt f (x k) (s k) (d k))
    (k : ℕ) :
    f (x (k + 1)) ≤ f (x k) := by
  rcases hLineSearch with ⟨hρ, hγ, _, hstep⟩
  rcases hstep k with ⟨_, haccept, _⟩
  have hmodel_nonpos :
      inner ℝ (s k) (gradient f (x k)) +
          (1 / 2 : ℝ) * hessianQuadraticAt f (x k) (d k) ≤
        0 := by
    -- Both pieces of the model term are nonpositive for a descent pair.
    have hleft_nonpos :
        inner ℝ (s k) (gradient f (x k)) ≤ 0 :=
      IsDescentPairAt.inner_left_nonpos (hDescentPair k)
    have hcurv_nonpos :
        hessianQuadraticAt f (x k) (d k) ≤ 0 :=
      IsDescentPairAt.hessianQuadratic_nonpos (hDescentPair k)
    nlinarith
  have hscale_nonneg :
      0 ≤ ρ * (γ ^ (2 * backtrackingExponent k : ℕ)) := by
    -- The backtracking parameters lie in `(0,1)`, so the scaling factor is nonnegative.
    exact mul_nonneg (le_of_lt hρ.1) (pow_nonneg (le_of_lt hγ.1) _)
  have hdrop_nonpos :
      ρ * (γ ^ (2 * backtrackingExponent k : ℕ)) *
          (inner ℝ (s k) (gradient f (x k)) +
            (1 / 2 : ℝ) * hessianQuadraticAt f (x k) (d k)) ≤
        0 := by
    exact mul_nonpos_of_nonneg_of_nonpos hscale_nonneg hmodel_nonpos
  -- The accepted decrease inequality plus the nonpositive model term gives monotonicity.
  linarith

/-- If all iterates lie in `D` and each direction pair is a descent pair, every iterate
belongs to the restricted weak sublevel at the initial objective value. -/
lemma negativeCurvature_iterates_mem_levelSet
    (hx_mem : ∀ k, x k ∈ D)
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hDescentPair : ∀ k, IsDescentPairAt f (x k) (s k) (d k)) :
    ∀ k, x k ∈ negativeCurvatureLevelSet D f x₀ := by
  intro k
  induction k with
  | zero =>
      -- The starting iterate is `x₀`, so it belongs to its own level set.
      exact ⟨hx_mem 0, by
        simp [IsNegativeCurvatureLineSearchSequence.start_eq (h := hLineSearch)]⟩
  | succ k hk =>
      -- Monotonicity propagates the level-set bound from step `k` to step `k + 1`.
      exact ⟨hx_mem (k + 1), le_trans
        (negativeCurvature_objective_step_le
          (f := f) (x := x) (s := s) (d := d)
          (backtrackingExponent := backtrackingExponent) (x₀ := x₀) (ρ := ρ) (γ := γ)
          hLineSearch hDescentPair k)
        hk.2⟩

/-- The objective values of a quadratic backtracking run with descent pairs are antitone. -/
lemma IsNegativeCurvatureLineSearchSequence.objective_antitone
    (hLineSearch :
      IsNegativeCurvatureLineSearchSequence f x s d backtrackingExponent x₀ ρ γ)
    (hDescentPair : ∀ k, IsDescentPairAt f (x k) (s k) (d k)) :
    Antitone (fun k : ℕ ↦ f (x k)) := by
  -- One-step decrease upgrades to antitonicity on `ℕ`.
  refine antitone_nat_of_succ_le fun k ↦ ?_
  exact negativeCurvature_objective_step_le
    (f := f) (x := x) (s := s) (d := d)
    (backtrackingExponent := backtrackingExponent) (x₀ := x₀) (ρ := ρ) (γ := γ)
    hLineSearch hDescentPair k

end NegativeCurvatureDirectionMethod
