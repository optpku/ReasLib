/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation
public import ReasLib.Optimization.LineSearch.Profile
public import ReasLib.Optimization.LineSearch.Wolfe
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weak Wolfe–Powell steps for a quartic objective

The objective is `x₁^4 + x₁^2 + x₂^2`, restricted to the line from `(1, 1)`
in direction `(-3, -1)`. With sufficient-decrease parameter `1 / 10` and
curvature parameter `1 / 2`, the step `1 / 2` meets both weak Wolfe–Powell
inequalities and reaches `(-1 / 2, 1 / 2)`. The unit step fails sufficient
decrease, and the step `1 / 10` fails weak curvature.
-/

public section

noncomputable section

namespace LineSearch.QuarticWolfe

/-- The objective `f(x) = x₁^4 + x₁^2 + x₂^2` on the Euclidean plane. -/
@[expose]
def objective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ (4 : ℕ) + (x 0) ^ (2 : ℕ) + (x 1) ^ (2 : ℕ)

/-- The starting point `(1, 1)` of the quartic line search. -/
@[expose]
def start : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(1 : ℝ), 1]

/-- The search direction `(-3, -1)` for the quartic objective. -/
@[expose]
def direction : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(-3 : ℝ), -1]

/-- The one-dimensional line-search profile `α ↦ objective (start + α • direction)`. -/
@[expose]
def profile : ℝ → ℝ :=
  LineSearch.profile objective start direction

/-- The explicit derivative `φ'(α) = 324 α^3 - 324 α^2 + 128 α - 20`
of the quartic line-search profile. -/
@[expose]
def slope : ℝ → ℝ :=
  fun α ↦ 324 * α ^ (3 : ℕ) - 324 * α ^ (2 : ℕ) + 128 * α - 20

/-- The update point `(-1 / 2, 1 / 2)` reached by the accepted Wolfe–Powell half-step. -/
@[expose]
def nextPoint : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(-(1 / 2 : ℝ)), 1 / 2]

/-- The search ray from `(1, 1)` in direction `(-3, -1)` has coordinates
`(1 - 3 α, 1 - α)` at steplength `α`. -/
lemma ray_eq (α : ℝ) :
    start + α • direction =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(1 - 3 * α : ℝ), 1 - α] := by
  -- Read the search ray coordinatewise so later Wolfe checks reduce to scalar arithmetic.
  ext i
  fin_cases i <;>
    simp [start, direction] <;>
    ring

/-- The line-search profile is the scalar quartic obtained by substituting the ray coordinates
into `f(x₁, x₂) = x₁^4 + x₁^2 + x₂^2`. -/
lemma profile_apply (α : ℝ) :
    profile α =
      (1 - 3 * α) ^ (4 : ℕ) + (1 - 3 * α) ^ (2 : ℕ) + (1 - α) ^ (2 : ℕ) := by
  -- Rewrite `φ(α)` using the coordinates of the search ray.
  rw [profile, LineSearch.profile_apply, objective, ray_eq α]
  simp

/-- The half-step along the search direction lands at `(-1 / 2, 1 / 2)`. -/
lemma half_step_eq :
    start + (1 / 2 : ℝ) • direction =
      nextPoint := by
  -- Convert the half-step to coordinates and compare with the recorded next point.
  rw [ray_eq (1 / 2 : ℝ)]
  ext i
  fin_cases i <;> norm_num [nextPoint]

/-- The half-step `α = 1 / 2` satisfies the weak Wolfe–Powell rule with
`ρ = 1 / 10` and `σ = 1 / 2` and gives the update point `(-1 / 2, 1 / 2)`. -/
theorem half_wolfe_and_update :
    WolfePowellCondition profile slope
        (1 / 10 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) ∧
      start +
          (1 / 2 : ℝ) • direction =
        nextPoint := by
  -- Verify the Wolfe inequalities on the scalar profile at `α = 1 / 2`.
  refine ⟨?_, half_step_eq⟩
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · -- The Wolfe parameters are admissible `ρ = 1 / 10 < σ = 1 / 2 < 1`.
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  · -- The sufficient-decrease inequality becomes a rational comparison after profiling `φ`.
    rw [profile_apply (1 / 2 : ℝ), profile_apply (0 : ℝ)]
    norm_num [slope]
  · -- The curvature inequality uses only the explicit derivative values at `0` and `1 / 2`.
    norm_num [slope]

/-- The trial steplength `α = 1` fails Armijo sufficient decrease and therefore fails the weak
Wolfe–Powell rule for the quartic profile with `ρ = 1 / 10` and `σ = 1 / 2`. -/
theorem one_not_wolfe :
    ¬ WolfePowellCondition profile slope
        (1 / 10 : ℝ) (1 / 2 : ℝ) (1 : ℝ) := by
  -- Expand the Wolfe rule so it suffices to refute the failing sufficient-decrease inequality.
  rw [wolfePowellCondition_iff]
  intro hWolfe
  rcases hWolfe with ⟨_, _, hDecrease, _⟩
  -- On the concrete profile, the Armijo inequality at `α = 1` reduces to `21 ≤ 1`, which is false.
  rw [profile_apply (1 : ℝ), profile_apply (0 : ℝ)] at hDecrease
  norm_num [slope] at hDecrease

/-- The trial steplength `α = 1 / 2` satisfies the weak Wolfe–Powell rule for the quartic
profile with `ρ = 1 / 10` and `σ = 1 / 2`. -/
theorem half_wolfe :
    WolfePowellCondition profile slope
        (1 / 10 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := by
  exact half_wolfe_and_update.1

/-- The trial steplength `α = 1 / 10` fails weak curvature and therefore fails the weak
Wolfe–Powell rule for the quartic profile with `ρ = 1 / 10` and `σ = 1 / 2`. -/
theorem tenth_not_wolfe :
    ¬ WolfePowellCondition profile slope
        (1 / 10 : ℝ) (1 / 2 : ℝ) (1 / 10 : ℝ) := by
  -- Expand the Wolfe rule and isolate the curvature inequality, which is the failing clause.
  rw [wolfePowellCondition_iff]
  intro hWolfe
  rcases hWolfe with ⟨_, _, _, hCurvature⟩
  -- The derivative values give `-10 ≤ -2529 / 250`, contradicting the curvature requirement.
  norm_num [slope] at hCurvature

end LineSearch.QuarticWolfe
