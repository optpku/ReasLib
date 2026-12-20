/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.AlternatingMinimization.Scheme
public import ReasLib.Optimization.Problems.AlternatingMinimization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Objective gap bound for convex alternating minimization

For a finite-block convex composite objective, the convex rate assumptions
supply a positive radius bounding the distance from the initial sublevel
set to every minimizer. The theorem applies an assumed estimate for every
admissible radius to this one radius.

For every iteration `k ≥ 2`, the resulting bound is the maximum of a
geometrically decaying multiple of the initial gap and a term proportional
to `L_f p^2 R^2 / (k - 1)` for `p` blocks.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 14.
-/

public section

universe u

variable {p : ℕ} {Ei : Fin p → Type u}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, NormedSpace ℝ (Ei i)]
variable {f : ((i : Fin p) → Ei i) → ℝ} {g : ∀ i : Fin p, Ei i → EReal}
variable {XStar : Set ((i : Fin p) → Ei i)} {FOpt : ℝ} {Lf : NNReal}
variable [IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf]

/-- For a finite-block convex alternating-minimization problem with objective
`F(x) = f(x) + ∑ i, g_i(x_i)`, suppose `x` is an alternating-minimization trajectory and
the stated objective-gap bound holds for every positive radius controlling the distance
from the initial sublevel set to each minimizer. Then one such radius `R` exists and gives,
for every `k ≥ 2`, the bound
`F(x^k) - F_opt ≤ max {((1 / 2)^((k - 1) / 2)) (F(x^0) - F_opt), 8 L_f p^2 R^2 / (k - 1)}`. -/
theorem alternating_minimization_objective_gap_le_max_geometric_or_sublinear
    (x : ℕ → (i : Fin p) → Ei i)
    (htraj : is_alternating_minimization_trajectory (f.toEReal + separableSum g) x)
    (hExplicitRadiusRate :
      ∀ (R : PosReal),
        (∀ ⦃y xStar : (i : Fin p) → Ei i⦄,
          (f.toEReal + separableSum g) y ≤ (f.toEReal + separableSum g) (x 0) →
          xStar ∈ XStar →
          ‖y - xStar‖ ≤ (R : ℝ)) →
        ∀ k : ℕ,
          2 ≤ k →
            ((f.toEReal + separableSum g) (x k)).toReal - FOpt ≤
              max
                (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) *
                  (((f.toEReal + separableSum g) (x 0)).toReal - FOpt))
                ((8 * (Lf : ℝ) * (p : ℝ) ^ (2 : ℕ) * (R : ℝ) ^ (2 : ℕ)) /
                  ((k - 1 : ℕ) : ℝ))) :
    ∃ R : PosReal,
      (∀ ⦃y xStar : (i : Fin p) → Ei i⦄,
        (f.toEReal + separableSum g) y ≤ (f.toEReal + separableSum g) (x 0) →
        xStar ∈ XStar →
        ‖y - xStar‖ ≤ (R : ℝ)) ∧
      ∀ k : ℕ,
        2 ≤ k →
          ((f.toEReal + separableSum g) (x k)).toReal - FOpt ≤
            max
              (((1 / 2 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2)) *
                (((f.toEReal + separableSum g) (x 0)).toReal - FOpt))
              ((8 * (Lf : ℝ) * (p : ℝ) ^ (2 : ℕ) * (R : ℝ) ^ (2 : ℕ)) /
                ((k - 1 : ℕ) : ℝ)) := by
  let F := f.toEReal + separableSum g
  -- Choose a positive level once, then use its radius for every iteration.
  let α : PosReal := ⟨max (F (x 0)).toReal 1, by
    change 0 < max (F (x 0)).toReal 1
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩
  have hx0_dom : x 0 ∈ effective_domain F := is_alternating_minimization_trajectory_zero htraj
  have hx0_top : F (x 0) ≠ ⊤ := (mem_effective_domain.mp hx0_dom).ne
  have hproblem : IsAlternatingMinimizationConvexRateProblem f g XStar FOpt Lf := inferInstance
  have hx0_le_α : F (x 0) ≤ ((α : ℝ) : EReal) := by
    calc
      F (x 0) ≤ (((F (x 0)).toReal : ℝ) : EReal) := EReal.le_coe_toReal hx0_top
      _ ≤ ((α : ℝ) : EReal) := by
        exact_mod_cast (le_max_left (F (x 0)).toReal (1 : ℝ))
  rcases hproblem.bounded_initial_sublevel_distance_to_each_optimal_point hx0_le_α with ⟨R, hR⟩
  have hR' :
      ∀ ⦃y xStar : (i : Fin p) → Ei i⦄,
        F y ≤ F (x 0) → xStar ∈ XStar → ‖y - xStar‖ ≤ (R : ℝ) :=
    fun {_ _} hy hxStar ↦ hR hy hxStar
  refine ⟨R, hR', ?_⟩
  intro k hk
  exact hExplicitRadiusRate R hR' k hk
