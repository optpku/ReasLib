/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import ReasLib.Analysis.Convex.EuclideanSubdifferential

/-!
# Projected subgradient method

Starting from a feasible point, each iteration subtracts a step-size multiple
of the chosen direction and takes the metric projection onto the nonempty
closed convex feasible set. The iterates are available both as points of the
feasible set and as vectors in the ambient Hilbert space. An admissible run
uses positive step sizes and a subgradient of the objective at every iterate.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section
universe u
noncomputable section
section
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Algorithm generating feasible projected subgradient iterates from a feasible initial point. -/
def projected_subgradient_method (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) : ℕ → C
  | 0 => x0
  | k + 1 =>
      let xk := projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k
      metricProjection C hC_nonempty hC_closed hC_convex ((xk : E) - t k • g k xk)

/-- Ambient-space view of the feasible projected subgradient iterates. -/
abbrev projected_subgradient_method_iterate (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) : ℕ → E :=
  fun k ↦ projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k

/-- Admissibility requires subgradient membership at every iterate and positive stepsizes. -/
def projected_subgradient_method_is_admissible (f : E → ℝ) (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) : Prop :=
  ∀ k, g k (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k) ∈
      euclideanSubdifferentialAt f (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k) ∧ 0 < t k

/-- The projected-subgradient sequence starts at the prescribed feasible initial point. -/
theorem projected_subgradient_method_zero (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) :
    projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 0 = x0 := by rfl

/-- One step applies metric projection to the current iterate minus its subgradient step. -/
theorem projected_subgradient_method_succ (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) (k : ℕ) :
    projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 (k + 1) =
      metricProjection C hC_nonempty hC_closed hC_convex
        ((projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k : E) -
          t k • g k (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k)) := by rfl

/-- The ambient iterate starts at the prescribed initial point. -/
@[simp] theorem projected_subgradient_method_iterate_zero (C : Set E) (hC_nonempty : C.Nonempty)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C) (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) :
    projected_subgradient_method_iterate C hC_nonempty hC_closed hC_convex g t x0 0 = x0 := by rfl

/-- One ambient iterate step is the projected update in the ambient space. -/
theorem projected_subgradient_method_iterate_succ (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
    (hC_convex : Convex ℝ C) (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) (k : ℕ) :
    projected_subgradient_method_iterate C hC_nonempty hC_closed hC_convex g t x0 (k + 1) =
      metricProjection C hC_nonempty hC_closed hC_convex
        (projected_subgradient_method_iterate C hC_nonempty hC_closed hC_convex g t x0 k -
          t k • g k (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k)) := by rfl

/-- Admissibility implies each selected direction is a Euclidean subgradient at its iterate. -/
theorem projected_subgradient_method_subgradient_mem {f : E → ℝ} {C : Set E} {hC_nonempty : C.Nonempty}
    {hC_closed : IsClosed C} {hC_convex : Convex ℝ C} {g : ℕ → C → E} {t : ℕ → ℝ} {x0 : C}
    (h : projected_subgradient_method_is_admissible f C hC_nonempty hC_closed hC_convex g t x0) (k : ℕ) :
    g k (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k) ∈
      euclideanSubdifferentialAt f (projected_subgradient_method C hC_nonempty hC_closed hC_convex g t x0 k) := by
  exact (h k).1

/-- Admissibility implies strict positivity of every stepsize. -/
theorem projected_subgradient_method_stepsize_pos {f : E → ℝ} {C : Set E} {hC_nonempty : C.Nonempty}
    {hC_closed : IsClosed C} {hC_convex : Convex ℝ C} {g : ℕ → C → E} {t : ℕ → ℝ} {x0 : C}
    (h : projected_subgradient_method_is_admissible f C hC_nonempty hC_closed hC_convex g t x0) (k : ℕ) :
    0 < t k := by
  exact (h k).2

end
