/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.Subgradient.Stochastic
public import ReasLib.Analysis.Convex.EuclideanSubdifferential
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Projected subgradient methods for finite sums

The deterministic update sums the selected component subgradients, scales
the sum by an inverse-norm and inverse-square-root stepsize, and projects
onto the closed convex feasible set. The admissibility predicate records
component subgradient membership and a nonzero aggregate.

The stochastic update uses one sampled component direction and an
inverse-square-root stepsize whose normalization combines the component
norm bounds. Both updates are given by their initial point and successor
equations.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

universe u v

open scoped BigOperators

noncomputable section

section

variable {E : Type u} {Ω : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The finite-index aggregate subgradient bound obtained from the component bounds. -/
def finite_sum_stochastic_subgradient_bound_constant {m : ℕ} (L : Fin m → ℝ) : ℝ :=
  Real.sqrt (m : ℝ) * Real.sqrt (∑ i : Fin m, L i ^ (2 : ℕ))

/-- The finite-sum stochastic projected-subgradient stepsize at iteration `k`. -/
def finite_sum_stochastic_projected_subgradient_stepsize {m : ℕ}
    (Θ : ℝ) (L : Fin m → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * Θ * (m : ℝ)) /
    (finite_sum_stochastic_subgradient_bound_constant L * Real.sqrt (k + 1 : ℝ))

/-- The finite-sum projected-subgradient stepsize unfolds to its defining formula. -/
@[simp] theorem finite_sum_stochastic_projected_subgradient_stepsize_eq {m : ℕ}
    (Θ : ℝ) (L : Fin m → ℝ) (k : ℕ) :
    finite_sum_stochastic_projected_subgradient_stepsize Θ L k =
      Real.sqrt (2 * Θ * (m : ℝ)) /
        (finite_sum_stochastic_subgradient_bound_constant L * Real.sqrt (k + 1 : ℝ)) := by
  rfl

/-- The finite-sum stochastic projected-subgradient sequence specializes the canonical
stochastic projected-subgradient recursion to a sampled component direction and this stepsize. -/
abbrev finite_sum_stochastic_projected_subgradient_method {m : ℕ} (C : Set E)
    (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (Θ : ℝ) (L : Fin m → ℝ) (i : ℕ → Ω → Fin m) (g : ℕ → C → Fin m → E) (x0 : C) :
    ℕ → Ω → C :=
  stochastic_projected_subgradient_method C (Set.nonempty_of_mem x0.property) hC_closed hC_convex
    (fun k x ω ↦ g k x (i k ω))
    (finite_sum_stochastic_projected_subgradient_stepsize Θ L)
    x0

section

variable {m : ℕ}
variable (C : Set E) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
variable (Θ : ℝ) (L : Fin m → ℝ) (i : ℕ → Ω → Fin m) (g : ℕ → C → Fin m → E) (x0 : C)

/-- The finite-sum stochastic projected-subgradient sequence starts from `x0` at every sample. -/
@[simp] theorem finite_sum_stochastic_projected_subgradient_method_zero (ω : Ω) :
    finite_sum_stochastic_projected_subgradient_method C hC_closed hC_convex Θ L i g x0 0 ω = x0 := by
  simpa [finite_sum_stochastic_projected_subgradient_method] using
    (stochastic_projected_subgradient_method_zero
      C (Set.nonempty_of_mem x0.property) hC_closed hC_convex
      (fun k x ω ↦ g k x (i k ω))
      (finite_sum_stochastic_projected_subgradient_stepsize Θ L)
      x0 ω)

/-- A finite-sum stochastic projected-subgradient step projects the sampled direction update. -/
theorem finite_sum_stochastic_projected_subgradient_method_succ (k : ℕ) (ω : Ω) :
    finite_sum_stochastic_projected_subgradient_method C hC_closed hC_convex Θ L i g x0 (k + 1) ω =
      metricProjection C (Set.nonempty_of_mem x0.property) hC_closed hC_convex
        (finite_sum_stochastic_projected_subgradient_method C hC_closed hC_convex Θ L i g x0 k ω -
          (Real.sqrt (2 * Θ * (m : ℝ)) /
              (finite_sum_stochastic_subgradient_bound_constant L * Real.sqrt (k + 1 : ℝ))) •
            g k (finite_sum_stochastic_projected_subgradient_method C hC_closed hC_convex Θ L i g x0 k ω) (i k ω)) := by
  simpa [finite_sum_stochastic_projected_subgradient_method] using
    (stochastic_projected_subgradient_method_succ
      C (Set.nonempty_of_mem x0.property) hC_closed hC_convex
      (fun j x ω ↦ g j x (i j ω))
      (finite_sum_stochastic_projected_subgradient_stepsize Θ L)
      x0 k ω)

end

end


section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The aggregate selected direction at iteration `k` and feasible point `x` is the finite sum of
all component directions supplied by `g`. -/
def finite_sum_selected_subgradient {m : ℕ} {C : Set E}
    (g : ℕ → C → Fin m → E) (k : ℕ) (x : C) : E :=
  ∑ i : Fin m, g k x i

/-- The normalized stepsize at iteration `k` is the square root factor divided by the aggregate
norm and the square root of `k + 1`. -/
def finite_sum_projected_subgradient_stepsize {m : ℕ} {C : Set E}
    (Θ : ℝ) (g : ℕ → C → Fin m → E) (k : ℕ) (x : C) : ℝ :=
  Real.sqrt (2 * Θ) /
    (‖finite_sum_selected_subgradient g k x‖ * Real.sqrt (k + 1 : ℝ))

/-- The finite-sum projected subgradient method recursively projects each normalized aggregate
update onto a nonempty, closed, convex feasible set. -/
def finite_sum_projected_subgradient_method {m : ℕ} (C : Set E)
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (Θ : ℝ) (g : ℕ → C → Fin m → E) (x0 : C) : ℕ → C
  | 0 => x0
  | k + 1 =>
      let xk :=
        finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k
      metricProjection C hC_nonempty hC_closed hC_convex
        ((xk : E) -
          finite_sum_projected_subgradient_stepsize Θ g k xk •
            finite_sum_selected_subgradient g k xk)

/-- A component selection is admissible when each selected direction is a Euclidean subgradient of
its summand at the current iterate and the aggregate selected direction is nonzero. -/
def finite_sum_projected_subgradient_method_is_admissible {m : ℕ}
    (f : Fin m → E → ℝ) (C : Set E)
    (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
    (Θ : ℝ) (g : ℕ → C → Fin m → E) (x0 : C) : Prop :=
  ∀ k,
    (∀ i : Fin m,
      g k (finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k) i ∈
        euclideanSubdifferentialAt (f i)
          (finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k : E)) ∧
    finite_sum_selected_subgradient g k
      (finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k) ≠ 0

section

variable {m : ℕ}
variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C) (hC_convex : Convex ℝ C)
variable (Θ : ℝ) (g : ℕ → C → Fin m → E) (x0 : C)

/-- The recursive finite-sum projected subgradient method starts at its prescribed initial point. -/
@[simp] theorem finite_sum_projected_subgradient_method_zero : finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 0 = x0 := by
  rfl

/-- The successor iterate is the metric projection of the normalized aggregate update. -/
theorem finite_sum_projected_subgradient_method_succ (k : ℕ) :
    finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 (k + 1) =
      metricProjection C hC_nonempty hC_closed hC_convex
        ((finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k : E) -
          (Real.sqrt (2 * Θ) /
              (‖∑ i : Fin m, g k (finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k) i‖ * Real.sqrt (k + 1 : ℝ))) •
            ∑ i : Fin m, g k (finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k) i) := by
  rfl

/-- Admissibility implies each selected component direction belongs to its summand's Euclidean
subdifferential at the current iterate. -/
theorem finite_sum_projected_subgradient_method_component_mem
    {f : Fin m → E → ℝ}
    (h : finite_sum_projected_subgradient_method_is_admissible
      f C hC_nonempty hC_closed hC_convex Θ g x0)
    (k : ℕ) (i : Fin m) :
    g k (finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k) i ∈ euclideanSubdifferentialAt (f i) (finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k : E) := by
  exact (h k).1 i

/-- Admissibility implies that the aggregate selected direction at every iteration is nonzero. -/
theorem finite_sum_projected_subgradient_method_aggregate_ne_zero
    {f : Fin m → E → ℝ}
    (h : finite_sum_projected_subgradient_method_is_admissible
      f C hC_nonempty hC_closed hC_convex Θ g x0)
    (k : ℕ) : ∑ i : Fin m, g k (finite_sum_projected_subgradient_method C hC_nonempty hC_closed hC_convex Θ g x0 k) i ≠ 0 := by
  exact (h k).2

end
end
