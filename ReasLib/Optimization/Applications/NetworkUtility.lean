/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Algebra.BigOperators.FiniteSum
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Set.Defs

open scoped BigOperators

universe u v

@[expose] public section

section

variable {Source : Type u} {Link : Type v}
variable [Fintype Source] [DecidableEq Link]

/-- The total load induced on a link `ℓ` by the source-rate vector `x`, obtained by summing the
rates of the sources whose routes use `ℓ`. -/
def network_link_load
    (linksUsedBySource : Source → Finset Link) (x : Source → ℝ) (ℓ : Link) : ℝ :=
  ∑ s : Source, if ℓ ∈ linksUsedBySource s then x s else 0

-- Proof sketch: unfold `network_link_load`; it is definitionally the finite sum over all sources
-- with the indicator term selecting exactly those sources whose route contains `ℓ`.
/-- Evaluating `network_link_load linksUsedBySource x` at `ℓ` gives the sum of the rates
`x_s` over the sources whose routes use `ℓ`. -/
@[simp] theorem network_link_load_eq_sum
    (linksUsedBySource : Source → Finset Link) (x : Source → ℝ) (ℓ : Link) :
    network_link_load linksUsedBySource x ℓ =
      ∑ s : Source, if ℓ ∈ linksUsedBySource s then x s else 0 := by
  -- Unfolding the link load exposes the indicator-weighted sum over all sources.
  rfl

/-- The feasible rate vectors are those satisfying every link-capacity constraint and every
coordinate bound `x_s ∈ [0, M_s]`. -/
def network_utility_maximization_feasible_set
    (linksUsedBySource : Source → Finset Link) (c : Link → ℝ) (M : Source → ℝ) :
    Set (Source → ℝ) :=
  {x |
    (∀ ℓ : Link, network_link_load linksUsedBySource x ℓ ≤ c ℓ) ∧
      ∀ s : Source, x s ∈ Set.Icc 0 (M s)}

-- Proof sketch: unfold `network_utility_maximization_feasible_set`; membership is exactly the
-- conjunction of the link-capacity constraints and the interval constraints `x_s ∈ [0, M_s]`.
/-- Membership in `network_utility_maximization_feasible_set linksUsedBySource c M` means that
every link load is bounded by capacity and every source rate lies in its interval `[0, M_s]`. -/
@[simp] theorem mem_network_utility_maximization_feasible_set
    {linksUsedBySource : Source → Finset Link} {c : Link → ℝ} {M : Source → ℝ}
    {x : Source → ℝ} :
    x ∈ network_utility_maximization_feasible_set linksUsedBySource c M ↔
      (∀ ℓ : Link, network_link_load linksUsedBySource x ℓ ≤ c ℓ) ∧
        ∀ s : Source, x s ∈ Set.Icc 0 (M s) := by
  -- Membership is definitionally the conjunction of all capacity and box constraints.
  rfl

-- Proof sketch: rewrite `IsMaxOn` using `isMaxOn_iff` and keep the maximizer's own feasibility
-- explicit, since `IsMaxOn` alone only compares against feasible points and does not imply
-- membership of `x` in the feasible set.
/-- A rate vector maximizes total utility over the feasible region exactly when it satisfies
the capacity and coordinate constraints and its utility dominates that of every feasible rate
vector. -/
theorem mem_and_isMaxOn_network_utility_maximization_feasible_set_iff
    {u : Source → ℝ → ℝ} {linksUsedBySource : Source → Finset Link}
    {c : Link → ℝ} {M : Source → ℝ} {x : Source → ℝ} :
    x ∈ network_utility_maximization_feasible_set linksUsedBySource c M ∧
      IsMaxOn
        (finite_sum_objective (fun s (z : Source → ℝ) ↦ u s (z s)))
        (network_utility_maximization_feasible_set linksUsedBySource c M)
        x ↔
      (∀ ℓ : Link, network_link_load linksUsedBySource x ℓ ≤ c ℓ) ∧
        (∀ s : Source, x s ∈ Set.Icc 0 (M s)) ∧
        ∀ y : Source → ℝ,
          (∀ ℓ : Link, network_link_load linksUsedBySource y ℓ ≤ c ℓ) →
            (∀ s : Source, y s ∈ Set.Icc 0 (M s)) →
              finite_sum_objective (fun s (z : Source → ℝ) ↦ u s (z s)) y ≤ finite_sum_objective (fun s (z : Source → ℝ) ↦ u s (z s)) x := by
  constructor
  · rintro ⟨hx, hmax⟩
    rw [isMaxOn_iff] at hmax
    refine ⟨hx.1, hx.2, ?_⟩
    -- Any feasible comparison point `y` lies in the same feasible set, so `hmax` applies.
    intro y hy_capacity hy_box
    exact hmax y ⟨hy_capacity, hy_box⟩
  · rintro ⟨hx_capacity, hx_box, hopt⟩
    refine ⟨⟨hx_capacity, hx_box⟩, ?_⟩
    rw [isMaxOn_iff]
    -- Repackaging feasibility as set membership reduces the comparison step to `hopt`.
    intro y hy
    exact hopt y hy.1 hy.2

end

end
