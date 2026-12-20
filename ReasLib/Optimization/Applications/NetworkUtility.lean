/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.BigOperators.FiniteSum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Interval.Set.Defs

/-!
# Network utility maximization

Source rates are constrained by individual intervals and shared link
capacities. The load on a link is the sum of the rates whose routes
use that link, and the primal objective sums the source utilities.

In the dual projected subgradient iteration, each source selects a rate
that maximizes its utility less the price of its route times its rate.
Each link updates its price by a positive step times load minus capacity
and projects the result onto the nonnegative reals.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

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

section

variable {Source : Type u} {Link : Type v}

/-- The scalar objective maximized by source `s` in the NUM dual update, namely
`x_s ↦ u_s(x_s) - (∑_{ℓ ∈ L(s)} λ_ℓ) x_s`. -/
def network_utility_source_rate_objective
    (u : Source → ℝ → ℝ) (linksUsedBySource : Source → Finset Link)
    (lam : Link → NNReal) (s : Source) : ℝ → ℝ :=
  fun x ↦ u s x - Finset.sum (linksUsedBySource s) (fun ℓ ↦ (lam ℓ : ℝ)) * x

-- Proof sketch: unfold `network_utility_source_rate_objective`; evaluation at `x` is exactly the
-- utility term `u s x` minus the route-price sum `∑ ℓ ∈ L(s), λ_ℓ` multiplied by `x`.
/-- Evaluating `network_utility_source_rate_objective u linksUsedBySource lam s` at `x` gives the
NUM source-rate objective `u_s(x) - (∑_{ℓ ∈ L(s)} λ_ℓ) x`. -/
@[simp] theorem network_utility_source_rate_objective_apply
    (u : Source → ℝ → ℝ) (linksUsedBySource : Source → Finset Link)
    (lam : Link → NNReal) (s : Source) (x : ℝ) :
    network_utility_source_rate_objective u linksUsedBySource lam s x =
      u s x - Finset.sum (linksUsedBySource s) (fun ℓ ↦ (lam ℓ : ℝ)) * x := by
  rfl

/-- A source-rate selection rule is admissible for the NUM dual projected subgradient method when
every stepsize is strictly positive and, at every price vector, the objective at each selected
rate dominates its values on `I s`. Membership of the selected rate in `I s` is not asserted. -/
def network_utility_dual_projected_subgradient_method_is_admissible
    (u : Source → ℝ → ℝ) (linksUsedBySource : Source → Finset Link)
    (I : Source → Set ℝ) (α : ℕ → ℝ) (xSel : (Link → NNReal) → Source → ℝ) : Prop :=
  (∀ k : ℕ, 0 < α k) ∧
    ∀ lam : Link → NNReal, ∀ s : Source,
      IsMaxOn (network_utility_source_rate_objective u linksUsedBySource lam s) (I s) (xSel lam s)

section

variable [Fintype Source] [DecidableEq Link]

/-- The one-step link-price update
`λ_ℓ^+ = [λ_ℓ + α (∑_{s ∈ S(ℓ)} x_s - c_ℓ)]_+` from the NUM dual projected subgradient method. -/
def network_utility_link_price_update
    (linksUsedBySource : Source → Finset Link) (c : Link → ℝ)
    (α : ℝ) (lam : Link → NNReal) (x : Source → ℝ) : Link → NNReal :=
  fun ℓ ↦ Real.toNNReal ((lam ℓ : ℝ) + α * (network_link_load linksUsedBySource x ℓ - c ℓ))

-- Proof sketch: unfold `network_utility_link_price_update`; the `ℓ`-th coordinate is the
-- coordinatewise positive part of the current price plus the stepsize times the excess load
-- `∑_{s ∈ S(ℓ)} x_s - c_ℓ`.
/-- Evaluating `network_utility_link_price_update linksUsedBySource c α lam x` at `ℓ` returns the
positive-part link-price update for that link. -/
@[simp] theorem network_utility_link_price_update_apply
    (linksUsedBySource : Source → Finset Link) (c : Link → ℝ)
    (α : ℝ) (lam : Link → NNReal) (x : Source → ℝ) (ℓ : Link) :
    network_utility_link_price_update linksUsedBySource c α lam x ℓ =
      Real.toNNReal ((lam ℓ : ℝ) + α * (network_link_load linksUsedBySource x ℓ - c ℓ)) := by
  rfl

/-- Given a route-incidence map `linksUsedBySource`, link capacities `c`, stepsizes `α_k`, and
a rule `xSel` selecting a source-rate vector for each link-price vector `λ^k`, the NUM dual
projected subgradient method starts from
`λ^0 = 0` and recursively generates the link-price sequence by
`λ^{k+1}_ℓ = [λ^k_ℓ + α_k (∑_{s ∈ S(ℓ)} x_s^k - c_ℓ)]_+`. -/
def network_utility_dual_projected_subgradient_method
    (linksUsedBySource : Source → Finset Link) (c : Link → ℝ)
    (α : ℕ → ℝ) (xSel : (Link → NNReal) → Source → ℝ) : ℕ → Link → NNReal
  | 0 => 0
  | k + 1 =>
      let lamk := network_utility_dual_projected_subgradient_method linksUsedBySource c α xSel k
      let xk := xSel lamk
      network_utility_link_price_update linksUsedBySource c (α k) lamk xk

/-- The source-rate vector `x^k` selected by `xSel` at the current link-price iterate `λ^k`.
-/
def network_utility_dual_projected_subgradient_source_rate_iterate
    (linksUsedBySource : Source → Finset Link) (c : Link → ℝ)
    (α : ℕ → ℝ) (xSel : (Link → NNReal) → Source → ℝ) (k : ℕ) : Source → ℝ :=
  xSel (network_utility_dual_projected_subgradient_method linksUsedBySource c α xSel k)

section

variable (linksUsedBySource : Source → Finset Link) (c : Link → ℝ)
variable (α : ℕ → ℝ) (xSel : (Link → NNReal) → Source → ℝ)

-- Proof sketch: unfold the recursive definition of
-- `network_utility_dual_projected_subgradient_method` at `0`.
/-- The NUM dual projected-subgradient link-price sequence starts from the zero multiplier vector.
-/
@[simp] theorem network_utility_dual_projected_subgradient_method_zero :
    network_utility_dual_projected_subgradient_method linksUsedBySource c α xSel 0 = 0 := by
  rfl

-- Proof sketch: unfold `network_utility_dual_projected_subgradient_source_rate_iterate`; by
-- definition the source-rate iterate `x^k` is obtained by applying `xSel` to the current
-- link-price iterate `λ^k`.
/-- The source-rate iterate `x^k` is obtained by applying the selection rule `xSel` to the
current link-price iterate `λ^k`. -/
@[simp] theorem network_utility_dual_projected_subgradient_source_rate_iterate_eq (k : ℕ) :
    network_utility_dual_projected_subgradient_source_rate_iterate linksUsedBySource c α xSel k =
      xSel (network_utility_dual_projected_subgradient_method linksUsedBySource c α xSel k) := by
  rfl

-- Proof sketch: unfold the recursive clause of
-- `network_utility_dual_projected_subgradient_method` at `k + 1`; it is definitionally the
-- link-price update applied to the current pair `(λ^k, x^k)`.
/-- One step of the NUM dual projected subgradient method applies the link-price update to the
current link-price iterate `λ^k` and source-rate iterate `x^k`. -/
theorem network_utility_dual_projected_subgradient_method_succ (k : ℕ) :
    network_utility_dual_projected_subgradient_method linksUsedBySource c α xSel (k + 1) =
      network_utility_link_price_update linksUsedBySource c (α k)
        (network_utility_dual_projected_subgradient_method linksUsedBySource c α xSel k)
        (network_utility_dual_projected_subgradient_source_rate_iterate linksUsedBySource c α xSel k) := by
  rfl

-- Proof sketch: unfold `network_utility_dual_projected_subgradient_method_is_admissible` and
-- specialize the objective-domination clause to the current link-price iterate `λ^k` and source `s`.
/-- Under admissibility, the objective at the selected source-rate component `x_s^k` dominates
its values on `I s`. Membership of the selected rate in `I s` is not asserted. -/
theorem network_utility_dual_projected_subgradient_source_rate_iterate_isMaxOn
    {u : Source → ℝ → ℝ} {I : Source → Set ℝ}
    (h : network_utility_dual_projected_subgradient_method_is_admissible
      u linksUsedBySource I α xSel)
    (k : ℕ) (s : Source) :
    IsMaxOn (network_utility_source_rate_objective u linksUsedBySource
      (network_utility_dual_projected_subgradient_method linksUsedBySource c α xSel k) s)
      (I s)
      (network_utility_dual_projected_subgradient_source_rate_iterate linksUsedBySource c α xSel k s) :=
  h.2 _ _

end

end

section

variable (linksUsedBySource : Source → Finset Link)
variable (α : ℕ → ℝ) (xSel : (Link → NNReal) → Source → ℝ)

-- Proof sketch: unfold `network_utility_dual_projected_subgradient_method_is_admissible` and
-- read off the positivity clause for the stepsize sequence.
/-- Under the admissibility condition, every stepsize in the NUM dual projected subgradient
method is strictly positive. -/
theorem network_utility_dual_projected_subgradient_method_stepsize_pos
    {u : Source → ℝ → ℝ} {I : Source → Set ℝ}
    (h : network_utility_dual_projected_subgradient_method_is_admissible
      u linksUsedBySource I α xSel)
    (k : ℕ) :
    0 < α k := by
  exact h.1 k

end

end

end
