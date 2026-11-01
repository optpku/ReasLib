module

public import ReasLib.Optimization.Applications.NetworkUtility

open scoped BigOperators

universe u v

@[expose] public section

section

variable {Source : Type u} [Fintype Source]
variable (u : Source → ℝ → ℝ) (x : Source → ℝ)

/- Definition 8.25: `network_utility_objective` is the sum of the coordinate utilities,
represented by the canonical finite-sum objective at the coordinate family. -/
#check (finite_sum_objective (fun s (z : Source → ℝ) ↦ u s (z s)) :
  (Source → ℝ) → ℝ)

/- Definition 8.25: `network_utility_objective_apply` evaluates total utility as the finite sum
of the source utilities at their corresponding rates. -/
#check (finite_sum_objective_apply (fun s (z : Source → ℝ) ↦ u s (z s)) x :
  finite_sum_objective (fun s (z : Source → ℝ) ↦ u s (z s)) x =
    ∑ s : Source, u s (x s))

variable {Link : Type v} [DecidableEq Link]

/- Definition 8.25: `network_link_load` sums the rates of sources whose routes use a link. -/
#check (network_link_load :
  (Source → Finset Link) → (Source → ℝ) → Link → ℝ)

/- Definition 8.25: `network_link_load_eq_sum` gives the exact route-indicator sum for a link. -/
#check (network_link_load_eq_sum :
  ∀ (linksUsedBySource : Source → Finset Link) (x : Source → ℝ) (ℓ : Link),
    network_link_load linksUsedBySource x ℓ =
      ∑ s : Source, if ℓ ∈ linksUsedBySource s then x s else 0)

/- Definition 8.25: `network_utility_maximization_feasible_set` is the region determined by
link capacities and source-rate bounds. -/
#check (network_utility_maximization_feasible_set :
  (Source → Finset Link) → (Link → ℝ) → (Source → ℝ) → Set (Source → ℝ))

/- Definition 8.25: `mem_network_utility_maximization_feasible_set` characterizes feasible rates
by all link-capacity constraints and all coordinate bounds. -/
#check (mem_network_utility_maximization_feasible_set :
  ∀ {linksUsedBySource : Source → Finset Link} {c : Link → ℝ} {M : Source → ℝ}
    {x : Source → ℝ},
    x ∈ network_utility_maximization_feasible_set linksUsedBySource c M ↔
      (∀ ℓ : Link, network_link_load linksUsedBySource x ℓ ≤ c ℓ) ∧
        ∀ s : Source, x s ∈ Set.Icc 0 (M s))

/- Definition 8.25: `mem_and_isMaxOn_network_utility_maximization_feasible_set_iff` states that
a feasible rate vector maximizes total utility exactly when its utility dominates that of every
rate vector satisfying the capacity and coordinate constraints. -/
#check (mem_and_isMaxOn_network_utility_maximization_feasible_set_iff :
  ∀ {u : Source → ℝ → ℝ} {linksUsedBySource : Source → Finset Link}
    {c : Link → ℝ} {M : Source → ℝ} {x : Source → ℝ},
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
              finite_sum_objective (fun s (z : Source → ℝ) ↦ u s (z s)) y ≤
                finite_sum_objective (fun s (z : Source → ℝ) ↦ u s (z s)) x)

end

end
