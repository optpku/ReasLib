import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_25
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2de21eaf464a63a78e654434






-- Declarations for this item will be appended below by the statement pipeline.

open scoped BigOperators

universe u v

section

variable {Source : Type u} {Link : Type v}
variable [Fintype Source] [DecidableEq Link]

/- Definition 8.25 is `source-facing`: the textbook introduces a finite-source, finite-link
network utility maximization problem. Domain sampling against earlier Chapter 8 items shows that
the canonical owner for the optimization statement itself is mathlib's `IsMaxOn`; the genuinely
new local objects are the total-utility objective and the feasible rate set cut out by the
capacity and box constraints. The link-user sets `S(ℓ)` are derivable from the primitive
per-source route data `linksUsedBySource`, so they are not packaged as a second public owner. -/

/-  The total utility of a source-rate vector `x`, obtained by summing the utilities
`u_s (x_s)` over all sources. -/

def recovered_0 (u : Source → ℝ → ℝ) : (Source → ℝ) → ℝ :=
  fun x ↦ ∑ s : Source, u s (x s)

-- Proof sketch: unfold `network_utility_objective`; it is definitionally the finite sum of the
-- source utilities evaluated at the corresponding coordinates of `x`.
/-  Evaluating `network_utility_objective u` at `x` gives the finite sum
`∑ s, u s (x s)`. -/

example : @recovered_0 = @_root_.network_utility_objective := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (u : Source → ℝ → ℝ) (x : Source → ℝ) :
    network_utility_objective u x = ∑ s : Source, u s (x s) := by
  first
  | exact _root_.network_utility_objective_apply
  | solve | apply _root_.network_utility_objective_apply <;> assumption

#print axioms recovered_1

def recovered_2
    (linksUsedBySource : Source → Finset Link) (x : Source → ℝ) (ℓ : Link) : ℝ :=
  ∑ s : Source, if ℓ ∈ linksUsedBySource s then x s else 0

-- Proof sketch: unfold `network_link_load`; it is definitionally the finite sum over all sources
-- with the indicator term selecting exactly those sources whose route contains `ℓ`.
/-  Evaluating `network_link_load linksUsedBySource x` at `ℓ` gives the sum of the rates
`x_s` over the sources whose routes use `ℓ`. -/

example : @recovered_2 = @_root_.network_link_load := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (linksUsedBySource : Source → Finset Link) (x : Source → ℝ) (ℓ : Link) :
    network_link_load linksUsedBySource x ℓ =
      ∑ s : Source, if ℓ ∈ linksUsedBySource s then x s else 0 := by
  first
  | exact _root_.network_link_load_eq_sum
  | solve | apply _root_.network_link_load_eq_sum <;> assumption

#print axioms recovered_3

def recovered_4
    (linksUsedBySource : Source → Finset Link) (c : Link → ℝ) (M : Source → ℝ) :
    Set (Source → ℝ) :=
  {x |
    (∀ ℓ : Link, network_link_load linksUsedBySource x ℓ ≤ c ℓ) ∧
      ∀ s : Source, x s ∈ Set.Icc 0 (M s)}

-- Proof sketch: unfold `network_utility_maximization_feasible_set`; membership is exactly the
-- conjunction of the link-capacity constraints and the interval constraints `x_s ∈ [0, M_s]`.
/-  Membership in `network_utility_maximization_feasible_set linksUsedBySource c M` means that
every link load is bounded by capacity and every source rate lies in its interval `[0, M_s]`. -/

example : @recovered_4 = @_root_.network_utility_maximization_feasible_set := rfl
#print axioms recovered_4

@[simp] theorem recovered_5
    {linksUsedBySource : Source → Finset Link} {c : Link → ℝ} {M : Source → ℝ}
    {x : Source → ℝ} :
    x ∈ network_utility_maximization_feasible_set linksUsedBySource c M ↔
      (∀ ℓ : Link, network_link_load linksUsedBySource x ℓ ≤ c ℓ) ∧
        ∀ s : Source, x s ∈ Set.Icc 0 (M s) := by
  first
  | exact _root_.mem_network_utility_maximization_feasible_set
  | solve | apply _root_.mem_network_utility_maximization_feasible_set <;> assumption

#print axioms recovered_5

theorem recovered_6
    {u : Source → ℝ → ℝ} {linksUsedBySource : Source → Finset Link}
    {c : Link → ℝ} {M : Source → ℝ} {x : Source → ℝ} :
    x ∈ network_utility_maximization_feasible_set linksUsedBySource c M ∧
      IsMaxOn
        (network_utility_objective u)
        (network_utility_maximization_feasible_set linksUsedBySource c M)
        x ↔
      (∀ ℓ : Link, network_link_load linksUsedBySource x ℓ ≤ c ℓ) ∧
        (∀ s : Source, x s ∈ Set.Icc 0 (M s)) ∧
        ∀ y : Source → ℝ,
          (∀ ℓ : Link, network_link_load linksUsedBySource y ℓ ≤ c ℓ) →
            (∀ s : Source, y s ∈ Set.Icc 0 (M s)) →
              network_utility_objective u y ≤ network_utility_objective u x := by
  first
  | exact _root_.mem_and_isMaxOn_network_utility_maximization_feasible_set_iff
  | solve | apply _root_.mem_and_isMaxOn_network_utility_maximization_feasible_set_iff <;> assumption

#print axioms recovered_6
end



end Recovery_F_2de21eaf464a63a78e654434
