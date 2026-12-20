/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.CoverLifting
public import ReasLib.Optimization.IntegerProgramming.OrderedKnapsackCover
import ReasLib.LinearAlgebra.AffineIndependent
import ReasLib.Optimization.IntegerProgramming.KnapsackCoverFacets
import ReasLib.Optimization.IntegerProgramming.LastCoordinateLifting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval formulas for lifting knapsack cover inequalities

The partial sums of the descending weights of a minimal cover determine valid
coefficients for items outside the cover. A weight between the partial sums
at `h` and `h + 1` can receive coefficient `h`, while cover coefficients
remain one and the right-hand side stays at the cover size minus one.

If the weight is at least the cover excess below the next partial sum, the
facet-defining coefficient is forced to equal `h`. If it lies strictly
between that threshold and the next partial sum, facet coefficients are
between `h` and `h + 1`, and some facet-defining lifting attains `h + 1`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.2.1.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace KnapsackIntervalLifting

variable {n : ℕ}

/-- `KnapsackIntervalLifting.HasIntervalIndices weights C μ h` records the interval condition
`μ_{h(j)} ≤ a_j < μ_{h(j)+1}` for every index `j` outside the cover `C`. -/
def HasIntervalIndices
    (weights : Fin n → ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (h : Fin n → ℕ) : Prop :=
  ∀ j, j ∉ C → μ (h j) ≤ weights j ∧ weights j < μ (h j + 1)

/-- The interval condition is equivalent to `μ (h j) ≤ weights j < μ (h j + 1)` at each
off-cover index `j`. -/
theorem hasIntervalIndices_iff
    (weights : Fin n → ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (h : Fin n → ℕ) :
    HasIntervalIndices weights C μ h ↔
      ∀ j, j ∉ C → μ (h j) ≤ weights j ∧ weights j < μ (h j + 1) :=
  Iff.rfl

/-- `KnapsackIntervalLifting.HasExcessMargin weights C μ h λ` records the strengthened
hypothesis `a_j ≤ μ_{h(j)+1} - λ` for every `j ∈ N \ C`. -/
def HasExcessMargin
    (weights : Fin n → ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (h : Fin n → ℕ)
    (lam : ℕ) : Prop :=
  ∀ j, j ∉ C → weights j ≤ μ (h j + 1) - lam

/-- The excess margin is equivalent to bounding each off-cover weight by the next partial sum
minus `lam` in natural arithmetic. -/
theorem hasExcessMargin_iff
    (weights : Fin n → ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (h : Fin n → ℕ)
    (lam : ℕ) :
    HasExcessMargin weights C μ h lam ↔
      ∀ j, j ∉ C → weights j ≤ μ (h j + 1) - lam :=
  Iff.rfl

/-- The explicit suffix witness is supported on the off-cover index `j` and the cover suffix
`{i ∈ C | s ≤ i}`. -/
private def suffixWitnessSupport
    (t : ℕ)
    (j : Fin n)
    (s : ℕ) : Finset (Fin n) :=
  insert j ((OrderedKnapsackCover.prefix t).filter fun i : Fin n ↦ s ≤ (i : ℕ))

/-- The canonical suffix witness is the binary indicator of the support `{j} ∪ {i ∈ C | s ≤ i}`
used in the interval and upper-bound arguments. -/
private def suffixWitness
    (t : ℕ)
    (j : Fin n)
    (s : ℕ) : Fin n → ℝ :=
  fun i ↦ if i ∈ suffixWitnessSupport t j s then 1 else 0

/-- An off-cover index never belongs to the chosen cover suffix. -/
private theorem not_mem_cover_suffix
    {t : ℕ}
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    (s : ℕ) :
    j ∉ (OrderedKnapsackCover.prefix t).filter (fun i : Fin n ↦ s ≤ (i : ℕ)) := by
  -- The suffix stays inside the cover, so an off-cover pivot cannot lie in it.
  intro hjSuffix
  exact hj ((Finset.mem_filter.mp hjSuffix).1)

/-- The suffix witness splits as the cover-suffix indicator plus the singleton vector at the
off-cover pivot. -/
private theorem suffixWitness_eq
    {t : ℕ}
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    (s : ℕ) :
    suffixWitness t j s =
      cover_indicator ((OrderedKnapsackCover.prefix t).filter (fun i : Fin n ↦ s ≤ (i : ℕ))) +
        Pi.single j (1 : ℝ) := by
  funext i
  by_cases hij : i = j
  · subst i
    -- On the pivot coordinate, only the singleton term survives.
    have hjsuffix :
        j ∉ (OrderedKnapsackCover.prefix t).filter (fun i : Fin n ↦ s ≤ (i : ℕ)) :=
      not_mem_cover_suffix (j := j) hj s
    simp [suffixWitness, suffixWitnessSupport, cover_indicator, hjsuffix]
  · by_cases hi :
      i ∈ (OrderedKnapsackCover.prefix t).filter (fun i : Fin n ↦ s ≤ (i : ℕ))
    · -- On the suffix, both descriptions are the same indicator value.
      simp [suffixWitness, suffixWitnessSupport, cover_indicator, hi, hij]
    · -- Away from the suffix and the pivot, both sides vanish.
      simp [suffixWitness, suffixWitnessSupport, cover_indicator, hi, hij]

/-- The suffix witness weight equals the pivot weight plus the chosen cover-suffix weight `μ_t
- μ_s`. -/
private theorem suffixWitnessWeight
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n)
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    (s : ℕ)
    (hst : s ≤ t) :
    ∑ i, (weights i : ℝ) * suffixWitness t j s i =
      (weights j : ℝ) +
        (((OrderedKnapsackCover.prefixSum weights t ht t - OrderedKnapsackCover.prefixSum weights t ht s : ℕ) : ℝ)) := by
  let suffix :=
    (OrderedKnapsackCover.prefix t).filter (fun i : Fin n ↦ s ≤ (i : ℕ))
  have hsuffix_sum :
      suffix.sum weights =
        OrderedKnapsackCover.prefixSum weights t ht t - OrderedKnapsackCover.prefixSum weights t ht s := by
    simpa [suffix] using OrderedKnapsackCover.sum_prefix_suffix weights t ht s hst
  -- Rewrite the witness through the suffix indicator plus the singleton pivot.
  calc
    ∑ i, (weights i : ℝ) * suffixWitness t j s i
      = (fun i ↦ (weights i : ℝ)) ⬝ᵥ suffixWitness t j s := by
          simp [dotProduct]
    _ = (fun i ↦ (weights i : ℝ)) ⬝ᵥ (cover_indicator suffix + Pi.single j (1 : ℝ)) := by
          rw [suffixWitness_eq (j := j) hj s]
    _ = (fun i ↦ (weights i : ℝ)) ⬝ᵥ cover_indicator suffix +
          (fun i ↦ (weights i : ℝ)) ⬝ᵥ Pi.single j (1 : ℝ) := by
          rw [dotProduct_add]
    _ = suffix.sum (fun i ↦ (weights i : ℝ)) + weights j := by
          rw [dotProduct_comm, coverIndicator_dot_eq_sum]
          simp
    _ = (((suffix.sum weights : ℕ) : ℝ)) + weights j := by
          rw [Nat.cast_sum]
    _ = (weights j : ℝ) +
          (((OrderedKnapsackCover.prefixSum weights t ht t - OrderedKnapsackCover.prefixSum weights t ht s : ℕ) : ℝ)) := by
          rw [hsuffix_sum]
          ring

/-- Any coefficient vector that is `1` on the cover evaluates on the suffix witness as the
pivot coefficient plus the suffix cardinality `t - s`. -/
private theorem suffixWitnessCoeff
    (t : ℕ)
    (ht : t ≤ n)
    {α : Fin n → ℝ}
    (hαcover : ∀ i ∈ OrderedKnapsackCover.prefix t, α i = 1)
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    (s : ℕ)
    (hst : s ≤ t) :
    α ⬝ᵥ suffixWitness t j s = α j + (t - s : ℝ) := by
  let suffix :=
    (OrderedKnapsackCover.prefix t).filter (fun i : Fin n ↦ s ≤ (i : ℕ))
  have hsuffix_sum_one :
      suffix.sum α = suffix.sum (fun _ ↦ (1 : ℝ)) := by
    -- On the suffix, the lifting agrees with the base cover coefficient.
    apply Finset.sum_congr rfl
    intro i hi
    exact hαcover i ((Finset.mem_filter.mp hi).1)
  calc
    α ⬝ᵥ suffixWitness t j s
      = α ⬝ᵥ (cover_indicator suffix + Pi.single j (1 : ℝ)) := by
          rw [suffixWitness_eq (j := j) hj s]
    _ = α ⬝ᵥ cover_indicator suffix + α ⬝ᵥ Pi.single j (1 : ℝ) := by
          rw [dotProduct_add]
    _ = cover_indicator suffix ⬝ᵥ α + α j := by
          rw [dotProduct_comm]
          simp
    _ = suffix.sum α + α j := by
          rw [coverIndicator_dot_eq_sum]
    _ = (suffix.card : ℝ) + α j := by
          rw [hsuffix_sum_one]
          simp
    _ = α j + (t - s : ℝ) := by
          rw [OrderedKnapsackCover.card_prefix_suffix (n := n) t s ht hst, Nat.cast_sub hst]
          ring

/-- Once the normalized residual-weight inequality is known, the suffix witness is a feasible
binary knapsack point. -/
private theorem suffixWitnessFeasible
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n)
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    (s : ℕ)
    (hst : s ≤ t)
    (hfeasible :
      (weights j : ℝ) +
        (((OrderedKnapsackCover.prefixSum weights t ht t - OrderedKnapsackCover.prefixSum weights t ht s : ℕ) : ℝ)) ≤ capacity) :
    suffixWitness t j s ∈
      zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) := by
  rw [mem_zero_one_knapsack_set_iff]
  constructor
  · -- The witness is an indicator, so every coordinate is binary.
    intro i
    by_cases hi : i ∈ suffixWitnessSupport t j s
    · right
      simp [suffixWitness, hi]
    · left
      simp [suffixWitness, hi]
  · -- The normalized weight formula reduces feasibility to the supplied residual bound.
    rw [suffixWitnessWeight (weights := weights) (t := t) (ht := ht) (j := j) hj s hst]
    exact hfeasible

/-- Every valid lifting already agrees with the interval-index coefficient vector on the cover
coordinates. -/
private theorem eqOnCoverOfMemValidLiftings
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (h : Fin n → ℕ)
    {α : Fin n → ℝ}
    (hα : α ∈ valid_liftings_of_minimal_cover_inequality weights capacity C)
    {j : Fin n}
    (hj : j ∈ C) :
    α j = KnapsackCoverLifting.natCoeff C h j := by
  have hcover : α j = 1 :=
    (mem_valid_liftings_of_minimal_cover_inequality_iff.mp hα).1 j hj
  -- Both sides normalize to the base cover coefficient `1`.
  simpa [KnapsackCoverLifting.natCoeff_of_mem hj] using hcover

/-- An ordered cover setup supplies a minimal cover, validity of its cover inequality on the
knapsack polytope, and facetness on the restricted polytope. -/
private theorem baseFacetData
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (lam : ℕ)
    (hctx : OrderedKnapsackCover.IsSetup weights capacity C μ lam) :
    IsMinimalKnapsackCover weights capacity C ∧
      is_valid_inequality
        (zero_one_knapsack_polytope (fun j ↦ (weights j : ℝ)) (capacity : ℝ))
        (cover_indicator C)
        (cover_inequality_rhs C) ∧
      facet_defining_inequality
        (cover_restricted_polytope weights capacity C)
        (cover_indicator C)
        (cover_inequality_rhs C) := by
  rcases hctx with ⟨_, _, _, _, _, hweights_le, hCmin, _, _⟩
  have hcover : IsKnapsackCover weights capacity C := inferInstance
  refine ⟨hCmin, ?_, ?_⟩
  · -- Every knapsack cover inequality is valid on the ambient knapsack polytope.
    exact coverInequality_validOnKnapsackPolytope weights capacity C hcover
  · -- Minimality makes the cover inequality facet-defining on the restricted polytope.
    exact
      (cover_inequality_facet_defining_iff_minimal_cover
        weights capacity hweights_le C hcover).2 hCmin

/-- Validity on the binary knapsack set transfers unchanged to its convex hull, namely the
knapsack polytope. -/
private theorem polytopeValid_of_setValid
    (a : Fin n → ℝ)
    (b : ℝ)
    (α : Fin n → ℝ)
    (β : ℝ)
    (hvalid : is_valid_inequality (zero_one_knapsack_set a b) α β) :
    is_valid_inequality (zero_one_knapsack_polytope a b) α β := by
  -- The polytope is defined as the convex hull of the binary feasible set.
  rw [zero_one_knapsack_polytope_eq_convexHull]
  exact (is_valid_inequality_convexHull_iff).2 hvalid

/-- Under the strengthened upper bound, every valid lifting coefficient at an off-cover index
is bounded above by the prescribed interval index. -/
private theorem coeff_le_of_mem_validLifting
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (h : Fin n → ℕ)
    (lam : ℕ)
    (hctx : OrderedKnapsackCover.IsSetup weights capacity C μ lam)
    (hupper : HasExcessMargin weights C μ h lam)
    {α : Fin n → ℝ}
    (hα : α ∈ valid_liftings_of_minimal_cover_inequality weights capacity C)
    {j : Fin n}
    (hj : j ∉ C) :
    α j ≤ h j := by
  rcases hctx with ⟨t, ht, rfl, hdescending, hweights_pos, hweights_le, hCmin, rfl, rfl⟩
  have hα_cover :
      ∀ i ∈ OrderedKnapsackCover.prefix (n := n) t, α i = 1 :=
    (mem_valid_liftings_of_minimal_cover_inequality_iff.mp hα).1
  have hαvalid_poly :
      is_valid_inequality
        (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
        α
        (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t)) :=
    (mem_valid_liftings_of_minimal_cover_inequality_iff.mp hα).2
  -- First move the valid inequality from the convex hull back to the binary knapsack set.
  have hαvalid_set :
      is_valid_inequality
        (zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
        α
        (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t)) := by
    rw [zero_one_knapsack_polytope_eq_convexHull] at hαvalid_poly
    exact (is_valid_inequality_convexHull_iff.mp hαvalid_poly)
  by_cases hs : h j + 1 ≤ t
  · let suffix : Finset (Fin n) :=
      (OrderedKnapsackCover.prefix (n := n) t).filter (fun i : Fin n ↦ h j + 1 ≤ (i : ℕ))
    let x : Fin n → ℝ := cover_indicator suffix + Pi.single j (1 : ℝ)
    have hj_suffix : j ∉ suffix := by
      intro hj'
      exact hj ((Finset.mem_filter.mp hj').1)
    -- The suffix witness is binary and uses exactly the last `t - (h j + 1)` cover indices plus
    -- the off-cover variable `j`.
    have hx_mem : x ∈ zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) := by
      rw [mem_zero_one_knapsack_set_iff]
      constructor
      · intro i
        by_cases hij : i = j
        · subst hij
          right
          simp [x, cover_indicator, hj_suffix]
        · by_cases hi_suffix : i ∈ suffix
          · right
            simp [x, cover_indicator, hi_suffix, hij]
          · left
            simp [x, cover_indicator, hi_suffix, hij]
      · have hupperj : weights j ≤ OrderedKnapsackCover.prefixSum weights t ht (h j + 1) -
            OrderedKnapsackCover.excess weights capacity t ht :=
          hupper j hj
        have hsuffix_sum :
            suffix.sum weights =
              OrderedKnapsackCover.prefixSum weights t ht t - OrderedKnapsackCover.prefixSum weights t ht (h j + 1) := by
          simpa [suffix] using
            OrderedKnapsackCover.sum_prefix_suffix weights t ht (h j + 1) hs
        have hsuffix_le_capacity :
            suffix.sum weights ≤ capacity := by
          have ht_pos : 0 < t := Nat.lt_of_lt_of_le (Nat.succ_pos _) hs
          let r0 : Fin t := ⟨0, ht_pos⟩
          have hr0_mem : r0.castLE ht ∈ OrderedKnapsackCover.prefix (n := n) t := by
            simp [OrderedKnapsackCover.prefix]
          have hsuffix_subset :
              suffix ⊆ (OrderedKnapsackCover.prefix (n := n) t).erase (r0.castLE ht) := by
            intro i hi
            refine Finset.mem_erase.mpr ?_
            constructor
            · intro hir0
              have hi_ge : h j + 1 ≤ (i : ℕ) := (Finset.mem_filter.mp hi).2
              have hir0_zero : (i : ℕ) = 0 := congrArg Fin.val hir0
              omega
            · exact (Finset.mem_filter.mp hi).1
          have hsuffix_le_erase :
              suffix.sum weights ≤
                ((OrderedKnapsackCover.prefix (n := n) t).erase (r0.castLE ht)).sum weights :=
            Finset.sum_le_sum_of_subset_of_nonneg hsuffix_subset (by
              intro i hi hino
              exact Nat.zero_le _)
          exact le_trans hsuffix_le_erase (hCmin.erase_sum_le (r0.castLE ht) hr0_mem)
        have hweight_nat :
            weights j + suffix.sum weights ≤ capacity := by
          have hlam_le_mu :
              OrderedKnapsackCover.prefixSum weights t ht t - capacity ≤
                OrderedKnapsackCover.prefixSum weights t ht (h j + 1) := by
            rw [hsuffix_sum] at hsuffix_le_capacity
            omega
          have hupperj' :
              weights j ≤
                OrderedKnapsackCover.prefixSum weights t ht (h j + 1) -
                  (OrderedKnapsackCover.prefixSum weights t ht t - capacity) := by
            simpa [OrderedKnapsackCover.excess] using hupperj
          have hupperj_add :
              weights j + (OrderedKnapsackCover.prefixSum weights t ht t - capacity) ≤
                OrderedKnapsackCover.prefixSum weights t ht (h j + 1) :=
            (Nat.le_sub_iff_add_le hlam_le_mu).mp hupperj'
          have hmu_t_ge_capacity :
              capacity ≤ OrderedKnapsackCover.prefixSum weights t ht t := by
            have hcover : IsKnapsackCover weights capacity (OrderedKnapsackCover.prefix (n := n) t) :=
              inferInstance
            have hcover_lt :
                capacity < (OrderedKnapsackCover.prefix (n := n) t).sum weights :=
              (isKnapsackCover_iff weights capacity (OrderedKnapsackCover.prefix (n := n) t)).mp hcover
            rw [OrderedKnapsackCover.sum_prefix_eq_prefixSum weights t ht] at hcover_lt
            exact Nat.le_of_lt hcover_lt
          have hupperj_total :
              weights j + OrderedKnapsackCover.prefixSum weights t ht t ≤
                OrderedKnapsackCover.prefixSum weights t ht (h j + 1) + capacity := by
            have hupperj_add_capacity := Nat.add_le_add_right hupperj_add capacity
            calc
              weights j + OrderedKnapsackCover.prefixSum weights t ht t
                  = weights j +
                      ((OrderedKnapsackCover.prefixSum weights t ht t - capacity) + capacity) := by
                        rw [Nat.sub_add_cancel hmu_t_ge_capacity]
              _ = (weights j + (OrderedKnapsackCover.prefixSum weights t ht t - capacity)) + capacity := by
                    omega
              _ ≤ OrderedKnapsackCover.prefixSum weights t ht (h j + 1) + capacity := hupperj_add_capacity
          have hmu_prefix_le :
              OrderedKnapsackCover.prefixSum weights t ht (h j + 1) ≤ OrderedKnapsackCover.prefixSum weights t ht t := by
            have hs_le_n : h j + 1 ≤ n := Nat.le_trans hs ht
            have hprefix_sum_le :
                (OrderedKnapsackCover.prefix (n := n) (h j + 1)).sum weights ≤
                  (OrderedKnapsackCover.prefix (n := n) t).sum weights :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (OrderedKnapsackCover.prefix_mono (n := n) hs)
                (by
                  intro i hi hino
                  exact Nat.zero_le _)
            have hprefix_sum_eq :
                (OrderedKnapsackCover.prefix (n := n) (h j + 1)).sum weights =
                  OrderedKnapsackCover.prefixSum weights t ht (h j + 1) := by
              calc
                (OrderedKnapsackCover.prefix (n := n) (h j + 1)).sum weights
                    = OrderedKnapsackCover.prefixSum weights (h j + 1) hs_le_n (h j + 1) := by
                        rw [OrderedKnapsackCover.sum_prefix_eq_prefixSum]
                _ = OrderedKnapsackCover.prefixSum weights t ht (h j + 1) := by
                      rw [OrderedKnapsackCover.prefixSum_cutoff_eq weights hs_le_n ht hs]
            have hcover_sum_eq :
                (OrderedKnapsackCover.prefix (n := n) t).sum weights =
                  OrderedKnapsackCover.prefixSum weights t ht t := by
              rw [OrderedKnapsackCover.sum_prefix_eq_prefixSum]
            rw [hprefix_sum_eq, hcover_sum_eq] at hprefix_sum_le
            exact hprefix_sum_le
          have hmu_split :
              OrderedKnapsackCover.prefixSum weights t ht t =
                OrderedKnapsackCover.prefixSum weights t ht (h j + 1) + suffix.sum weights := by
            rw [hsuffix_sum]
            omega
          have hweight_nat' :
              weights j + suffix.sum weights ≤
                capacity := by
            have hcombined :
                weights j + suffix.sum weights +
                    OrderedKnapsackCover.prefixSum weights t ht (h j + 1) ≤
                  OrderedKnapsackCover.prefixSum weights t ht (h j + 1) + capacity := by
              calc
                weights j + suffix.sum weights +
                    OrderedKnapsackCover.prefixSum weights t ht (h j + 1)
                    = weights j + OrderedKnapsackCover.prefixSum weights t ht t := by
                        rw [hmu_split]
                        omega
                _ ≤ OrderedKnapsackCover.prefixSum weights t ht (h j + 1) + capacity := hupperj_total
            omega
          exact hweight_nat'
        -- The witness weight is the suffix sum plus the pivot weight.
        have hx_weight :
            ∑ i, (weights i : ℝ) * x i = (weights j + suffix.sum weights : ℝ) := by
          calc
            ∑ i, (weights i : ℝ) * x i
                = (fun i ↦ (weights i : ℝ)) ⬝ᵥ x := by
                    simp [dotProduct]
            _ = x ⬝ᵥ (fun i ↦ (weights i : ℝ)) := by rw [dotProduct_comm]
            _ = (cover_indicator suffix + Pi.single j (1 : ℝ)) ⬝ᵥ (fun i ↦ (weights i : ℝ)) := by
                    simp [x]
            _ = cover_indicator suffix ⬝ᵥ (fun i ↦ (weights i : ℝ)) +
                  Pi.single j (1 : ℝ) ⬝ᵥ (fun i ↦ (weights i : ℝ)) := by
                    rw [add_dotProduct]
            _ = (suffix.sum fun i ↦ (weights i : ℝ)) + weights j := by
                    rw [coverIndicator_dot_eq_sum]
                    simp
            _ = (weights j + suffix.sum weights : ℝ) := by
                    rw [Nat.cast_sum]
                    norm_num [add_comm]
        rw [hx_weight]
        exact_mod_cast hweight_nat
    have hx_valid := is_valid_inequality_iff.mp hαvalid_set hx_mem
    have hsuffix_card :
        suffix.card = t - (h j + 1) := by
      simpa [suffix] using
        OrderedKnapsackCover.card_prefix_suffix (n := n) t (h j + 1) ht hs
    have hsuffix_dot :
        α ⬝ᵥ x = (suffix.card : ℝ) + α j := by
      have hsuffix_sum_one :
          suffix.sum α = suffix.sum (fun _ ↦ (1 : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hα_cover i ((Finset.mem_filter.mp hi).1)
      calc
        α ⬝ᵥ x
            = α ⬝ᵥ (cover_indicator suffix + Pi.single j (1 : ℝ)) := by
                simp [x]
        _ = α ⬝ᵥ cover_indicator suffix + α ⬝ᵥ Pi.single j (1 : ℝ) := by
                rw [dotProduct_add]
        _ = cover_indicator suffix ⬝ᵥ α + α j := by
                rw [dotProduct_comm]
                simp [dotProduct_comm]
        _ = suffix.sum α + α j := by
                rw [coverIndicator_dot_eq_sum]
        _ = (suffix.card : ℝ) + α j := by
                rw [hsuffix_sum_one]
                simp
    have hcover_rhs :
        cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t) = (t : ℝ) - 1 := by
      rw [cover_inequality_rhs_eq, OrderedKnapsackCover.card_prefix (n := n) t ht]
    have hsuffix_card_real :
        (suffix.card : ℝ) = (t : ℝ) - ((h j + 1 : ℕ) : ℝ) := by
      rw [hsuffix_card, Nat.cast_sub hs]
    -- The witness saturates the last `t - (h j + 1)` cover coefficients, so validity bounds `α j`
    -- by the remaining slack `h j`.
    rw [hsuffix_dot, hcover_rhs, hsuffix_card_real] at hx_valid
    norm_num at hx_valid
    linarith
  · have ht_le_hj : t ≤ h j := by
      omega
    let x : Fin n → ℝ := Pi.single j (1 : ℝ)
    -- If `h j` is already beyond the cover length, the singleton point at `j` gives the bound.
    have hx_mem : x ∈ zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) := by
      rw [mem_zero_one_knapsack_set_iff]
      constructor
      · intro i
        by_cases hij : i = j
        · right
          subst hij
          simp [x]
        · left
          simp [x, hij]
      · have hx_weight : ∑ i, (weights i : ℝ) * x i = weights j := by
          calc
            ∑ i, (weights i : ℝ) * x i = (fun i ↦ (weights i : ℝ)) ⬝ᵥ x := by
              simp [dotProduct]
            _ = (fun i ↦ (weights i : ℝ)) ⬝ᵥ Pi.single j (1 : ℝ) := by
              simp [x]
            _ = weights j := by
              simp
        rw [hx_weight]
        exact_mod_cast hweights_le j
    have hx_valid := is_valid_inequality_iff.mp hαvalid_set hx_mem
    have hcover_rhs :
        cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t) = (t : ℝ) - 1 := by
      rw [cover_inequality_rhs_eq, OrderedKnapsackCover.card_prefix (n := n) t ht]
    have ht_le_hj_real : (t : ℝ) ≤ h j := by
      exact_mod_cast ht_le_hj
    rw [hcover_rhs] at hx_valid
    simp [x] at hx_valid
    linarith

/-- Isolating a pivot coordinate rewrites the knapsack weight sum as the pivot contribution
plus the sum over the remaining `succAbove` coordinates. -/
private theorem weightedSum_insertNth
    (j : Fin (n + 1))
    (weights : Fin (n + 1) → ℕ)
    (xj : ℝ)
    (y : Fin n → ℝ) :
    ∑ i, (weights i : ℝ) * (@Fin.insertNth _ (fun _ ↦ ℝ) j xj y) i =
      (weights j : ℝ) * xj + ∑ i : Fin n, (weights (j.succAbove i) : ℝ) * y i := by
  -- Split the full sum into the pivot term and the remaining `succAbove` coordinates once.
  let z : Fin (n + 1) → ℝ := @Fin.insertNth _ (fun _ ↦ ℝ) j xj y
  simpa [z, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
    (Fin.sum_univ_succAbove
      (fun i : Fin (n + 1) ↦ (weights i : ℝ) * z i) j)

/-- After reindexing by a pivot `j`, binary knapsack membership is exactly the binary
conditions on the pivot and the `succAbove` coordinates together with the transported capacity
inequality. -/
private theorem mem_zero_one_knapsack_set_insertNth_iff
    (j : Fin (n + 1))
    (weights : Fin (n + 1) → ℕ)
    (capacity : ℕ)
    (xj : ℝ)
    (y : Fin n → ℝ) :
    (@Fin.insertNth _ (fun _ ↦ ℝ) j xj y) ∈
        zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) ↔
      (xj = 0 ∨ xj = 1) ∧
        (∀ i : Fin n, y i = 0 ∨ y i = 1) ∧
        (weights j : ℝ) * xj +
            ∑ i : Fin n, (weights (j.succAbove i) : ℝ) * y i ≤
          (capacity : ℝ) := by
  rw [mem_zero_one_knapsack_set_iff, weightedSum_insertNth]
  constructor
  · intro hx
    refine ⟨?_, ?_, hx.2⟩
    · simpa [Fin.insertNth_apply_same] using hx.1 j
    -- The non-pivot coordinates are exactly the `succAbove` coordinates of the inserted tuple.
    intro i
    simpa [Fin.insertNth_apply_succAbove] using hx.1 (j.succAbove i)
  · rintro ⟨hxj, hy, hweight⟩
    refine ⟨?_, hweight⟩
    -- Reassemble the full binary tuple from the pivot coordinate and the transported complement.
    exact (Fin.forall_iff_succAbove j).2
      ⟨by simpa [Fin.insertNth_apply_same] using hxj,
        fun i ↦ by simpa [Fin.insertNth_apply_succAbove] using hy i⟩

/-- Every binary knapsack point already lies in the ambient set of binary vectors. -/
private theorem zeroOneKnapsackSet_subset_zeroOnePointsUniv
    (weights : Fin n → ℕ)
    (capacity : ℕ) :
    zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) ⊆
      zero_one_points (Nat.le_refl n) (Set.univ : Set (Fin n → ℝ)) := by
  intro x hx
  rw [mem_zero_one_points_iff]
  rw [mem_zero_one_knapsack_set_iff] at hx
  constructor
  · simp
  · simpa using hx.1

/-- Once the ambient prefix has passed the cover length `t`, the next stage coefficient vector
is the previous-stage coefficient vector with the new last coefficient appended. -/
private theorem liftingCoeff_snoc
    {m t : ℕ}
    (ht : t ≤ m)
    (h : Fin (m + 1) → ℕ) :
    KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := m + 1) t) h =
      Fin.snoc
        (KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := m) t)
          (fun i : Fin m ↦ h i.castSucc))
        (h (Fin.last m)) := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with (⟨j, rfl⟩ | rfl)
  · -- On the old coordinates, the cover-membership test is unchanged by `castSucc`.
    by_cases hj : j ∈ OrderedKnapsackCover.prefix (n := m) t
    · have hj' : j.castSucc ∈ OrderedKnapsackCover.prefix (n := m + 1) t := by
        exact OrderedKnapsackCover.mem_prefix_iff.mpr (by simpa using (OrderedKnapsackCover.mem_prefix_iff.mp hj))
      simp [KnapsackCoverLifting.natCoeff, hj, hj']
    · have hj' : j.castSucc ∉ OrderedKnapsackCover.prefix (n := m + 1) t := by
        intro hj''
        exact hj (OrderedKnapsackCover.mem_prefix_iff.mpr (by simpa using (OrderedKnapsackCover.mem_prefix_iff.mp hj'')))
      simp [KnapsackCoverLifting.natCoeff, hj, hj']
  · -- The new last coordinate is off the cover because `t ≤ m`.
    simp [KnapsackCoverLifting.natCoeff, OrderedKnapsackCover.prefix, Nat.not_lt.mpr ht]

/-- Validity on the previous prefix stage transfers directly to the zero slice `x_last = 0`
when the next variable is already the literal last coordinate. -/
private theorem lastCoordinateZeroSliceValid
    {m : ℕ}
    (weights : Fin (m + 1) → ℕ)
    (capacity : ℕ)
    (α : Fin m → ℝ)
    (β : ℝ)
    (hvalid :
      is_valid_inequality
        (zero_one_knapsack_set (fun i : Fin m ↦ (weights i.castSucc : ℝ)) (capacity : ℝ))
        α
        β) :
    is_valid_inequality
      (zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) ∩
        last_coordinate_eq_set m 0)
      (Fin.snoc α 0)
      β := by
  apply is_valid_inequality_iff.mpr
  intro x hx
  rcases hx with ⟨hxS, hxlast⟩
  have hxlast0 : x (Fin.last m) = 0 := mem_last_coordinate_eq_set_iff.mp hxlast
  have hy_mem :
      (fun i : Fin m ↦ x i.castSucc) ∈
        zero_one_knapsack_set (fun i : Fin m ↦ (weights i.castSucc : ℝ)) (capacity : ℝ) := by
    rw [mem_zero_one_knapsack_set_iff] at hxS ⊢
    constructor
    · intro i
      simpa using hxS.1 i.castSucc
    · -- The zero slice deletes the last-coordinate term from the knapsack weight sum.
      simpa [Fin.sum_univ_castSucc, hxlast0] using hxS.2
  have hy_valid := is_valid_inequality_iff.mp hvalid hy_mem
  -- The lifted coefficient vector restricts to the old stage because the last coordinate vanishes.
  calc
    Fin.snoc α 0 ⬝ᵥ x = partial_lifting_value α x + 0 * x (Fin.last m) := by
      rw [dotProduct_last_coordinate_lifting_coeffs]
    _ = α ⬝ᵥ (fun i : Fin m ↦ x i.castSucc) := by
      simp [partial_lifting_value, dotProduct, hxlast0]
    _ ≤ β := hy_valid

/-- Once the zero slice is valid and the one slice satisfies the direct partial-value bound
`partial_lifting_value α x ≤ β - γ`, the coefficient `γ` yields a valid lifted inequality on
the whole binary knapsack set. -/
private theorem valid_of_zeroSlice_and_oneSliceBound
    {m : ℕ}
    (weights : Fin (m + 1) → ℕ)
    (capacity : ℕ)
    (α : Fin m → ℝ)
    (β γ : ℝ)
    (hzero :
      is_valid_inequality
        (zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) ∩
          last_coordinate_eq_set m 0)
        (Fin.snoc α 0)
        β)
    (hone :
      ∀ x : Fin (m + 1) → ℝ,
        x ∈ zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) →
          x (Fin.last m) = 1 →
            partial_lifting_value α x ≤ β - γ) :
    is_valid_inequality
      (zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
      (Fin.snoc α γ)
      β := by
  apply is_valid_inequality_iff.mpr
  intro x hx
  rw [mem_zero_one_knapsack_set_iff] at hx
  rcases hx.1 (Fin.last m) with hxlast0 | hxlast1
  · -- On the zero slice, the new coefficient vanishes and the old validity applies verbatim.
    have hx_zero :
        x ∈
          zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) ∩
            last_coordinate_eq_set m 0 := by
      exact ⟨by simpa [mem_zero_one_knapsack_set_iff] using hx,
        mem_last_coordinate_eq_set_iff.mpr hxlast0⟩
    have hzero_valid := is_valid_inequality_iff.mp hzero hx_zero
    calc
      Fin.snoc α γ ⬝ᵥ x = Fin.snoc α 0 ⬝ᵥ x := by
        rw [dotProduct_last_coordinate_lifting_coeffs, dotProduct_last_coordinate_lifting_coeffs]
        simp [hxlast0]
      _ ≤ β := hzero_valid
  · -- On the one slice, the supplied partial-value bound is exactly the missing slack.
    have hone_bound :
        partial_lifting_value α x ≤ β - γ :=
      hone x (by simpa [mem_zero_one_knapsack_set_iff] using hx) hxlast1
    calc
      Fin.snoc α γ ⬝ᵥ x = partial_lifting_value α x + γ := by
        rw [dotProduct_last_coordinate_lifting_coeffs, hxlast1]
        ring
      _ ≤ β := by linarith [hone_bound]

/-- The singleton point at the literal last coordinate is always a feasible binary knapsack
point when every individual weight is at most the capacity. -/
private theorem lastSingletonFeasible
    {m : ℕ}
    (weights : Fin (m + 1) → ℕ)
    (capacity : ℕ)
    (hweights_le : ∀ j, weights j ≤ capacity) :
    Pi.single (Fin.last m) (1 : ℝ) ∈
      zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) := by
  rw [mem_zero_one_knapsack_set_iff]
  constructor
  · intro i
    by_cases hi : i = Fin.last m
    · right
      subst hi
      simp
    · left
      simp [hi]
  · -- The singleton weight is exactly the last item weight, which is feasible by hypothesis.
    let x : Fin (m + 1) → ℝ := Pi.single (Fin.last m) (1 : ℝ)
    have hweight :
        ∑ i, (weights i : ℝ) * x i =
          weights (Fin.last m) := by
      calc
        ∑ i, (weights i : ℝ) * x i
            = (fun i ↦ (weights i : ℝ)) ⬝ᵥ x := by
                simp [dotProduct, x]
        _ = weights (Fin.last m) * 1 := by
              simp [x]
        _ = weights (Fin.last m) := by ring
    rw [hweight]
    exact_mod_cast hweights_le (Fin.last m)

/-- At the full-cover stage, the interval-index coefficient vector is just the cover indicator
of the ambient `Finset.univ`. -/
private theorem univCoverCoeff_eq_coverIndicator
    (h : Fin n → ℕ) :
    KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := n) n) h =
      cover_indicator Finset.univ := by
  have huniv : OrderedKnapsackCover.prefix (n := n) n = Finset.univ := by
    ext i
    simp [OrderedKnapsackCover.mem_prefix_iff]
  funext i
  simp [huniv, KnapsackCoverLifting.natCoeff, cover_indicator]

/-- Applying the generic cover-coefficient constructor to the already normalized interval-index
coefficient vector leaves it unchanged. -/
private theorem liftingCoeff_idempotent
    (C : Finset (Fin n))
    (h : Fin n → ℕ) :
    lifted_cover_inequality_coeff C (KnapsackCoverLifting.natCoeff C h) =
      KnapsackCoverLifting.natCoeff C h := by
  -- Both coefficient vectors are determined by the same cover-membership split.
  funext i
  by_cases hi : i ∈ C
  · simp [lifted_cover_inequality_coeff, hi]
  · simp [lifted_cover_inequality_coeff, KnapsackCoverLifting.natCoeff, hi]

/-- A nonempty equality face exposed by a coefficient having a unit coordinate has affine
dimension at most one below the ambient coordinate dimension. -/
private theorem faceSet_finrank_add_one_le
    {P : Set (Fin n → ℝ)}
    {c : Fin n → ℝ}
    {β : ℝ}
    (j : Fin n)
    (hcj : c j = 1)
    (hface : (face_set P c β).Nonempty) :
    Module.finrank ℝ (affineSpan ℝ (face_set P c β)).direction + 1 ≤ n := by
  rcases hface with ⟨x₀, hx₀⟩
  have hsubset : face_set P c β ⊆ {x : Fin n → ℝ | c ⬝ᵥ x = β} := by
    intro x hx
    exact (mem_face_set_iff.mp hx).2
  have hspanSubset :
      (affineSpan ℝ (face_set P c β) : Set (Fin n → ℝ)) ⊆
        {x : Fin n → ℝ | c ⬝ᵥ x = β} :=
    affineSpan_subset_hyperplane_of_subset hsubset
  have hx₀span : x₀ ∈ affineSpan ℝ (face_set P c β) :=
    subset_affineSpan ℝ _ hx₀
  have hdirection :
      (affineSpan ℝ (face_set P c β)).direction ≤
        LinearMap.ker (dotProductStrongDual c).toLinearMap := by
    -- Differences of two points in the equality hyperplane annihilate its exposing functional.
    intro v hv
    rw [LinearMap.mem_ker]
    rw [AffineSubspace.mem_direction_iff_eq_vsub_right hx₀span] at hv
    rcases hv with ⟨x, hxspan, rfl⟩
    have hxEq : c ⬝ᵥ x = β := hspanSubset hxspan
    have hx₀Eq : c ⬝ᵥ x₀ = β := (mem_face_set_iff.mp hx₀).2
    simp [dotProductStrongDual_apply, vsub_eq_sub, hxEq, hx₀Eq]
  have hsurjective : Function.Surjective (dotProductStrongDual c).toLinearMap := by
    -- The unit coordinate gives an explicit preimage of every scalar.
    intro y
    refine ⟨y • Pi.single j (1 : ℝ), ?_⟩
    simp [dotProductStrongDual_apply, dotProduct, Pi.single_apply, hcj]
  have hrange : LinearMap.range (dotProductStrongDual c).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurjective
  have hrangeFinrank :
      Module.finrank ℝ (LinearMap.range (dotProductStrongDual c).toLinearMap) = 1 := by
    rw [hrange, finrank_top]
    simp
  have hrankNull :=
    LinearMap.finrank_range_add_finrank_ker (dotProductStrongDual c).toLinearMap
  have hkernelFinrank :
      Module.finrank ℝ (LinearMap.ker (dotProductStrongDual c).toLinearMap) + 1 = n := by
    rw [hrangeFinrank] at hrankNull
    simpa [Module.finrank_fintype_fun_eq_card, add_comm] using hrankNull
  calc
    Module.finrank ℝ (affineSpan ℝ (face_set P c β)).direction + 1
        ≤ Module.finrank ℝ (LinearMap.ker (dotProductStrongDual c).toLinearMap) + 1 :=
          Nat.add_le_add_right (Submodule.finrank_mono hdirection) 1
    _ = n := hkernelFinrank

/-- In the base stage `C = univ`, the interval-index coefficient vector cuts out the same facet
as the minimal cover inequality on the ambient knapsack polytope. -/
private theorem univCoverFacetMembership
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (h : Fin n → ℕ)
    (hctx :
      OrderedKnapsackCover.IsSetup
        weights
        capacity
        (OrderedKnapsackCover.prefix (n := n) n)
        (OrderedKnapsackCover.prefixSum weights n (Nat.le_refl n))
        (OrderedKnapsackCover.excess weights capacity n (Nat.le_refl n))) :
    KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := n) n) h ∈
      facet_defining_liftings_of_cover_inequality
        (fun j ↦ (weights j : ℝ))
        (capacity : ℝ)
        (OrderedKnapsackCover.prefix (n := n) n) := by
  have hbase :=
    baseFacetData
      weights
      capacity
      (OrderedKnapsackCover.prefix (n := n) n)
      (OrderedKnapsackCover.prefixSum weights n (Nat.le_refl n))
      (OrderedKnapsackCover.excess weights capacity n (Nat.le_refl n))
      hctx
  rcases hctx with ⟨_, _, _, _, _, hweights_le, hCmin, _, _⟩
  have hn_two : 2 ≤ n := by
    simpa [OrderedKnapsackCover.card_prefix (n := n) n (Nat.le_refl n)] using
      cover_card_ge_two
        weights
        capacity
        hweights_le
        (OrderedKnapsackCover.prefix (n := n) n)
        hCmin.toIsKnapsackCover
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn_two
  rcases Nat.exists_eq_succ_of_ne_zero hn_pos.ne' with ⟨m, rfl⟩
  let C : Finset (Fin (m + 1)) := OrderedKnapsackCover.prefix (n := m + 1) (m + 1)
  let coeff : Fin (m + 1) → ℝ := cover_indicator C
  let P : Set (Fin (m + 1) → ℝ) :=
    zero_one_knapsack_polytope (fun j ↦ (weights j : ℝ)) (capacity : ℝ)
  let F : Set (Fin (m + 1) → ℝ) := face_set P coeff (cover_inequality_rhs C)
  have hC_univ : C = Finset.univ := by
    ext i
    constructor
    · intro hi
      simp
    · intro hi
      exact OrderedKnapsackCover.mem_prefix_iff.mpr i.isLt
  have hcoeff_eq :
      KnapsackCoverLifting.natCoeff C h = coeff := by
    rw [univCoverCoeff_eq_coverIndicator]
    exact congrArg cover_indicator hC_univ.symm
  have hvalidHull :
      is_valid_inequality P coeff (cover_inequality_rhs C) := by
    simpa [P, coeff, C] using hbase.2.1
  have hp_mem :
      ∀ j : Fin (m + 1), omitPoint C j ∈ F := by
    intro j
    have hj : j ∈ C := by
      simpa [C, OrderedKnapsackCover.mem_prefix_iff] using j.isLt
    refine (mem_face_set_iff).2 ⟨?_, ?_⟩
    · simpa only [P, zero_one_knapsack_polytope_eq_convexHull] using
        (subset_convexHull
          ℝ
          (zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
          (omitPoint_mem_zeroOneKnapsackSet weights capacity C hCmin hj))
    · simpa [coeff, coverIndicator_dot_eq_sum] using omitPoint_coverSum_eq_rhs C hj
  let p : Fin (m + 1) → Fin (m + 1) → ℝ := fun j ↦ omitPoint C j
  have hp_aff : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_linearIndependent_tail_sub p]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hcoord := congrArg (fun x : Fin (m + 1) → ℝ ↦ x i.succ) hg
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, omitPoint, Finset.mem_erase,
      ne_eq, Fin.succ_inj, OrderedKnapsackCover.mem_prefix_iff, Fin.val_succ, Order.lt_add_one_iff,
      Order.add_one_le_iff, Fin.is_lt, and_true, ite_not, Fin.succ_ne_zero, not_false_eq_true,
      and_self, ↓reduceIte, smul_eq_mul, Pi.zero_apply, p, C] at hcoord
    rw [Fintype.sum_eq_single i] at hcoord
    · simpa using hcoord
    · intro j hji
      simp [Ne.symm hji]
  have hF_nonempty : F.Nonempty := ⟨p 0, hp_mem 0⟩
  have hF_exposed : IsExposed ℝ P F := by
    simpa [F, P] using isExposed_face_set_of_valid_inequality hvalidHull
  have hdir_lower :
      m ≤ Module.finrank ℝ (affineSpan ℝ F).direction := by
    let u : Fin m → Fin (m + 1) → ℝ := fun i ↦ p i.succ - p 0
    have hu_dir :
        ∀ i : Fin m, u i ∈ (affineSpan ℝ F).direction := by
      intro i
      exact
        AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ F (hp_mem i.succ))
          (subset_affineSpan ℝ F (hp_mem 0))
    have hspan_le :
        Submodule.span ℝ (Set.range u) ≤ (affineSpan ℝ F).direction := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hu_dir i
    have hu_lin : LinearIndependent ℝ u := by
      simpa [u] using (affineIndependent_iff_linearIndependent_tail_sub p).mp hp_aff
    have hspan_finrank :
        Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = m := by
      simpa [u] using finrank_span_eq_card (R := ℝ) (b := u) hu_lin
    simpa [hspan_finrank] using Submodule.finrank_mono hspan_le
  have hdir_le :
      Module.finrank ℝ (affineSpan ℝ F).direction ≤ m := by
    have hcoeffZero : coeff 0 = 1 := by
      simp [coeff, C, cover_indicator]
    have hcodim :=
      faceSet_finrank_add_one_le
        (P := P)
        (c := coeff)
        (β := cover_inequality_rhs C)
        0
        hcoeffZero
        hF_nonempty
    have hcodim' : Module.finrank ℝ (affineSpan ℝ F).direction + 1 ≤ m + 1 := by
      simpa [F] using hcodim
    omega
  have hF_codim :
      Module.finrank ℝ (affineSpan ℝ F).direction + 1 =
        Module.finrank ℝ (affineSpan ℝ P).direction := by
    have hF_dim : Module.finrank ℝ (affineSpan ℝ F).direction = m :=
      le_antisymm hdir_le hdir_lower
    have hP_dim : Module.finrank ℝ (affineSpan ℝ P).direction = m + 1 := by
      have hover :
          zero_one_knapsack_overweight_indices
              (fun j ↦ (weights j : ℝ))
              (capacity : ℝ) = ∅ := by
        ext j
        simp [zero_one_knapsack_overweight_indices, hweights_le j]
      simpa [P, hover] using
        (zero_one_knapsack_polytope_finrank_direction_affineSpan
          (fun j ↦ (weights j : ℝ))
          (capacity : ℝ)
          (fun j ↦ by positivity)
          (by positivity))
    rw [hF_dim, hP_dim]
  refine (mem_facet_defining_liftings_of_cover_inequality_iff).2 ?_
  rw [lifted_cover_face, liftingCoeff_idempotent, hcoeff_eq]
  simpa [F, P] using (isFacetOf_iff).2 ⟨hF_nonempty, hF_exposed, hF_codim⟩

/-- Once the cover is already the whole index set, the displayed coefficient vector is valid on
the binary knapsack set because it is exactly the base cover inequality. -/
private theorem univCoverSetValid
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (h : Fin n → ℕ)
    (hctx :
      OrderedKnapsackCover.IsSetup
        weights
        capacity
        (OrderedKnapsackCover.prefix (n := n) n)
        (OrderedKnapsackCover.prefixSum weights n (Nat.le_refl n))
        (OrderedKnapsackCover.excess weights capacity n (Nat.le_refl n))) :
    is_valid_inequality
      (zero_one_knapsack_set (fun j ↦ (weights j : ℝ)) (capacity : ℝ))
      (KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := n) n) h)
      (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) n)) := by
  have hbase :=
    baseFacetData
      weights
      capacity
      (OrderedKnapsackCover.prefix (n := n) n)
      (OrderedKnapsackCover.prefixSum weights n (Nat.le_refl n))
      (OrderedKnapsackCover.excess weights capacity n (Nat.le_refl n))
      hctx
  have hcover_eq :
      cover_indicator (OrderedKnapsackCover.prefix (n := n) n) =
        cover_indicator Finset.univ := by
    have huniv : OrderedKnapsackCover.prefix (n := n) n = Finset.univ := by
      ext i
      simp [OrderedKnapsackCover.mem_prefix_iff]
    simp [huniv]
  have hcoeff_eq :
      KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := n) n) h =
        cover_indicator Finset.univ := by
    exact univCoverCoeff_eq_coverIndicator h
  apply is_valid_inequality_iff.mpr
  intro x hx
  have hxpoly :
      x ∈ zero_one_knapsack_polytope (fun j ↦ (weights j : ℝ)) (capacity : ℝ) := by
    rw [zero_one_knapsack_polytope_eq_convexHull]
    exact subset_convexHull ℝ _ hx
  simpa [hcoeff_eq, hcover_eq] using is_valid_inequality_iff.mp hbase.2.1 hxpoly

/-- After deleting an off-cover last coordinate, the shorter prefix cover is exactly the
`castSucc` image of the previous one. -/
private theorem cover_eq_castSuccImage
    {m t : ℕ}
    (ht : t ≤ m) :
    OrderedKnapsackCover.prefix (n := m + 1) t =
      (OrderedKnapsackCover.prefix (n := m) t).map
        Fin.castSuccEmb := by
  ext i
  rcases Fin.eq_castSucc_or_eq_last i with (⟨j, rfl⟩ | rfl)
  · simp [OrderedKnapsackCover.mem_prefix_iff]
  · simp [OrderedKnapsackCover.prefix, Nat.not_lt.mpr ht]

/-- Erasing a prefix-cover coordinate commutes with passing to the `castSucc` image. -/
private theorem cover_erase_eq_castSuccImage
    {m t : ℕ}
    (ht : t ≤ m)
    {j : Fin m} :
    ((OrderedKnapsackCover.prefix (n := m) t).erase j).map
        Fin.castSuccEmb =
      (OrderedKnapsackCover.prefix (n := m + 1) t).erase j.castSucc := by
  ext i
  rcases Fin.eq_castSucc_or_eq_last i with (⟨k, rfl⟩ | rfl)
  · simp [OrderedKnapsackCover.mem_prefix_iff]
  · simp [OrderedKnapsackCover.prefix, Nat.not_lt.mpr ht]

/-- Summing the prefix cover after deleting an off-cover last coordinate is unchanged by
passing to the shorter `castSucc`-indexed stage. -/
private theorem coverSum_castSucc_eq
    {m t : ℕ}
    (ht : t ≤ m)
    (weights : Fin (m + 1) → ℕ) :
    (OrderedKnapsackCover.prefix (n := m) t).sum (fun i : Fin m ↦ weights i.castSucc) =
      (OrderedKnapsackCover.prefix (n := m + 1) t).sum weights := by
  -- Package the `castSucc` transport once at the sum level instead of reopening `Finset.map`.
  rw [cover_eq_castSuccImage ht, Finset.sum_map]
  rfl

/-- Erasing a prefix-cover coordinate and summing the remaining weights is also stable under
the `castSucc` transport. -/
private theorem coverEraseSum_castSucc_eq
    {m t : ℕ}
    (ht : t ≤ m)
    (weights : Fin (m + 1) → ℕ)
    {j : Fin m} :
    (((OrderedKnapsackCover.prefix (n := m + 1) t).erase j.castSucc).sum weights) =
      (((OrderedKnapsackCover.prefix (n := m) t).erase j).sum fun i : Fin m ↦ weights i.castSucc) := by
  -- The erase transport uses the same `castSucc` image, so the transported sums coincide.
  rw [← cover_erase_eq_castSuccImage (m := m) (t := t) ht (j := j), Finset.sum_map]
  rfl

/-- The prefix partial sums are unchanged when the ambient index set is extended by one
off-cover last coordinate. -/
private theorem prefixSum_castSucc_eq
    {m t : ℕ}
    (ht : t ≤ m)
    (weights : Fin (m + 1) → ℕ) :
    OrderedKnapsackCover.prefixSum (fun i : Fin m ↦ weights i.castSucc) t ht =
      OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) := by
  funext s
  unfold OrderedKnapsackCover.prefixSum
  apply Finset.sum_congr rfl
  intro ℓ hℓ
  by_cases hlt : ℓ < t
  · simp [hlt]
  · simp [hlt]

/-- The cover excess is unchanged when an off-cover last coordinate is deleted from the ambient
stage. -/
private theorem coverExcess_castSucc_eq
    {m t : ℕ}
    (ht : t ≤ m)
    (weights : Fin (m + 1) → ℕ)
    (capacity : ℕ) :
    OrderedKnapsackCover.excess
        (fun i : Fin m ↦ weights i.castSucc)
        capacity
        t
        ht =
      OrderedKnapsackCover.excess
        weights
        capacity
        t
        (Nat.le_trans ht (Nat.le_succ m)) := by
  -- Both cover excesses are defined from the same transported prefix partial sums.
  simp [OrderedKnapsackCover.excess, prefixSum_castSucc_eq ht weights]

/-- The prefix minimal-cover structure survives after deleting an off-cover last coordinate. -/
private theorem minimalCover_castSucc
    {m t : ℕ}
    (capacity : ℕ)
    (ht : t ≤ m)
    (weights : Fin (m + 1) → ℕ)
    (hCmin : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix (n := m + 1) t)) :
    IsMinimalKnapsackCover
      (fun i : Fin m ↦ weights i.castSucc)
      capacity
      (OrderedKnapsackCover.prefix (n := m) t) := by
  refine (isMinimalKnapsackCover_iff _ _ _).2 ?_
  constructor
  · rw [isKnapsackCover_iff]
    have hsum_eq :
        (OrderedKnapsackCover.prefix (n := m) t).sum (fun i : Fin m ↦ weights i.castSucc) =
          (OrderedKnapsackCover.prefix (n := m + 1) t).sum weights := by
      exact coverSum_castSucc_eq ht weights
    have hcover :
        capacity < (OrderedKnapsackCover.prefix (n := m + 1) t).sum weights :=
      (isKnapsackCover_iff weights capacity
        (OrderedKnapsackCover.prefix (n := m + 1) t)).mp hCmin.toIsKnapsackCover
    simpa [hsum_eq] using hcover
  · intro j hj
    have hj' : j.castSucc ∈ OrderedKnapsackCover.prefix (n := m + 1) t := by
      simpa [OrderedKnapsackCover.mem_prefix_iff] using hj
    have herase := hCmin.erase_sum_le j.castSucc hj'
    simpa [coverEraseSum_castSucc_eq ht weights (j := j)] using herase

/-- The cover-weight ordering also restricts to the old coordinates after deleting an off-cover
last variable. -/
private theorem coverWeightsDescending_castSucc
    {m t : ℕ}
    (ht : t ≤ m)
    (weights : Fin (m + 1) → ℕ)
    (hdescending :
      OrderedKnapsackCover.HasDescendingWeights weights (Nat.le_trans ht (Nat.le_succ m))) :
    OrderedKnapsackCover.HasDescendingWeights
      (fun i : Fin m ↦ weights i.castSucc)
      ht := by
  intro i j hij
  simpa [OrderedKnapsackCover.HasDescendingWeights, OrderedKnapsackCover.prefixWeights] using hdescending hij

/-- The interval-index data on the shorter prefix stage is exactly the restriction of the
current stage to the old coordinates. -/
private theorem intervalIndices_castSucc
    {m t : ℕ}
    (ht : t ≤ m)
    (weights : Fin (m + 1) → ℕ)
    (h : Fin (m + 1) → ℕ)
    (hinterval :
      HasIntervalIndices
        weights
        (OrderedKnapsackCover.prefix (n := m + 1) t)
        (OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)))
        h) :
    HasIntervalIndices
      (fun i : Fin m ↦ weights i.castSucc)
      (OrderedKnapsackCover.prefix (n := m) t)
      (OrderedKnapsackCover.prefixSum (fun i : Fin m ↦ weights i.castSucc) t ht)
      (fun i : Fin m ↦ h i.castSucc) := by
  intro j hj
  have hj' : j.castSucc ∉ OrderedKnapsackCover.prefix (n := m + 1) t := by
    simpa [OrderedKnapsackCover.mem_prefix_iff] using hj
  simpa [prefixSum_castSucc_eq ht weights] using hinterval j.castSucc hj'

/-- The positive and capacity-bounded weight assumptions also restrict to the shorter prefix
stage. -/
private theorem castSuccWeightBounds
    {m : ℕ}
    (weights : Fin (m + 1) → ℕ)
    (capacity : ℕ)
    (hweights_pos : ∀ j, 0 < weights j)
    (hweights_le : ∀ j, weights j ≤ capacity) :
      (∀ j : Fin m, 0 < weights j.castSucc) ∧
      (∀ j : Fin m, weights j.castSucc ≤ capacity) := by
  exact ⟨fun j ↦ hweights_pos j.castSucc, fun j ↦ hweights_le j.castSucc⟩

/-- On the literal one slice `x_last = 1`, the old coordinates consume at most the residual
capacity left after paying for the last coordinate, hence also after paying for the interval
lower bound `μ_{h(last)}`. -/
private theorem oneSliceResidualCapacity
    {m t : ℕ}
    (weights : Fin (m + 1) → ℕ)
    (capacity : ℕ)
    (ht : t ≤ m)
    (h : Fin (m + 1) → ℕ)
    (hinterval :
      HasIntervalIndices
        weights
        (OrderedKnapsackCover.prefix (n := m + 1) t)
        (OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)))
        h) :
    ∀ x : Fin (m + 1) → ℝ,
      x ∈ zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) →
        x (Fin.last m) = 1 →
          ∑ i : Fin m, (weights i.castSucc : ℝ) * x i.castSucc ≤
            (capacity : ℝ) -
              OrderedKnapsackCover.prefixSum
                weights
                t
                (Nat.le_trans ht (Nat.le_succ m))
                (h (Fin.last m)) := by
  intro x hx hxlast
  have hjLast : Fin.last m ∉ OrderedKnapsackCover.prefix (n := m + 1) t := by
    simp [OrderedKnapsackCover.prefix, Nat.not_lt.mpr ht]
  have hlast_mu_le_nat :
      OrderedKnapsackCover.prefixSum
          weights
          t
          (Nat.le_trans ht (Nat.le_succ m))
          (h (Fin.last m)) ≤
        weights (Fin.last m) := by
    exact (hinterval (Fin.last m) hjLast).1
  have hlast_mu_le :
      (OrderedKnapsackCover.prefixSum
          weights
          t
          (Nat.le_trans ht (Nat.le_succ m))
          (h (Fin.last m)) : ℝ) ≤
        weights (Fin.last m) := by
    exact_mod_cast hlast_mu_le_nat
  rw [mem_zero_one_knapsack_set_iff] at hx
  have hweight_split :
      ∑ i, (weights i : ℝ) * x i =
        ∑ i : Fin m, (weights i.castSucc : ℝ) * x i.castSucc +
          (weights (Fin.last m) : ℝ) * x (Fin.last m) := by
    simpa [add_comm, add_left_comm, add_assoc] using
      (Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) ↦ (weights i : ℝ) * x i))
  have hresidual_last :
      ∑ i : Fin m, (weights i.castSucc : ℝ) * x i.castSucc + weights (Fin.last m) ≤ capacity := by
    -- Splitting the knapsack weight once isolates the old-coordinate contribution.
    have hxcapacity := hx.2
    rw [hweight_split, hxlast] at hxcapacity
    simpa using hxcapacity
  -- Replacing the last-coordinate weight by the weaker lower bound `μ_{h(last)}` yields the
  -- residual-capacity inequality needed in the one-slice argument.
  linarith

/-- The zero-extended sequence of ordered cover weights remains antitone on natural-number
indices. -/
private theorem extendedCoverWeight_antitone
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n)
    (hdescending : OrderedKnapsackCover.HasDescendingWeights weights ht) :
    Antitone (fun i : ℕ ↦ if hi : i < t then weights ⟨i, Nat.lt_of_lt_of_le hi ht⟩ else 0) := by
  intro i j hij
  by_cases hj : j < t
  · have hi : i < t := Nat.lt_of_le_of_lt hij hj
    have hordered := hdescending (show (⟨i, hi⟩ : Fin t) ≤ ⟨j, hj⟩ by exact hij)
    simpa [OrderedKnapsackCover.HasDescendingWeights, OrderedKnapsackCover.prefixWeights, hi, hj] using hordered
  · by_cases hi : i < t
    · simp [hi, hj]
    · simp [hi, hj]

/-- The ordered prefix sums are monotone in their length. -/
private theorem prefixSum_mono
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n)
    {a b : ℕ}
    (hab : a ≤ b) :
    OrderedKnapsackCover.prefixSum weights t ht a ≤ OrderedKnapsackCover.prefixSum weights t ht b := by
  -- Extend the shorter range inside the longer one; every omitted summand is nonnegative.
  unfold OrderedKnapsackCover.prefixSum
  exact
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hab)
      (fun _ _ _ ↦ Nat.zero_le _)

/-- Partial sums of descending cover weights are subadditive, including after the sequence has
stabilized at the cover length. -/
private theorem prefixSum_add_le_add_prefixSum
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n)
    (hdescending : OrderedKnapsackCover.HasDescendingWeights weights ht)
    (a b : ℕ) :
    OrderedKnapsackCover.prefixSum weights t ht (a + b) ≤
      OrderedKnapsackCover.prefixSum weights t ht a + OrderedKnapsackCover.prefixSum weights t ht b := by
  let f : ℕ → ℕ :=
    fun i ↦ if hi : i < t then weights ⟨i, Nat.lt_of_lt_of_le hi ht⟩ else 0
  have hf : Antitone f := by
    simpa [f] using extendedCoverWeight_antitone weights t ht hdescending
  have htail :
      (Finset.range b).sum (fun i ↦ f (a + i)) ≤ (Finset.range b).sum f := by
    refine Finset.sum_le_sum ?_
    intro i hi
    exact hf (Nat.le_add_left i a)
  -- Split the longer prefix at `a`; antitonicity bounds the translated tail by the first `b` terms.
  simpa [OrderedKnapsackCover.prefixSum, f, Finset.sum_range_add] using
    Nat.add_le_add_left htail ((Finset.range a).sum f)

/-- The `i`-th element of a strictly increasing finite enumeration has natural value at least
`i`. -/
private theorem fin_le_strictMono_val
    {q r : ℕ}
    (f : Fin q → Fin r)
    (hf : StrictMono f)
    (i : Fin q) :
    (i : ℕ) ≤ (f i : ℕ) := by
  have haux : ∀ k, ∀ hk : k < q, k ≤ (f ⟨k, hk⟩ : ℕ) := by
    intro k
    induction k with
    | zero =>
        intro hk
        exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have hk' : k < q := Nat.lt_trans (Nat.lt_succ_self k) hk
        have hstep : f ⟨k, hk'⟩ < f ⟨k + 1, hk⟩ := by
          exact hf (by simp)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hk') hstep)
  exact haux i i.isLt

/-- Among descending prefix weights, any selected cover subset weighs at most the initial
prefix having the same cardinality. -/
private theorem coverSubset_sum_le_prefixSum_card
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n)
    (hdescending : OrderedKnapsackCover.HasDescendingWeights weights ht)
    (S : Finset (Fin n))
    (hS : S ⊆ OrderedKnapsackCover.prefix t) :
    S.sum weights ≤ OrderedKnapsackCover.prefixSum weights t ht S.card := by
  classical
  have hcard : S.card ≤ t := by
    calc
      S.card ≤ (OrderedKnapsackCover.prefix (n := n) t).card := Finset.card_le_card hS
      _ = t := OrderedKnapsackCover.card_prefix t ht
  let e : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  have hterm :
      ∀ i : Fin S.card, weights (e i) ≤ weights (i.castLE (Nat.le_trans hcard ht)) := by
    intro i
    have heiMem : e i ∈ OrderedKnapsackCover.prefix (n := n) t :=
      hS (by simp [e])
    let ei : Fin t := ⟨(e i : ℕ), OrderedKnapsackCover.mem_prefix_iff.mp heiMem⟩
    have hie : i.castLE hcard ≤ ei := by
      rw [Fin.le_iff_val_le_val]
      exact fin_le_strictMono_val e e.strictMono i
    have hweight := hdescending hie
    simpa [OrderedKnapsackCover.HasDescendingWeights, OrderedKnapsackCover.prefixWeights, e, ei] using hweight
  calc
    S.sum weights = ∑ i : Fin S.card, weights (e i) := by
      calc
        S.sum weights =
            ((Finset.univ : Finset (Fin S.card)).map (S.orderEmbOfFin rfl).toEmbedding).sum
              weights := by rw [S.map_orderEmbOfFin_univ rfl]
        _ = ∑ i : Fin S.card, weights (e i) := by
          rw [Finset.sum_map]
          rfl
    _ ≤ ∑ i : Fin S.card, weights (i.castLE (Nat.le_trans hcard ht)) := by
      exact Finset.sum_le_sum fun i _ ↦ hterm i
    _ = OrderedKnapsackCover.prefixSum weights t ht S.card := by
      rw [OrderedKnapsackCover.prefixSum, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i hi
      have hit : (i : ℕ) < t := Nat.lt_of_lt_of_le i.isLt hcard
      rw [dif_pos hit]
      exact congrArg weights (Fin.ext rfl)

/-- A selected part of the cover pays for the terminal block of cover weights having the same
cardinality. -/
private theorem prefixSum_le_selectedCoverWeight_add
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n)
    (hdescending : OrderedKnapsackCover.HasDescendingWeights weights ht)
    (A : Finset (Fin n))
    (hA : A ⊆ OrderedKnapsackCover.prefix t) :
    OrderedKnapsackCover.prefixSum weights t ht t ≤
      A.sum weights + OrderedKnapsackCover.prefixSum weights t ht (t - A.card) := by
  let B := OrderedKnapsackCover.prefix (n := n) t \ A
  have hB : B ⊆ OrderedKnapsackCover.prefix (n := n) t := Finset.sdiff_subset
  have hcard : A.card ≤ t := by
    rw [← OrderedKnapsackCover.card_prefix t ht]
    exact Finset.card_le_card hA
  have hBcard : B.card = t - A.card := by
    rw [show B = OrderedKnapsackCover.prefix (n := n) t \ A by rfl, Finset.card_sdiff]
    rw [Finset.inter_eq_left.mpr hA, OrderedKnapsackCover.card_prefix t ht]
  have hBupper : B.sum weights ≤ OrderedKnapsackCover.prefixSum weights t ht (t - A.card) := by
    simpa [hBcard] using
      coverSubset_sum_le_prefixSum_card weights t ht hdescending B hB
  have hsplit : B.sum weights + A.sum weights = OrderedKnapsackCover.prefixSum weights t ht t := by
    calc
      B.sum weights + A.sum weights = (OrderedKnapsackCover.prefix (n := n) t).sum weights := by
        simpa [B] using Finset.sum_sdiff hA (f := weights)
      _ = OrderedKnapsackCover.prefixSum weights t ht t := OrderedKnapsackCover.sum_prefix_eq_prefixSum weights t ht
  omega

/-- The interval lower bounds make the selected off-cover items pay for the prefix sum indexed
by their total lifting score. -/
private theorem prefixSum_selectedOutsideScore_le_weight
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n)
    (hdescending : OrderedKnapsackCover.HasDescendingWeights weights ht)
    (h : Fin n → ℕ)
    (hintervalLower :
      ∀ j, j ∉ OrderedKnapsackCover.prefix (n := n) t → OrderedKnapsackCover.prefixSum weights t ht (h j) ≤ weights j)
    (B : Finset (Fin n))
    (hB : ∀ j ∈ B, j ∉ OrderedKnapsackCover.prefix (n := n) t) :
    OrderedKnapsackCover.prefixSum weights t ht (B.sum h) ≤ B.sum weights := by
  classical
  induction B using Finset.induction_on with
  | empty =>
      simp [OrderedKnapsackCover.prefixSum]
  | @insert j B hj ih =>
      have hjOutside : j ∉ OrderedKnapsackCover.prefix (n := n) t := hB j (Finset.mem_insert_self j B)
      have hBOld : ∀ i ∈ B, i ∉ OrderedKnapsackCover.prefix (n := n) t := by
        intro i hi
        exact hB i (Finset.mem_insert_of_mem hi)
      have hsubadd :=
        prefixSum_add_le_add_prefixSum weights t ht hdescending (B.sum h) (h j)
      calc
        OrderedKnapsackCover.prefixSum weights t ht ((insert j B).sum h)
            = OrderedKnapsackCover.prefixSum weights t ht (B.sum h + h j) := by
                simp [Finset.sum_insert, hj, add_comm]
        _ ≤ OrderedKnapsackCover.prefixSum weights t ht (B.sum h) + OrderedKnapsackCover.prefixSum weights t ht (h j) := hsubadd
        _ ≤ B.sum weights + weights j :=
          Nat.add_le_add (ih hBOld) (hintervalLower j hjOutside)
        _ = (insert j B).sum weights := by
          simp [Finset.sum_insert, hj, add_comm]

/-- Enough selected lifting-score units, together with an initial prefix of length `k`, carry
at least the full cover weight. -/
private theorem prefixSum_le_selectedWeight_add
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n)
    (hdescending : OrderedKnapsackCover.HasDescendingWeights weights ht)
    (h : Fin n → ℕ)
    (hintervalLower :
      ∀ j, j ∉ OrderedKnapsackCover.prefix (n := n) t → OrderedKnapsackCover.prefixSum weights t ht (h j) ≤ weights j)
    (S : Finset (Fin n))
    (k : ℕ)
    (hscore :
      t ≤ k + ((S ∩ OrderedKnapsackCover.prefix t).card + (S \ OrderedKnapsackCover.prefix t).sum h)) :
    OrderedKnapsackCover.prefixSum weights t ht t ≤ S.sum weights + OrderedKnapsackCover.prefixSum weights t ht k := by
  let A := S ∩ OrderedKnapsackCover.prefix (n := n) t
  let B := S \ OrderedKnapsackCover.prefix (n := n) t
  have hA : A ⊆ OrderedKnapsackCover.prefix (n := n) t := Finset.inter_subset_right
  have hB : ∀ j ∈ B, j ∉ OrderedKnapsackCover.prefix (n := n) t := by
    intro j hj
    exact (Finset.mem_sdiff.mp hj).2
  have hcover := prefixSum_le_selectedCoverWeight_add weights t ht hdescending A hA
  have hoff :=
    prefixSum_selectedOutsideScore_le_weight
      weights t ht hdescending h hintervalLower B hB
  have hremaining : t - A.card ≤ B.sum h + k := by
    dsimp [A, B]
    omega
  have hmono := prefixSum_mono weights t ht hremaining
  have hsplit := prefixSum_add_le_add_prefixSum weights t ht hdescending (B.sum h) k
  have htail :
      OrderedKnapsackCover.prefixSum weights t ht (t - A.card) ≤ B.sum weights + OrderedKnapsackCover.prefixSum weights t ht k := by
    calc
      OrderedKnapsackCover.prefixSum weights t ht (t - A.card)
          ≤ OrderedKnapsackCover.prefixSum weights t ht (B.sum h + k) := hmono
      _ ≤ OrderedKnapsackCover.prefixSum weights t ht (B.sum h) + OrderedKnapsackCover.prefixSum weights t ht k := hsplit
      _ ≤ B.sum weights + OrderedKnapsackCover.prefixSum weights t ht k := Nat.add_le_add_right hoff _
  have hpartition : A.sum weights + B.sum weights = S.sum weights := by
    have hdiff : S \ A = B := by
      ext i
      simp [A, B]
    calc
      A.sum weights + B.sum weights = (S \ A).sum weights + A.sum weights := by
        rw [hdiff]
        exact Nat.add_comm _ _
      _ = S.sum weights := Finset.sum_sdiff Finset.inter_subset_left
  omega

/-- An off-cover interval index is strictly below the cover length. -/
private theorem intervalIndex_succ_le
    (weights : Fin n → ℕ)
    (t : ℕ)
    (ht : t ≤ n)
    (h : Fin n → ℕ)
    (hinterval :
      HasIntervalIndices weights (OrderedKnapsackCover.prefix (n := n) t)
        (OrderedKnapsackCover.prefixSum weights t ht) h)
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix (n := n) t) :
    h j + 1 ≤ t := by
  by_contra hnot
  have ht_le_hj : t ≤ h j := by omega
  have ht_le_hjSucc : t ≤ h j + 1 := by omega
  have hμj := OrderedKnapsackCover.prefixSum_eq_of_ge weights t ht (h j) ht_le_hj
  have hμjSucc := OrderedKnapsackCover.prefixSum_eq_of_ge weights t ht (h j + 1) ht_le_hjSucc
  have hjInterval := hinterval j hj
  rw [hμj, hμjSucc] at hjInterval
  omega

/-- On the one slice of the successor prefix stage, feasibility bounds the old partial lifting
value by the remaining cover slack. -/
private theorem stageOneSliceUpperBound
    {m t : ℕ}
    (weights : Fin (m + 1) → ℕ)
    (capacity : ℕ)
    (ht : t ≤ m)
    (hCmin : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix (n := m + 1) t))
    (hdescending :
      OrderedKnapsackCover.HasDescendingWeights weights (Nat.le_trans ht (Nat.le_succ m)))
    (h : Fin (m + 1) → ℕ)
    (hinterval :
      HasIntervalIndices
        weights
        (OrderedKnapsackCover.prefix (n := m + 1) t)
        (OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)))
        h) :
    ∀ x : Fin (m + 1) → ℝ,
      x ∈ zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) →
        x (Fin.last m) = 1 →
          partial_lifting_value
              (KnapsackCoverLifting.natCoeff
                (OrderedKnapsackCover.prefix (n := m) t)
                (fun i : Fin m ↦ h i.castSucc))
              x ≤
            cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m + 1) t) - h (Fin.last m) := by
  classical
  intro x hx hxlast
  have hresidual :=
    oneSliceResidualCapacity
      weights
      capacity
      ht
      h
      hinterval
      x
      hx
      hxlast
  let oldWeights : Fin m → ℕ := fun i ↦ weights i.castSucc
  let oldIndices : Fin m → ℕ := fun i ↦ h i.castSucc
  let oldCover : Finset (Fin m) := OrderedKnapsackCover.prefix t
  let selected : Finset (Fin m) := Finset.univ.filter fun i ↦ x i.castSucc = 1
  let score : ℕ :=
    (selected ∩ oldCover).card + (selected \ oldCover).sum oldIndices
  have hxBinary : ∀ i : Fin m, x i.castSucc = 0 ∨ x i.castSucc = 1 := by
    have hx' := hx
    rw [mem_zero_one_knapsack_set_iff] at hx'
    intro i
    exact hx'.1 i.castSucc
  have hxOne : ∀ {i : Fin m}, i ∈ selected → x i.castSucc = 1 := by
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hxZero : ∀ {i : Fin m}, i ∉ selected → x i.castSucc = 0 := by
    intro i hi
    rcases hxBinary i with hiZero | hiOne
    · exact hiZero
    · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiOne⟩))
  have hcoverPart :
      oldCover.sum (fun i ↦ x i.castSucc) = ((selected ∩ oldCover).card : ℝ) := by
    calc
      oldCover.sum (fun i ↦ x i.castSucc) =
          oldCover.sum (fun i ↦ if i ∈ selected then (1 : ℝ) else 0) := by
            apply Finset.sum_congr rfl
            intro i hi
            by_cases hiSelected : i ∈ selected
            · simp [hiSelected, hxOne hiSelected]
            · simp [hiSelected, hxZero hiSelected]
      _ = ((oldCover ∩ selected).card : ℝ) := by
            simp
      _ = ((selected ∩ oldCover).card : ℝ) := by
            rw [Finset.inter_comm]
  have hoffCoverPart :
      (Finset.univ \ oldCover).sum
          (fun i ↦ (oldIndices i : ℝ) * x i.castSucc) =
        (((selected \ oldCover).sum oldIndices : ℕ) : ℝ) := by
    calc
      (Finset.univ \ oldCover).sum (fun i ↦ (oldIndices i : ℝ) * x i.castSucc) =
          (Finset.univ \ oldCover).sum
            (fun i ↦ if i ∈ selected then (oldIndices i : ℝ) else 0) := by
              apply Finset.sum_congr rfl
              intro i hi
              by_cases hiSelected : i ∈ selected
              · simp [hiSelected, hxOne hiSelected]
              · simp [hiSelected, hxZero hiSelected]
      _ = ((selected \ oldCover).sum fun i ↦ (oldIndices i : ℝ)) := by
            rw [← Finset.sum_filter]
            congr 1
            ext i
            simp [and_comm]
      _ = (((selected \ oldCover).sum oldIndices : ℕ) : ℝ) := by
            rw [Nat.cast_sum]
  have hpartial :
      partial_lifting_value
          (KnapsackCoverLifting.natCoeff oldCover oldIndices)
          x = (score : ℝ) := by
    have hsplit :=
      KnapsackCoverLifting.natCoeff_dotProduct
        oldCover oldIndices (fun i : Fin m ↦ x i.castSucc)
    rw [partial_lifting_value_eq_sum]
    change
      KnapsackCoverLifting.natCoeff oldCover oldIndices ⬝ᵥ (fun i : Fin m ↦ x i.castSucc) =
        (score : ℝ)
    rw [hsplit, hcoverPart, hoffCoverPart]
    simp [score]
  have hweightSelected :
      ∑ i : Fin m, (oldWeights i : ℝ) * x i.castSucc =
        ((selected.sum oldWeights : ℕ) : ℝ) := by
    calc
      ∑ i : Fin m, (oldWeights i : ℝ) * x i.castSucc =
          ∑ i : Fin m, if i ∈ selected then (oldWeights i : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro i hi
            by_cases hiSelected : i ∈ selected
            · simp [hiSelected, hxOne hiSelected]
            · simp [hiSelected, hxZero hiSelected]
      _ = selected.sum (fun i ↦ (oldWeights i : ℝ)) := by
            simp only [selected, Finset.sum_filter, Finset.mem_filter, Finset.mem_univ,
              true_and]
      _ = ((selected.sum oldWeights : ℕ) : ℝ) := by
            norm_cast
  have hlastOutside : Fin.last m ∉ OrderedKnapsackCover.prefix (n := m + 1) t := by
    simp [OrderedKnapsackCover.mem_prefix_iff, Nat.not_lt.mpr ht]
  have hlastIndex : h (Fin.last m) + 1 ≤ t :=
    intervalIndex_succ_le
      weights t (Nat.le_trans ht (Nat.le_succ m)) h hinterval hlastOutside
  have htargetNat : score ≤ t - 1 - h (Fin.last m) := by
    by_contra hnot
    have hscoreThreshold : t ≤ h (Fin.last m) + score := by
      omega
    have hdescendingOld := coverWeightsDescending_castSucc ht weights hdescending
    have hintervalOld := intervalIndices_castSucc ht weights h hinterval
    have hmajor :
        OrderedKnapsackCover.prefixSum oldWeights t ht t ≤
          selected.sum oldWeights + OrderedKnapsackCover.prefixSum oldWeights t ht (h (Fin.last m)) := by
      exact
        prefixSum_le_selectedWeight_add
          oldWeights
          t
          ht
          hdescendingOld
          oldIndices
          (fun j hj ↦ (hintervalOld j hj).1)
          selected
          (h (Fin.last m))
          (by simpa [score, add_comm, add_left_comm, add_assoc] using hscoreThreshold)
    have hselectedWithPrefixLe :
        selected.sum oldWeights + OrderedKnapsackCover.prefixSum oldWeights t ht (h (Fin.last m)) ≤ capacity := by
      have hreal :
          ((selected.sum oldWeights + OrderedKnapsackCover.prefixSum oldWeights t ht (h (Fin.last m)) : ℕ) : ℝ) ≤
            capacity := by
        rw [Nat.cast_add, ← hweightSelected]
        rw [prefixSum_castSucc_eq ht weights]
        dsimp [oldWeights]
        linarith
      exact_mod_cast hreal
    have hcapacityLt :
        capacity < OrderedKnapsackCover.prefixSum oldWeights t ht t := by
      have hcover :
          IsKnapsackCover oldWeights capacity (OrderedKnapsackCover.prefix (n := m) t) :=
        (minimalCover_castSucc capacity ht weights hCmin).toIsKnapsackCover
      have hcoverLt :=
        (isKnapsackCover_iff oldWeights capacity (OrderedKnapsackCover.prefix (n := m) t)).mp hcover
      simpa [OrderedKnapsackCover.sum_prefix_eq_prefixSum oldWeights t ht] using hcoverLt
    omega
  have htargetReal :
      (score : ℝ) ≤ (t : ℝ) - 1 - h (Fin.last m) := by
    have hlastLe : h (Fin.last m) ≤ t - 1 := by omega
    calc
      (score : ℝ) ≤ ((t - 1 - h (Fin.last m) : ℕ) : ℝ) := by exact_mod_cast htargetNat
      _ = (t : ℝ) - 1 - h (Fin.last m) := by
        rw [Nat.cast_sub hlastLe, Nat.cast_sub (by omega : 1 ≤ t)]
        norm_num
  have hpartial' :
      partial_lifting_value
          (KnapsackCoverLifting.natCoeff
            (OrderedKnapsackCover.prefix (n := m) t)
            (fun i : Fin m ↦ h i.castSucc))
          x = (score : ℝ) := by
    simpa [oldCover, oldIndices] using hpartial
  rw [hpartial', cover_inequality_rhs_eq,
    OrderedKnapsackCover.card_prefix (n := m + 1) t (Nat.le_trans ht (Nat.le_succ m))]
  exact htargetReal

/-- The interval-index coefficients yield a valid lifted cover inequality on the binary
knapsack set and hence on its convex hull. -/
private theorem setValidOfIntervalIndicesNormalized
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n)
    (hweights_pos : ∀ j, 0 < weights j)
    (hweights_le : ∀ j, weights j ≤ capacity)
    (hCmin : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix (n := n) t))
    (hdescending : OrderedKnapsackCover.HasDescendingWeights weights ht)
    (h : Fin n → ℕ)
    (hinterval :
      HasIntervalIndices
        weights
        (OrderedKnapsackCover.prefix (n := n) t)
        (OrderedKnapsackCover.prefixSum weights t ht)
        h) :
    is_valid_inequality
      (zero_one_knapsack_set (fun j ↦ (weights j : ℝ)) (capacity : ℝ))
      (KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := n) t) h)
      (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t)) := by
  rcases Nat.exists_eq_add_of_le ht with ⟨m, rfl⟩
  -- Induct on the number of off-cover coordinates.
  let go :
      ∀ m : ℕ,
        ∀ weights : Fin (t + m) → ℕ,
          OrderedKnapsackCover.HasDescendingWeights weights (Nat.le_add_right t m) →
          (∀ j, 0 < weights j) →
          (∀ j, weights j ≤ capacity) →
          IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix (n := t + m) t) →
          ∀ h : Fin (t + m) → ℕ,
            HasIntervalIndices
              weights
              (OrderedKnapsackCover.prefix (n := t + m) t)
              (OrderedKnapsackCover.prefixSum weights t (Nat.le_add_right t m))
              h →
              is_valid_inequality
                (zero_one_knapsack_set (fun j ↦ (weights j : ℝ)) (capacity : ℝ))
                (KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := t + m) t) h)
                (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := t + m) t)) := by
    intro m
    induction m with
    | zero =>
        -- In the base stage the cover is the whole index set, so the lifted coefficients reduce
        -- to the original cover inequality.
        intro weights hdescending hweights_pos hweights_le hCmin h hinterval
        apply is_valid_inequality_iff.mpr
        intro x hx
        have hxpoly :
            x ∈ zero_one_knapsack_polytope (fun j ↦ (weights j : ℝ)) (capacity : ℝ) := by
          rw [zero_one_knapsack_polytope_eq_convexHull]
          exact subset_convexHull ℝ _ hx
        have hvalid_poly :
            is_valid_inequality
              (zero_one_knapsack_polytope (fun j ↦ (weights j : ℝ)) (capacity : ℝ))
              (cover_indicator (OrderedKnapsackCover.prefix (n := t) t))
              (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := t) t)) := by
          exact
            coverInequality_validOnKnapsackPolytope
              weights
              capacity
              (OrderedKnapsackCover.prefix (n := t) t)
              hCmin.toIsKnapsackCover
        have hcoeff_eq :
            KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := t) t) h =
              cover_indicator (OrderedKnapsackCover.prefix (n := t) t) := by
          have huniv : OrderedKnapsackCover.prefix (n := t) t = Finset.univ := by
            ext i
            simp [OrderedKnapsackCover.mem_prefix_iff]
          simpa [huniv] using univCoverCoeff_eq_coverIndicator h
        simpa [hcoeff_eq] using is_valid_inequality_iff.mp hvalid_poly hxpoly
    | succ m ih =>
        intro weights hdescending hweights_pos hweights_le hCmin h hinterval
        let αPrev : Fin (t + m) → ℝ :=
          KnapsackCoverLifting.natCoeff
            (OrderedKnapsackCover.prefix (n := t + m) t)
            (fun i : Fin (t + m) ↦ h i.castSucc)
        have hcastBounds :=
          castSuccWeightBounds weights capacity hweights_pos hweights_le
        have hvalidPrev :
            is_valid_inequality
              (zero_one_knapsack_set
                (fun j : Fin (t + m) ↦ (weights j.castSucc : ℝ))
                (capacity : ℝ))
              αPrev
              (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := t + m) t)) := by
          -- Restrict the theorem to the old coordinates and apply the induction hypothesis there.
          exact
            ih
              (fun j : Fin (t + m) ↦ weights j.castSucc)
              (coverWeightsDescending_castSucc
                (Nat.le_add_right t m)
                weights
                hdescending)
              hcastBounds.1
              hcastBounds.2
              (minimalCover_castSucc
                capacity
                (Nat.le_add_right t m)
                weights
                hCmin)
              (fun j : Fin (t + m) ↦ h j.castSucc)
              (intervalIndices_castSucc
                (Nat.le_add_right t m)
                weights
                h
                hinterval)
        have hbeta_eq :
            cover_inequality_rhs (OrderedKnapsackCover.prefix (n := t + m) t) =
              cover_inequality_rhs (OrderedKnapsackCover.prefix (n := t + m + 1) t) := by
          rw [cover_inequality_rhs_eq, cover_inequality_rhs_eq,
            OrderedKnapsackCover.card_prefix (n := t + m) t (Nat.le_add_right t m),
            OrderedKnapsackCover.card_prefix (n := t + m + 1) t
              (Nat.le_trans (Nat.le_add_right t m) (Nat.le_succ _))]
        have hzero :
            is_valid_inequality
              (zero_one_knapsack_set (fun j ↦ (weights j : ℝ)) (capacity : ℝ) ∩
                last_coordinate_eq_set (t + m) 0)
              (Fin.snoc αPrev 0)
              (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := t + m + 1) t)) := by
          -- The zero slice is exactly the previous-stage problem with one appended zero coordinate.
          exact
            lastCoordinateZeroSliceValid
              weights
              capacity
              αPrev
              (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := t + m + 1) t))
              (by simpa [hbeta_eq] using hvalidPrev)
        have hone :=
          stageOneSliceUpperBound
            weights
            capacity
            (Nat.le_add_right t m)
            hCmin
            hdescending
            h
            hinterval
        have hsnoc :
            KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := t + m + 1) t) h =
              Fin.snoc αPrev (h (Fin.last (t + m))) :=
          liftingCoeff_snoc (Nat.le_add_right t m) h
        have hvalidSucc :
            is_valid_inequality
              (zero_one_knapsack_set (fun j ↦ (weights j : ℝ)) (capacity : ℝ))
              (Fin.snoc αPrev (h (Fin.last (t + m))))
              (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := t + m + 1) t)) :=
          valid_of_zeroSlice_and_oneSliceBound
            weights
            capacity
            αPrev
            (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := t + m + 1) t))
            (h (Fin.last (t + m)))
            hzero
            hone
        -- Once the zero and one slices are handled, the whole successor stage follows.
        exact hsnoc ▸ hvalidSucc
  exact go m weights hdescending hweights_pos hweights_le hCmin h hinterval

/-- The interval-index coefficients yield a valid lifted cover inequality on the binary
knapsack set and hence on its convex hull. -/
private theorem setValidOfIntervalIndices
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (h : Fin n → ℕ)
    (hctx : ∃ lam, OrderedKnapsackCover.IsSetup weights capacity C μ lam)
    (hinterval : HasIntervalIndices weights C μ h) :
    is_valid_inequality
      (zero_one_knapsack_set (fun j ↦ (weights j : ℝ)) (capacity : ℝ))
      (KnapsackCoverLifting.natCoeff C h)
      (cover_inequality_rhs C) := by
  rcases hctx with ⟨lam, t, ht, rfl, hdescending, hweights_pos, hweights_le, hCmin, rfl, hlam⟩
  -- Route correction: validity is now reduced to the normalized prefix-stage induction above.
  exact
    setValidOfIntervalIndicesNormalized
      weights
      capacity
      t
      ht
      hweights_pos
      hweights_le
      hCmin
      hdescending
      h
      hinterval

/-- The strengthened upper-bound hypothesis also restricts to the old coordinates after
deleting an off-cover last variable. -/
private theorem excessMargin_castSucc
    {m t : ℕ}
    (ht : t ≤ m)
    (weights : Fin (m + 1) → ℕ)
    (h : Fin (m + 1) → ℕ)
    (lam : ℕ)
    (hupper :
      HasExcessMargin
        weights
        (OrderedKnapsackCover.prefix (n := m + 1) t)
        (OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)))
        h
        lam) :
    HasExcessMargin
      (fun i : Fin m ↦ weights i.castSucc)
      (OrderedKnapsackCover.prefix (n := m) t)
      (OrderedKnapsackCover.prefixSum (fun i : Fin m ↦ weights i.castSucc) t ht)
      (fun i : Fin m ↦ h i.castSucc)
      lam := by
  intro j hj
  have hj' : j.castSucc ∉ OrderedKnapsackCover.prefix (n := m + 1) t := by
    simpa [OrderedKnapsackCover.mem_prefix_iff] using hj
  simpa [prefixSum_castSucc_eq ht weights] using hupper j.castSucc hj'

/-- The strengthened upper bound produces a feasible one-slice witness at the literal last
coordinate that is tight for the canonical coefficient `h (Fin.last m)`. -/
private theorem lastCoordinateTightWitness
    {m t : ℕ}
    (weights : Fin (m + 1) → ℕ)
    (capacity : ℕ)
    (ht : t ≤ m)
    (hweights_pos : ∀ j, 0 < weights j)
    (hCmin : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix (n := m + 1) t))
    (h : Fin (m + 1) → ℕ)
    (hinterval :
      HasIntervalIndices
        weights
        (OrderedKnapsackCover.prefix (n := m + 1) t)
        (OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)))
        h)
    (lam : ℕ)
    (hlam :
      lam =
        OrderedKnapsackCover.excess
          weights
          capacity
          t
          (Nat.le_trans ht (Nat.le_succ m)))
    (hupper :
      HasExcessMargin
        weights
        (OrderedKnapsackCover.prefix (n := m + 1) t)
        (OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)))
        h
        lam) :
    ∃ x : Fin (m + 1) → ℝ,
      x ∈ zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) ∧
        x (Fin.last m) = 1 ∧
          partial_lifting_value
              (KnapsackCoverLifting.natCoeff
                (OrderedKnapsackCover.prefix (n := m) t)
                (fun i : Fin m ↦ h i.castSucc))
              x =
            cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m + 1) t) - h (Fin.last m) := by
  have hjLast : Fin.last m ∉ OrderedKnapsackCover.prefix (n := m + 1) t := by
    simp [OrderedKnapsackCover.mem_prefix_iff, Nat.not_lt.mpr ht]
  have hs : h (Fin.last m) + 1 ≤ t := by
    -- The interval condition forces the last off-cover index to occur before the cover sum
    -- stabilizes.
    by_contra hs
    have ht_le_hlast : t ≤ h (Fin.last m) := by
      omega
    have ht_le_hlast_succ : t ≤ h (Fin.last m) + 1 := by
      omega
    have hμlast :
        OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m)) =
          OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) t :=
      OrderedKnapsackCover.prefixSum_eq_of_ge
        weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m)) ht_le_hlast
    have hμlastSucc :
        OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1) =
          OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) t :=
      OrderedKnapsackCover.prefixSum_eq_of_ge
        weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1) ht_le_hlast_succ
    have hlastInterval := hinterval (Fin.last m) hjLast
    rw [hμlast, hμlastSucc] at hlastInterval
    omega
  let x : Fin (m + 1) → ℝ := suffixWitness t (Fin.last m) (h (Fin.last m) + 1)
  have hupperLast :
      weights (Fin.last m) ≤
        OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1) -
          OrderedKnapsackCover.excess weights capacity t (Nat.le_trans ht (Nat.le_succ m)) :=
    by simpa [hlam] using hupper (Fin.last m) hjLast
  have hweight_nat :
      weights (Fin.last m) +
          (OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) t -
            OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1)) ≤
        capacity := by
    -- Normalize the strengthened upper bound to the feasibility inequality used by the suffix
    -- witness.
    have hposLast : 0 < weights (Fin.last m) := hweights_pos (Fin.last m)
    have hcoverExcess_lt :
        OrderedKnapsackCover.excess weights capacity t (Nat.le_trans ht (Nat.le_succ m)) <
          OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1) := by
      exact
        (Nat.sub_pos_iff_lt.mp <|
          lt_of_lt_of_le hposLast (by simpa [hlam] using hupperLast))
    have hupperLast_add :
        weights (Fin.last m) +
            OrderedKnapsackCover.excess weights capacity t (Nat.le_trans ht (Nat.le_succ m)) ≤
          OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1) := by
      exact
        (Nat.le_sub_iff_add_le hcoverExcess_lt.le).mp (by simpa [hlam] using hupperLast)
    have hmu_prefix_le :
        OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1) ≤
          OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) t := by
      have hs_le_n : h (Fin.last m) + 1 ≤ m + 1 := Nat.le_trans hs (Nat.le_trans ht (Nat.le_succ m))
      have hprefix_sum_le :
          (OrderedKnapsackCover.prefix (n := m + 1) (h (Fin.last m) + 1)).sum weights ≤
            (OrderedKnapsackCover.prefix (n := m + 1) t).sum weights :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (OrderedKnapsackCover.prefix_mono (n := m + 1) hs)
          (by
            intro i hi hino
            exact Nat.zero_le _)
      have hprefix_sum_eq :
          (OrderedKnapsackCover.prefix (n := m + 1) (h (Fin.last m) + 1)).sum weights =
            OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1) := by
        calc
          (OrderedKnapsackCover.prefix (n := m + 1) (h (Fin.last m) + 1)).sum weights
              = OrderedKnapsackCover.prefixSum weights (h (Fin.last m) + 1) hs_le_n (h (Fin.last m) + 1) := by
                  rw [OrderedKnapsackCover.sum_prefix_eq_prefixSum]
          _ = OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1) := by
                rw [OrderedKnapsackCover.prefixSum_cutoff_eq weights hs_le_n (Nat.le_trans ht (Nat.le_succ m)) hs]
      have hcover_sum_eq :
          (OrderedKnapsackCover.prefix (n := m + 1) t).sum weights =
            OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) t := by
        rw [OrderedKnapsackCover.sum_prefix_eq_prefixSum]
      rw [hprefix_sum_eq, hcover_sum_eq] at hprefix_sum_le
      exact hprefix_sum_le
    simp only [ge_iff_le] at hupperLast_add ⊢
    have hmu_t_ge_capacity :
        capacity ≤ OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) t := by
      have hcover : IsKnapsackCover weights capacity (OrderedKnapsackCover.prefix (n := m + 1) t) :=
        inferInstance
      have hcover_lt :
          capacity < (OrderedKnapsackCover.prefix (n := m + 1) t).sum weights :=
        (isKnapsackCover_iff weights capacity (OrderedKnapsackCover.prefix (n := m + 1) t)).mp hcover
      rw [OrderedKnapsackCover.sum_prefix_eq_prefixSum weights t (Nat.le_trans ht (Nat.le_succ m))] at hcover_lt
      exact Nat.le_of_lt hcover_lt
    have hupperLast_total :
        weights (Fin.last m) +
            OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) t ≤
          OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1) +
            capacity := by
      have hupperLast_add_capacity := Nat.add_le_add_right hupperLast_add capacity
      calc
        weights (Fin.last m) +
            OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) t
            = weights (Fin.last m) +
                ((OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) t - capacity) +
                  capacity) := by
                    rw [Nat.sub_add_cancel hmu_t_ge_capacity]
        _ =
            (weights (Fin.last m) +
                (OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) t - capacity)) +
              capacity := by
                omega
        _ ≤
            OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1) +
              capacity := hupperLast_add_capacity
    have hmu_split :
        OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) t =
          OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1) +
            (OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) t -
              OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1)) := by
      omega
    have hcombined :
        weights (Fin.last m) +
            (OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) t -
              OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1)) +
            OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1) ≤
          OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1) +
            capacity := by
      calc
        weights (Fin.last m) +
            (OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) t -
              OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1)) +
            OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1)
            = weights (Fin.last m) +
                OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) t := by
                  rw [hmu_split]
                  omega
        _ ≤
            OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)) (h (Fin.last m) + 1) +
              capacity := hupperLast_total
    omega
  have hx_set :
      x ∈ zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) := by
    -- The explicit suffix witness is feasible exactly under the normalized residual inequality.
    refine
      suffixWitnessFeasible
        weights
        capacity
        t
        (Nat.le_trans ht (Nat.le_succ m))
        hjLast
        (h (Fin.last m) + 1)
        hs
        ?_
    exact_mod_cast hweight_nat
  have hx_last : x (Fin.last m) = 1 := by
    -- The suffix witness always turns on the designated last coordinate.
    simp [x, suffixWitness, suffixWitnessSupport]
  let αPrev : Fin m → ℝ :=
    KnapsackCoverLifting.natCoeff
      (OrderedKnapsackCover.prefix (n := m) t)
      (fun i : Fin m ↦ h i.castSucc)
  have hx_eq :
      KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := m + 1) t) h ⬝ᵥ x =
        cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m + 1) t) := by
    -- The same suffix witness saturates the canonical lifted inequality at equality.
    calc
      KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := m + 1) t) h ⬝ᵥ x
          =
            KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := m + 1) t) h ⬝ᵥ
              suffixWitness t (Fin.last m) (h (Fin.last m) + 1) := by
                rfl
      _ = KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := m + 1) t) h (Fin.last m) +
            ((t - (h (Fin.last m) + 1 : ℕ)) : ℝ) := by
              refine
                suffixWitnessCoeff
                  (t := t)
                  (ht := Nat.le_trans ht (Nat.le_succ m))
                  (α := KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := m + 1) t) h)
                  ?_
                  hjLast
                  (h (Fin.last m) + 1)
                  hs
              intro i hi
              simpa using
                KnapsackCoverLifting.natCoeff_of_mem
                  (C := OrderedKnapsackCover.prefix (n := m + 1) t)
                  (h := h)
                  hi
      _ = (h (Fin.last m) : ℝ) + ((t - (h (Fin.last m) + 1 : ℕ)) : ℝ) := by
            simp [KnapsackCoverLifting.natCoeff_of_not_mem hjLast]
      _ = cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m + 1) t) := by
            rw [cover_inequality_rhs_eq,
              OrderedKnapsackCover.card_prefix (n := m + 1) t (Nat.le_trans ht (Nat.le_succ m))]
            norm_num
            ring
  have hx_partial :
      partial_lifting_value αPrev x =
        cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m + 1) t) - h (Fin.last m) := by
    have hx_snoc :
        Fin.snoc αPrev (h (Fin.last m)) ⬝ᵥ x =
          cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m + 1) t) := by
      simpa [αPrev, liftingCoeff_snoc ht h] using hx_eq
    have hx_expand :
        partial_lifting_value αPrev x + (h (Fin.last m) : ℝ) * x (Fin.last m) =
          cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m + 1) t) := by
      simpa [dotProduct_last_coordinate_lifting_coeffs] using hx_snoc
    rw [hx_last] at hx_expand
    linarith
  exact ⟨x, hx_set, hx_last, hx_partial⟩

/-- With the interval and excess-margin bounds, the sequential lifting coefficient at the last
coordinate equals its prescribed interval index. -/
private theorem stageLastCoefficientEq
    {m t : ℕ}
    (weights : Fin (m + 1) → ℕ)
    (capacity : ℕ)
    (ht : t ≤ m)
    (hweights_pos : ∀ j, 0 < weights j)
    (hweights_le : ∀ j, weights j ≤ capacity)
    (hCmin : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix (n := m + 1) t))
    (hdescending :
      OrderedKnapsackCover.HasDescendingWeights weights (Nat.le_trans ht (Nat.le_succ m)))
    (h : Fin (m + 1) → ℕ)
    (hinterval :
      HasIntervalIndices
        weights
        (OrderedKnapsackCover.prefix (n := m + 1) t)
        (OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)))
        h)
    (lam : ℕ)
    (hlam :
      lam =
        OrderedKnapsackCover.excess
          weights
          capacity
          t
          (Nat.le_trans ht (Nat.le_succ m)))
    (hupper :
      HasExcessMargin
        weights
        (OrderedKnapsackCover.prefix (n := m + 1) t)
        (OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)))
        h
        lam) :
    last_coordinate_lifting_coefficient
      (zero_one_knapsack_set (fun j ↦ (weights j : ℝ)) (capacity : ℝ))
      (KnapsackCoverLifting.natCoeff
        (OrderedKnapsackCover.prefix (n := m) t)
        (fun i : Fin m ↦ h i.castSucc))
      (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m + 1) t)) =
      h (Fin.last m) := by
  let S := zero_one_knapsack_set (fun j ↦ (weights j : ℝ)) (capacity : ℝ)
  let αPrev : Fin m → ℝ :=
    KnapsackCoverLifting.natCoeff
      (OrderedKnapsackCover.prefix (n := m) t)
      (fun i : Fin m ↦ h i.castSucc)
  let β := cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m + 1) t)
  let coeff :=
    last_coordinate_lifting_coefficient
      S
      αPrev
      β
  have hcastBounds :=
    castSuccWeightBounds weights capacity hweights_pos hweights_le
  have hvalidPrev :
      is_valid_inequality
        (zero_one_knapsack_set
          (fun j : Fin m ↦ (weights j.castSucc : ℝ))
          (capacity : ℝ))
        αPrev
        (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m) t)) := by
    -- Rebuild the old-stage validity before lifting the literal last coordinate.
    exact
      setValidOfIntervalIndicesNormalized
        (fun j : Fin m ↦ weights j.castSucc)
        capacity
        t
        ht
        hcastBounds.1
        hcastBounds.2
        (minimalCover_castSucc capacity ht weights hCmin)
        (coverWeightsDescending_castSucc ht weights hdescending)
        (fun j : Fin m ↦ h j.castSucc)
        (intervalIndices_castSucc ht weights h hinterval)
  have hbeta_eq :
      cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m) t) =
        cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m + 1) t) := by
    rw [cover_inequality_rhs_eq, cover_inequality_rhs_eq,
      OrderedKnapsackCover.card_prefix (n := m) t ht,
      OrderedKnapsackCover.card_prefix (n := m + 1) t (Nat.le_trans ht (Nat.le_succ _))]
  have hzero :
      is_valid_inequality
        (S ∩ last_coordinate_eq_set m 0)
        (Fin.snoc αPrev 0)
        β := by
    -- The zero slice is the previous prefix stage with one appended zero coordinate.
    exact
      lastCoordinateZeroSliceValid
        weights
        capacity
        αPrev
        β
        (by simpa [S, αPrev, β, hbeta_eq] using hvalidPrev)
  have hvalidCanonical :
      is_valid_inequality
        S
        (Fin.snoc αPrev (h (Fin.last m)))
        β := by
    -- Reuse the already-established stage-validity theorem on the current prefix problem.
    have hvalidCurrent :
        is_valid_inequality
          (zero_one_knapsack_set (fun j ↦ (weights j : ℝ)) (capacity : ℝ))
          (KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := m + 1) t) h)
          (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m + 1) t)) := by
      exact
        setValidOfIntervalIndicesNormalized
          weights
          capacity
          t
          (Nat.le_trans ht (Nat.le_succ m))
          hweights_pos
          hweights_le
          hCmin
          hdescending
          h
          hinterval
    simpa [S, αPrev, β, liftingCoeff_snoc ht h] using hvalidCurrent
  have hS_binary :
      S ⊆ zero_one_points (Nat.le_refl (m + 1)) (Set.univ : Set (Fin (m + 1) → ℝ)) := by
    simpa [S] using
      zeroOneKnapsackSet_subset_zeroOnePointsUniv
        weights
        capacity
  have honeSliceNonempty : Set.Nonempty (S ∩ last_coordinate_eq_set m 1) := by
    -- The singleton last-coordinate point certifies that the `x_last = 1` slice is nonempty.
    refine ⟨Pi.single (Fin.last m) (1 : ℝ), ?_⟩
    refine ⟨?_, mem_last_coordinate_eq_set_iff.mpr (by simp)⟩
    exact lastSingletonFeasible weights capacity hweights_le
  have hlast_le_coeff : (h (Fin.last m) : ℝ) ≤ coeff := by
    -- The last-coordinate optimum bounds every valid last-coordinate coefficient.
    exact
      binary_last_coordinate_lifting_upper_bound
        S
        αPrev
        β
        hS_binary
        hzero
        honeSliceNonempty
        hvalidCanonical
  have hcoeffValid :
      is_valid_inequality
        S
        (Fin.snoc αPrev coeff)
        β := by
    -- The optimal last-coordinate coefficient is valid by construction.
    exact
      binary_last_coordinate_lifting_is_valid
        S
        αPrev
        β
        hS_binary
        hzero
        honeSliceNonempty
  rcases
      lastCoordinateTightWitness
        weights
        capacity
        ht
        hweights_pos
        hCmin
        h
        hinterval
        lam
        hlam
        hupper with
    ⟨x, hxS, hxlast, hxpartial⟩
  have hcoeff_le_last : coeff ≤ h (Fin.last m) := by
    -- Evaluating the maximal coefficient on a point tight for the canonical coefficient forces the
    -- reverse inequality.
    have hx_valid :
        partial_lifting_value αPrev x + coeff ≤ β := by
      simpa [S, αPrev, β, coeff, dotProduct_last_coordinate_lifting_coeffs, hxlast] using
        is_valid_inequality_iff.mp hcoeffValid hxS
    linarith
  exact le_antisymm hcoeff_le_last hlast_le_coeff

/-- Appending a zero coordinate preserves addition. -/
private theorem snocZero_add
    {m : ℕ}
    (x y : Fin m → ℝ) :
    (Fin.snoc (x + y) (0 : ℝ) : Fin (m + 1) → ℝ) =
      (Fin.snoc x (0 : ℝ) : Fin (m + 1) → ℝ) +
        (Fin.snoc y (0 : ℝ) : Fin (m + 1) → ℝ) := by
  -- Check the identity separately on the inherited coordinates and the appended coordinate.
  ext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simp
  · simp

/-- Appending a zero coordinate preserves real scalar multiplication. -/
private theorem snocZero_smul
    {m : ℕ}
    (a : ℝ)
    (x : Fin m → ℝ) :
    (Fin.snoc (a • x) (0 : ℝ) : Fin (m + 1) → ℝ) =
      a • (Fin.snoc x (0 : ℝ) : Fin (m + 1) → ℝ) := by
  -- Check the identity separately on the inherited coordinates and the appended coordinate.
  ext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · simp
  · simp

/-- The canonical embedding into the last-coordinate zero hyperplane is linear. -/
private def snocZeroLinear (m : ℕ) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun := fun x ↦ Fin.snoc x 0
  map_add' := snocZero_add
  map_smul' := snocZero_smul

/-- The zero-coordinate embedding evaluates as `Fin.snoc x 0`. -/
@[simp] private theorem snocZeroLinear_apply
    {m : ℕ}
    (x : Fin m → ℝ) :
    snocZeroLinear m x = Fin.snoc x 0 := by
  -- The application rule is the defining data of the linear embedding.
  rfl

/-- The zero-coordinate embedding is injective. -/
private theorem snocZeroLinear_injective
    {m : ℕ} :
    Function.Injective (snocZeroLinear m) := by
  intro x y hxy
  -- Equality after appending zero can be read back on every inherited coordinate.
  funext i
  have hcoord := congrFun hxy i.castSucc
  simpa using hcoord

/-- A tight point of the previous-stage face remains tight after appending a zero coordinate in
the current zero slice. -/
private theorem snocZero_mem_zeroSliceFace
    {m : ℕ}
    (weights : Fin (m + 1) → ℕ)
    (capacity : ℕ)
    (alpha : Fin m → ℝ)
    (beta : ℝ)
    {y : Fin m → ℝ}
    (hy :
      y ∈
        face_set
          (zero_one_knapsack_polytope
            (fun i : Fin m ↦ (weights i.castSucc : ℝ))
            (capacity : ℝ))
          alpha
          beta) :
    Fin.snoc y 0 ∈
      face_set
        (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ) ∩
          last_coordinate_eq_set m 0)
        (Fin.snoc alpha 0)
        beta := by
  let oldSet :=
    zero_one_knapsack_set
      (fun i : Fin m ↦ (weights i.castSucc : ℝ))
      (capacity : ℝ)
  let currentSet :=
    zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ)
  let L := snocZeroLinear m
  have hsetImage : L '' oldSet ⊆ currentSet := by
    rintro z ⟨x, hx, rfl⟩
    rw [mem_zero_one_knapsack_set_iff] at hx ⊢
    constructor
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simpa [L] using hx.1 j
      · simp [L]
    · -- The appended coordinate contributes zero to the current knapsack weight.
      simpa [L, Fin.sum_univ_castSucc] using hx.2
  have hyData := mem_face_set_iff.mp hy
  have hyOldHull : y ∈ convexHull ℝ oldSet := by
    simpa [oldSet, zero_one_knapsack_polytope_eq_convexHull] using hyData.1
  have hyImageHull : L y ∈ convexHull ℝ (L '' oldSet) := by
    rw [← L.image_convexHull]
    exact ⟨y, hyOldHull, rfl⟩
  have hyCurrentHull : Fin.snoc y 0 ∈ convexHull ℝ currentSet := by
    have hmono := convexHull_mono hsetImage hyImageHull
    simpa [L] using hmono
  have hlastZero :
      (Fin.snoc y (0 : ℝ) : Fin (m + 1) → ℝ) (Fin.last m) = 0 := by
    simp
  rw [mem_face_set_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [currentSet, zero_one_knapsack_polytope_eq_convexHull] using hyCurrentHull
  · exact mem_last_coordinate_eq_set_iff.mpr hlastZero
  · -- Appending zero leaves the old exposing dot product unchanged.
    simpa [dotProduct_last_coordinate_lifting_coeffs, partial_lifting_value, dotProduct,
      Fin.sum_univ_castSucc] using hyData.2

/-- Embedding the previous equality face in the current zero slice cannot decrease the
affine-span direction dimension. -/
private theorem oldFace_finrank_le_zeroSliceFace
    {m : ℕ}
    (weights : Fin (m + 1) → ℕ)
    (capacity : ℕ)
    (alpha : Fin m → ℝ)
    (beta : ℝ) :
    Module.finrank ℝ
        (affineSpan ℝ
          (face_set
            (zero_one_knapsack_polytope
              (fun i : Fin m ↦ (weights i.castSucc : ℝ))
              (capacity : ℝ))
            alpha
            beta)).direction ≤
      Module.finrank ℝ
        (affineSpan ℝ
          (face_set
            (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ) ∩
              last_coordinate_eq_set m 0)
            (Fin.snoc alpha 0)
            beta)).direction := by
  let oldFace : Set (Fin m → ℝ) :=
    face_set
      (zero_one_knapsack_polytope
        (fun i : Fin m ↦ (weights i.castSucc : ℝ))
        (capacity : ℝ))
      alpha
      beta
  let zeroSliceFace : Set (Fin (m + 1) → ℝ) :=
    face_set
      (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ) ∩
        last_coordinate_eq_set m 0)
      (Fin.snoc alpha 0)
      beta
  let L := snocZeroLinear m
  have himage : L '' oldFace ⊆ zeroSliceFace := by
    rintro z ⟨y, hy, rfl⟩
    exact snocZero_mem_zeroSliceFace weights capacity alpha beta hy
  have hspan :
      affineSpan ℝ (L '' oldFace) =
        (affineSpan ℝ oldFace).map L.toAffineMap := by
    -- Affine span commutes with the linear zero-coordinate embedding.
    symm
    simpa using (AffineSubspace.map_span L.toAffineMap oldFace)
  have hmapRank :
      Module.finrank ℝ (affineSpan ℝ oldFace).direction =
        Module.finrank ℝ (affineSpan ℝ (L '' oldFace)).direction := by
    rw [hspan, AffineSubspace.map_direction]
    let e :
        (affineSpan ℝ oldFace).direction ≃ₗ[ℝ]
          Submodule.map L (affineSpan ℝ oldFace).direction :=
      Submodule.equivMapOfInjective
        L
        snocZeroLinear_injective
        (affineSpan ℝ oldFace).direction
    exact LinearEquiv.finrank_eq e
  have hdirection :
      (affineSpan ℝ (L '' oldFace)).direction ≤
        (affineSpan ℝ zeroSliceFace).direction :=
    AffineSubspace.direction_le (affineSpan_mono ℝ himage)
  -- Injectivity preserves the old dimension, and affine-span monotonicity supplies the bound.
  calc
    Module.finrank ℝ (affineSpan ℝ oldFace).direction =
        Module.finrank ℝ (affineSpan ℝ (L '' oldFace)).direction := hmapRank
    _ ≤ Module.finrank ℝ (affineSpan ℝ zeroSliceFace).direction :=
      Submodule.finrank_mono hdirection

/-- When the preceding prefix stage is facet-defining, the excess margin gives a facet at the
successor stage by last-coordinate lifting. -/
private theorem successorFacetOfUpperBound
    {m t : ℕ}
    (weights : Fin (m + 1) → ℕ)
    (capacity : ℕ)
    (ht : t ≤ m)
    (hweights_pos : ∀ j, 0 < weights j)
    (hweights_le : ∀ j, weights j ≤ capacity)
    (hCmin : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix (n := m + 1) t))
    (hdescending :
      OrderedKnapsackCover.HasDescendingWeights weights (Nat.le_trans ht (Nat.le_succ m)))
    (h : Fin (m + 1) → ℕ)
    (hinterval :
      HasIntervalIndices
        weights
        (OrderedKnapsackCover.prefix (n := m + 1) t)
        (OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)))
        h)
    (lam : ℕ)
    (hlam :
      lam =
        OrderedKnapsackCover.excess
          weights
          capacity
          t
          (Nat.le_trans ht (Nat.le_succ m)))
    (hupper :
      HasExcessMargin
        weights
        (OrderedKnapsackCover.prefix (n := m + 1) t)
        (OrderedKnapsackCover.prefixSum weights t (Nat.le_trans ht (Nat.le_succ m)))
        h
        lam)
    (hfacetPrev :
      KnapsackCoverLifting.natCoeff
          (OrderedKnapsackCover.prefix (n := m) t)
          (fun i : Fin m ↦ h i.castSucc) ∈
        facet_defining_liftings_of_cover_inequality
          (fun j : Fin m ↦ (weights j.castSucc : ℝ))
          (capacity : ℝ)
          (OrderedKnapsackCover.prefix (n := m) t)) :
    KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := m + 1) t) h ∈
      facet_defining_liftings_of_cover_inequality
        (fun j ↦ (weights j : ℝ))
        (capacity : ℝ)
        (OrderedKnapsackCover.prefix (n := m + 1) t) := by
  -- Compare the dimensions of the old face, zero slice, and lifted face.
  let S := zero_one_knapsack_set (fun j ↦ (weights j : ℝ)) (capacity : ℝ)
  let P := convexHull ℝ S
  have hP_eq : zero_one_knapsack_polytope (fun j ↦ (weights j : ℝ)) (capacity : ℝ) = P :=
    zero_one_knapsack_polytope_eq_convexHull _ _
  let oldP :=
    zero_one_knapsack_polytope
      (fun j : Fin m ↦ (weights j.castSucc : ℝ))
      (capacity : ℝ)
  let alphaPrev : Fin m → ℝ :=
    KnapsackCoverLifting.natCoeff
      (OrderedKnapsackCover.prefix (n := m) t)
      (fun i : Fin m ↦ h i.castSucc)
  let beta := cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m + 1) t)
  let coeff := last_coordinate_lifting_coefficient S alphaPrev beta
  let oldFace : Set (Fin m → ℝ) := face_set oldP alphaPrev beta
  let zeroSliceFace : Set (Fin (m + 1) → ℝ) :=
    face_set
      (P ∩ last_coordinate_eq_set m 0)
      (Fin.snoc alphaPrev 0)
      beta
  let liftedFace : Set (Fin (m + 1) → ℝ) :=
    face_set
      P
      (KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := m + 1) t) h)
      beta
  have hbetaEq :
      cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m) t) = beta := by
    -- Consecutive ambient prefix stages contain the same `t` cover coordinates.
    simp [beta, cover_inequality_rhs_eq,
      OrderedKnapsackCover.card_prefix (n := m) t ht,
      OrderedKnapsackCover.card_prefix (n := m + 1) t (Nat.le_trans ht (Nat.le_succ m))]
  have hfacetOldRaw :=
    (mem_facet_defining_liftings_of_cover_inequality_iff).mp hfacetPrev
  rw [lifted_cover_face, liftingCoeff_idempotent] at hfacetOldRaw
  have hfacetOld : IsFacetOf oldP oldFace := by
    -- Normalize the old right-hand side to the current stage's unchanged cover right-hand side.
    simpa [oldP, oldFace, alphaPrev, hbetaEq] using hfacetOldRaw
  rcases (isFacetOf_iff.mp hfacetOld) with
    ⟨holdFaceNonempty, holdFaceExposed, holdFaceCodim⟩
  have holdWeightsNonnegative :
      ∀ j : Fin m, 0 ≤ (weights j.castSucc : ℝ) := by
    intro j
    positivity
  have hcapacityNonnegative : (0 : ℝ) ≤ capacity := by
    positivity
  have holdOverweight :
      zero_one_knapsack_overweight_indices
          (fun j : Fin m ↦ (weights j.castSucc : ℝ))
          (capacity : ℝ) = ∅ := by
    ext j
    simp [zero_one_knapsack_overweight_indices, hweights_le j.castSucc]
  have holdPolytopeDim :
      Module.finrank ℝ (affineSpan ℝ oldP).direction = m := by
    -- No old coordinate is overweight, so the previous knapsack polytope is full-dimensional.
    simpa [oldP, holdOverweight] using
      zero_one_knapsack_polytope_finrank_direction_affineSpan
        (fun j : Fin m ↦ (weights j.castSucc : ℝ))
        (capacity : ℝ)
        holdWeightsNonnegative
        hcapacityNonnegative
  have holdFaceCodimM :
      Module.finrank ℝ (affineSpan ℝ oldFace).direction + 1 = m := by
    rw [holdFaceCodim, holdPolytopeDim]
  have hzeroSliceFaceNonempty : zeroSliceFace.Nonempty := by
    rcases holdFaceNonempty with ⟨y, hy⟩
    refine ⟨Fin.snoc y 0, ?_⟩
    simpa [zeroSliceFace, P, S, oldFace, oldP, alphaPrev, beta,
      zero_one_knapsack_polytope_eq_convexHull] using
      snocZero_mem_zeroSliceFace weights capacity alphaPrev beta hy
  have holdDimLeZeroSliceDim :
      Module.finrank ℝ (affineSpan ℝ oldFace).direction ≤
        Module.finrank ℝ (affineSpan ℝ zeroSliceFace).direction := by
    -- The local snoc-zero interface transfers the previous face dimension to the zero slice.
    unfold zeroSliceFace
    rw [← hP_eq]
    exact oldFace_finrank_le_zeroSliceFace weights capacity alphaPrev beta
  have hcastBounds :=
    castSuccWeightBounds weights capacity hweights_pos hweights_le
  have hvalidPrev :
      is_valid_inequality
        (zero_one_knapsack_set
          (fun j : Fin m ↦ (weights j.castSucc : ℝ))
          (capacity : ℝ))
        alphaPrev
        beta := by
    -- Rebuild old-stage validity with the normalized current right-hand side.
    have hvalidOld :=
      setValidOfIntervalIndicesNormalized
        (fun j : Fin m ↦ weights j.castSucc)
        capacity
        t
        ht
        hcastBounds.1
        hcastBounds.2
        (minimalCover_castSucc capacity ht weights hCmin)
        (coverWeightsDescending_castSucc ht weights hdescending)
        (fun j : Fin m ↦ h j.castSucc)
        (intervalIndices_castSucc ht weights h hinterval)
    simpa [alphaPrev, hbetaEq] using hvalidOld
  have hvalidZero :
      is_valid_inequality
        (S ∩ last_coordinate_eq_set m 0)
        (Fin.snoc alphaPrev 0)
        beta := by
    have hvalidPrevInS :
        is_valid_inequality
          (zero_one_knapsack_set
            (fun i : Fin m ↦ (weights i.castSucc : ℝ))
            (capacity : ℝ))
          alphaPrev
          beta := by
      simpa [S] using hvalidPrev
    exact
      lastCoordinateZeroSliceValid
        weights
        capacity
        alphaPrev
        beta
        hvalidPrevInS
  have hSBinary :
      S ⊆ zero_one_points (Nat.le_refl (m + 1)) (Set.univ : Set (Fin (m + 1) → ℝ)) := by
    simpa [S] using
      zeroOneKnapsackSet_subset_zeroOnePointsUniv weights capacity
  have hlastSingletonValue :
      (Pi.single (Fin.last m) (1 : ℝ) : Fin (m + 1) → ℝ) (Fin.last m) = 1 := by
    simp
  have honeSliceNonempty : Set.Nonempty (S ∩ last_coordinate_eq_set m 1) := by
    -- The feasible singleton at the new coordinate supplies the required one-slice point.
    refine ⟨Pi.single (Fin.last m) (1 : ℝ), ?_⟩
    refine ⟨?_, mem_last_coordinate_eq_set_iff.mpr hlastSingletonValue⟩
    simpa [S] using lastSingletonFeasible weights capacity hweights_le
  have hcoeffEq : coeff = h (Fin.last m) := by
    -- The excess margin identifies the optimal last-coordinate coefficient.
    exact
      stageLastCoefficientEq
        weights
        capacity
        ht
        hweights_pos
        hweights_le
        hCmin
        hdescending
        h
        hinterval
        lam
        hlam
        hupper
  have hcoeffVectorEq :
      Fin.snoc alphaPrev coeff =
        KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := m + 1) t) h := by
    rw [hcoeffEq]
    exact (liftingCoeff_snoc ht h).symm
  let d := Module.finrank ℝ (affineSpan ℝ zeroSliceFace).direction
  have hzeroSliceDim :
      Module.finrank ℝ
          (affineSpan ℝ
            (face_set
              (convexHull ℝ S ∩ last_coordinate_eq_set m 0)
              (Fin.snoc alphaPrev 0)
              beta)).direction = d := by
    rfl
  have hzeroSliceFaceNonemptyForStep :
      Set.Nonempty
        (face_set
          (convexHull ℝ S ∩ last_coordinate_eq_set m 0)
          (Fin.snoc alphaPrev 0)
          beta) := by
    simpa [zeroSliceFace, P] using hzeroSliceFaceNonempty
  have hdimensionStepRaw :=
    binary_last_coordinate_lifting_face_dimension_lower_bound
      S
      alphaPrev
      beta
      d
      hSBinary
      hvalidZero
      honeSliceNonempty
      hzeroSliceFaceNonemptyForStep
      hzeroSliceDim
  rw [hcoeffVectorEq] at hdimensionStepRaw
  have hdimensionStep :
      IsExposed ℝ P liftedFace ∧
        d + 1 ≤ Module.finrank ℝ (affineSpan ℝ liftedFace).direction := by
    simpa [P, liftedFace] using hdimensionStepRaw
  have hliftedFaceDimLower :
      m ≤ Module.finrank ℝ (affineSpan ℝ liftedFace).direction := by
    -- The previous facet contributes `m - 1` directions and the tight one-slice point adds one.
    dsimp [d] at hdimensionStep
    omega
  rcases
      lastCoordinateTightWitness
        weights
        capacity
        ht
        hweights_pos
        hCmin
        h
        hinterval
        lam
        hlam
        hupper with
    ⟨x, hxS, hxlast, hxpartial⟩
  have hxpartialNormalized :
      partial_lifting_value alphaPrev x = beta - h (Fin.last m) := by
    simpa [alphaPrev, beta] using hxpartial
  have hxTight :
      KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := m + 1) t) h ⬝ᵥ x = beta := by
    rw [liftingCoeff_snoc ht h, dotProduct_last_coordinate_lifting_coeffs,
      hxlast, hxpartialNormalized]
    ring
  have hliftedFaceNonempty : liftedFace.Nonempty := by
    -- The strengthened-bound witness is a concrete tight point of the lifted face.
    refine ⟨x, (mem_face_set_iff).2 ⟨?_, hxTight⟩⟩
    exact subset_convexHull ℝ S hxS
  have htTwo : 2 ≤ t := by
    have hcoverTwo :=
      cover_card_ge_two
        weights
        capacity
        hweights_le
        (OrderedKnapsackCover.prefix (n := m + 1) t)
        hCmin.toIsKnapsackCover
    simpa [OrderedKnapsackCover.card_prefix (n := m + 1) t
      (Nat.le_trans ht (Nat.le_succ m))] using hcoverTwo
  have hzeroIndexLt : (0 : Fin (m + 1)) < t := by
    have hzeroLtTwo : 0 < 2 := by
      norm_num
    simpa using (lt_of_lt_of_le hzeroLtTwo htTwo)
  have hzeroIndexMem : (0 : Fin (m + 1)) ∈ OrderedKnapsackCover.prefix t :=
    OrderedKnapsackCover.mem_prefix_iff.mpr hzeroIndexLt
  have hzeroCoeff :
      KnapsackCoverLifting.natCoeff
          (OrderedKnapsackCover.prefix (n := m + 1) t) h 0 = 1 := by
    exact KnapsackCoverLifting.natCoeff_of_mem hzeroIndexMem
  have hliftedFaceCodimUpper :
      Module.finrank ℝ (affineSpan ℝ liftedFace).direction + 1 ≤ m + 1 := by
    simpa [liftedFace, P] using
      faceSet_finrank_add_one_le
        (P := P)
        (c := KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := m + 1) t) h)
        (β := beta)
        0
        hzeroCoeff
        hliftedFaceNonempty
  have hliftedFaceDim :
      Module.finrank ℝ (affineSpan ℝ liftedFace).direction = m := by
    omega
  have hcurrentWeightsNonnegative : ∀ j, 0 ≤ (weights j : ℝ) := by
    intro j
    positivity
  have hcurrentOverweight :
      zero_one_knapsack_overweight_indices
          (fun j ↦ (weights j : ℝ))
          (capacity : ℝ) = ∅ := by
    ext j
    simp [zero_one_knapsack_overweight_indices, hweights_le j]
  have hpolytopeDim :
      Module.finrank ℝ (affineSpan ℝ P).direction = m + 1 := by
    -- The current polytope is likewise full-dimensional because every item fits individually.
    rw [← hP_eq]
    simpa only [hcurrentOverweight, Finset.card_empty, Nat.sub_zero] using
      zero_one_knapsack_polytope_finrank_direction_affineSpan
        (fun j ↦ (weights j : ℝ))
        (capacity : ℝ)
        hcurrentWeightsNonnegative
        hcapacityNonnegative
  have hliftedFaceCodim :
      Module.finrank ℝ (affineSpan ℝ liftedFace).direction + 1 =
        Module.finrank ℝ (affineSpan ℝ P).direction := by
    rw [hliftedFaceDim, hpolytopeDim]
  refine (mem_facet_defining_liftings_of_cover_inequality_iff).2 ?_
  rw [lifted_cover_face, liftingCoeff_idempotent]
  simpa [P, S, liftedFace, beta, zero_one_knapsack_polytope_eq_convexHull] using
    (isFacetOf_iff).2
      ⟨hliftedFaceNonempty, hdimensionStep.1, hliftedFaceCodim⟩

/-- In normalized prefix form, the strengthened upper bound upgrades the canonical lifting to a
facet-defining lifting. -/
private theorem coverFacetMembershipOfUpperBoundNormalized
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n)
    (hdescending : OrderedKnapsackCover.HasDescendingWeights weights ht)
    (hweights_pos : ∀ j, 0 < weights j)
    (hweights_le : ∀ j, weights j ≤ capacity)
    (hCmin : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix (n := n) t))
    (h : Fin n → ℕ)
    (lam : ℕ)
    (hlam : lam = OrderedKnapsackCover.excess weights capacity t ht)
    (hinterval :
      HasIntervalIndices
        weights
        (OrderedKnapsackCover.prefix (n := n) t)
        (OrderedKnapsackCover.prefixSum weights t ht)
        h)
    (hupper :
      HasExcessMargin
        weights
        (OrderedKnapsackCover.prefix (n := n) t)
        (OrderedKnapsackCover.prefixSum weights t ht)
        h
        lam) :
    KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := n) t) h ∈
      facet_defining_liftings_of_cover_inequality
        (fun j ↦ (weights j : ℝ))
        (capacity : ℝ)
        (OrderedKnapsackCover.prefix (n := n) t) := by
  rcases Nat.exists_eq_add_of_le ht with ⟨m, rfl⟩
  -- Route correction: the facet proof now follows the same prefix-stage induction as validity.
  let go :
      ∀ m : ℕ,
        ∀ weights : Fin (t + m) → ℕ,
          OrderedKnapsackCover.HasDescendingWeights weights (Nat.le_add_right t m) →
          (∀ j, 0 < weights j) →
          (∀ j, weights j ≤ capacity) →
          IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix (n := t + m) t) →
          ∀ h : Fin (t + m) → ℕ,
            HasIntervalIndices
              weights
              (OrderedKnapsackCover.prefix (n := t + m) t)
              (OrderedKnapsackCover.prefixSum weights t (Nat.le_add_right t m))
              h →
            ∀ lam : ℕ,
            lam = OrderedKnapsackCover.excess weights capacity t (Nat.le_add_right t m) →
            HasExcessMargin
              weights
              (OrderedKnapsackCover.prefix (n := t + m) t)
              (OrderedKnapsackCover.prefixSum weights t (Nat.le_add_right t m))
              h
              lam →
              KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := t + m) t) h ∈
                facet_defining_liftings_of_cover_inequality
                  (fun j ↦ (weights j : ℝ))
                  (capacity : ℝ)
                  (OrderedKnapsackCover.prefix (n := t + m) t) := by
    intro m
    induction m with
    | zero =>
        intro weights hdescending hweights_pos hweights_le hCmin h hinterval lam hlam hupper
        have hctx :
            OrderedKnapsackCover.IsSetup
              weights
              capacity
              (OrderedKnapsackCover.prefix (n := t) t)
              (OrderedKnapsackCover.prefixSum weights t (Nat.le_refl t))
              (OrderedKnapsackCover.excess weights capacity t (Nat.le_refl t)) := by
          refine ⟨t, Nat.le_refl t, rfl, ?_, hweights_pos, hweights_le, hCmin, rfl, rfl⟩
          · simpa using hdescending
        simpa using univCoverFacetMembership weights capacity h hctx
    | succ m ih =>
        intro weights hdescending hweights_pos hweights_le hCmin h hinterval lam hlam hupper
        have hcastBounds :=
          castSuccWeightBounds weights capacity hweights_pos hweights_le
        have hlamPrev :
            lam =
              OrderedKnapsackCover.excess
                (fun j : Fin (t + m) ↦ weights j.castSucc)
                capacity
                t
                (Nat.le_add_right t m) := by
          simpa [coverExcess_castSucc_eq (Nat.le_add_right t m) weights capacity] using
            hlam
        have hfacetPrev :
            KnapsackCoverLifting.natCoeff
                (OrderedKnapsackCover.prefix (n := t + m) t)
                (fun i : Fin (t + m) ↦ h i.castSucc) ∈
              facet_defining_liftings_of_cover_inequality
                (fun j : Fin (t + m) ↦ (weights j.castSucc : ℝ))
                (capacity : ℝ)
                (OrderedKnapsackCover.prefix (n := t + m) t) := by
          exact
            ih
              (fun j : Fin (t + m) ↦ weights j.castSucc)
              (coverWeightsDescending_castSucc
                (Nat.le_add_right t m)
                weights
                hdescending)
              hcastBounds.1
              hcastBounds.2
              (minimalCover_castSucc
                capacity
                (Nat.le_add_right t m)
                weights
                hCmin)
              (fun j : Fin (t + m) ↦ h j.castSucc)
              (intervalIndices_castSucc
                (Nat.le_add_right t m)
                weights
                h
                hinterval)
              lam
              hlamPrev
              (excessMargin_castSucc
                (Nat.le_add_right t m)
                weights
                h
                lam
                hupper)
        exact
          successorFacetOfUpperBound
            weights
            capacity
            (Nat.le_add_right t m)
            hweights_pos
            hweights_le
            hCmin
            hdescending
            h
            hinterval
            lam
            hlam
            hupper
            hfacetPrev
  exact go m weights hdescending hweights_pos hweights_le hCmin h hinterval lam hlam hupper

/-- The excess margin makes the interval-index lifting define a facet of the binary knapsack
polytope. -/
private theorem coverFacetMembershipOfUpperBound
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (h : Fin n → ℕ)
    (lam : ℕ)
    (hctx : OrderedKnapsackCover.IsSetup weights capacity C μ lam)
    (hinterval : HasIntervalIndices weights C μ h)
    (hupper : HasExcessMargin weights C μ h lam) :
    KnapsackCoverLifting.natCoeff C h ∈
      facet_defining_liftings_of_cover_inequality
        (fun j ↦ (weights j : ℝ))
        (capacity : ℝ)
        C := by
  rcases hctx with ⟨t, ht, rfl, hdescending, hweights_pos, hweights_le, hCmin, rfl, hlam⟩
  -- Route correction: the remaining blocker is now isolated in the successor-stage facet step.
  exact
    coverFacetMembershipOfUpperBoundNormalized
      weights
      capacity
      t
      ht
      hdescending
      hweights_pos
      hweights_le
      hCmin
      h
      lam
      hlam
      hinterval
      hupper

/-- If one facet face of the knapsack polytope is contained in another, then the two faces
coincide. -/
private theorem facet_eq_of_subset
    {P F H : Set (Fin n → ℝ)}
    (hF : IsFacetOf P F)
    (hH : IsFacetOf P H)
    (hsubset : F ⊆ H) :
    F = H := by
  rcases hF with ⟨hF_nonempty, hF_exposed, hF_codim⟩
  rcases hH with ⟨hH_nonempty, hH_exposed, hH_codim⟩
  obtain ⟨xF, hxF⟩ := hF_nonempty
  have hxFH : xF ∈ H := hsubset hxF
  have hdim_eq :
      Module.finrank ℝ (affineSpan ℝ F).direction =
        Module.finrank ℝ (affineSpan ℝ H).direction := by
    omega
  have h_aff_le : affineSpan ℝ F ≤ affineSpan ℝ H := affineSpan_mono ℝ hsubset
  have hdir_eq :
      (affineSpan ℝ F).direction = (affineSpan ℝ H).direction := by
    exact Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le h_aff_le) hdim_eq
  have hspan_eq :
      affineSpan ℝ F = affineSpan ℝ H := by
    -- Equal directions and a common point identify the two affine spans.
    refine (AffineSubspace.eq_iff_direction_eq_of_mem
      (subset_affineSpan ℝ _ hxF) (subset_affineSpan ℝ _ hxFH)).2 hdir_eq
  obtain ⟨l, hF_eq⟩ := hF_exposed ⟨xF, hxF⟩
  have hxF_face : xF ∈ l.toExposed P := by
    rw [hF_eq] at hxF
    exact hxF
  have hxF_mem : xF ∈ P := hxF_face.1
  have hxF_max : ∀ y, y ∈ P → l y ≤ l xF := hxF_face.2
  have hlevel : ∀ ⦃x : Fin n → ℝ⦄, x ∈ F → l x = l xF := by
    intro x hx
    have hx_face : x ∈ l.toExposed P := by
      rw [hF_eq] at hx
      exact hx
    exact le_antisymm (hxF_max x hx_face.1) (hx_face.2 xF hxF_mem)
  have hlevel_aff :
      ∀ ⦃x : Fin n → ℝ⦄, x ∈ affineSpan ℝ F → l x = l xF := by
    intro x hx
    refine affineSpan_induction (k := ℝ) (s := F) (p := fun y : Fin n → ℝ ↦ l y = l xF)
      hx ?_ ?_
    · intro y hy
      exact hlevel hy
    · intro c u v w hu hv hw
      -- The exposing functional stays constant on the whole affine span of `F`.
      change l (c • (u - v) + w) = l xF
      calc
        l (c • (u - v) + w) = c * (l u - l v) + l w := by
            simp [map_add, map_sub]
        _ = l xF := by
            simp [hu, hv, hw]
  ext x
  constructor
  · intro hx
    exact hsubset hx
  · intro hx
    have hx_aff : x ∈ affineSpan ℝ F := by
      simpa [hspan_eq] using subset_affineSpan ℝ H hx
    have hx_level : l x = l xF := hlevel_aff hx_aff
    have hx_exposed : x ∈ l.toExposed P := by
      refine ⟨hH_exposed.subset hx, ?_⟩
      intro y hy
      calc
        l y ≤ l xF := hxF_max y hy
        _ = l x := hx_level.symm
    rw [hF_eq]
    exact hx_exposed

/-- Coefficientwise domination on `N \ C` forces the old lifted-cover face to lie inside the
canonical face. -/
private theorem faceSubset_of_offCoverCoeff_le
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (h : Fin n → ℕ)
    (hhvalid :
      is_valid_inequality
        (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
        (KnapsackCoverLifting.natCoeff C h)
        (cover_inequality_rhs C))
    {α : Fin n → ℝ}
    (hle : ∀ j, j ∉ C → α j ≤ h j) :
    lifted_cover_face
        (fun i ↦ (weights i : ℝ))
        (capacity : ℝ)
        C
        α ⊆
      lifted_cover_face
        (fun i ↦ (weights i : ℝ))
        (capacity : ℝ)
        C
        (fun j ↦ (h j : ℝ)) := by
  intro x hx
  rcases (mem_lifted_cover_face_iff.mp hx) with ⟨hxP, hxEqα⟩
  have hsum_le :
      Finset.sum (Finset.univ \ C) (fun j ↦ α j * x j) ≤
        Finset.sum (Finset.univ \ C) (fun j ↦ (h j : ℝ) * x j) := by
    -- Every off-cover coefficient of `α` is bounded above by the interval index `h(j)`.
    refine Finset.sum_le_sum ?_
    intro j hj
    have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
    exact
      mul_le_mul_of_nonneg_right
        (hle j hjC)
        (ZeroOneKnapsack.coord_bounds hxP j).1
  have hrhs_le :
      cover_inequality_rhs C ≤
        Finset.sum C x + Finset.sum (Finset.univ \ C) (fun j ↦ (h j : ℝ) * x j) := by
    calc
      cover_inequality_rhs C
          = Finset.sum C x + Finset.sum (Finset.univ \ C) (fun j ↦ α j * x j) := hxEqα.symm
      _ ≤ Finset.sum C x + Finset.sum (Finset.univ \ C) (fun j ↦ (h j : ℝ) * x j) := by
            simpa [add_comm, add_left_comm, add_assoc] using
              add_le_add_left hsum_le (Finset.sum C x)
  have hrhs_ge :
      Finset.sum C x + Finset.sum (Finset.univ \ C) (fun j ↦ (h j : ℝ) * x j) ≤
        cover_inequality_rhs C := by
    -- Validity of the interval-index inequality bounds the larger coefficient vector.
    simpa [KnapsackCoverLifting.natCoeff_dotProduct] using is_valid_inequality_iff.mp hhvalid hxP
  exact (mem_lifted_cover_face_iff).2 ⟨hxP, le_antisymm hrhs_ge hrhs_le⟩

/-- If the canonical coefficient at `j` is strictly larger than `α j`, then every point on the
`α`-face has `x j = 0`. -/
private theorem faceCoordinateZero_of_strictGap
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (h : Fin n → ℕ)
    {α : Fin n → ℝ}
    (hhvalid :
      is_valid_inequality
        (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
        (KnapsackCoverLifting.natCoeff C h)
        (cover_inequality_rhs C))
    (hle : ∀ k, k ∉ C → α k ≤ h k)
    {j : Fin n}
    (hj : j ∉ C)
    (hstrict : α j < h j) :
    ∀ ⦃x : Fin n → ℝ⦄,
      x ∈ lifted_cover_face (fun i ↦ (weights i : ℝ)) (capacity : ℝ) C α →
        x j = 0 := by
  intro x hx
  rcases (mem_lifted_cover_face_iff.mp hx) with ⟨hxP, hxEqα⟩
  let diffTerm : Fin n → ℝ := fun k ↦ ((h k : ℝ) - α k) * x k
  have hdiff_nonneg :
      ∀ k ∈ Finset.univ \ C, 0 ≤ diffTerm k := by
    intro k hk
    have hkC : k ∉ C := (Finset.mem_sdiff.mp hk).2
    exact
      mul_nonneg
        (sub_nonneg.mpr (hle k hkC))
        (ZeroOneKnapsack.coord_bounds hxP k).1
  have hcanonical_decomp :
      Finset.sum C x + Finset.sum (Finset.univ \ C) (fun k ↦ (h k : ℝ) * x k) =
        (Finset.sum C x + Finset.sum (Finset.univ \ C) (fun k ↦ α k * x k)) +
          Finset.sum (Finset.univ \ C) diffTerm := by
    -- Rewrite the larger lifted sum as the old face value plus the nonnegative coefficient gap.
    calc
      Finset.sum C x + Finset.sum (Finset.univ \ C) (fun k ↦ (h k : ℝ) * x k)
          = Finset.sum C x +
              Finset.sum (Finset.univ \ C) (fun k ↦ α k * x k + diffTerm k) := by
                congr 1
                apply Finset.sum_congr rfl
                intro k hk
                dsimp [diffTerm]
                ring
      _ = (Finset.sum C x + Finset.sum (Finset.univ \ C) (fun k ↦ α k * x k)) +
            Finset.sum (Finset.univ \ C) diffTerm := by
              rw [Finset.sum_add_distrib]
              ring
  have hcanonical_le :
      Finset.sum C x + Finset.sum (Finset.univ \ C) (fun k ↦ (h k : ℝ) * x k) ≤
        cover_inequality_rhs C := by
    -- The canonical valid inequality bounds every point of the ambient knapsack polytope.
    simpa [KnapsackCoverLifting.natCoeff_dotProduct] using is_valid_inequality_iff.mp hhvalid hxP
  have hdiff_le_zero :
      Finset.sum (Finset.univ \ C) diffTerm ≤ 0 := by
    rw [hcanonical_decomp, hxEqα] at hcanonical_le
    linarith
  have hdiff_eq_zero :
      Finset.sum (Finset.univ \ C) diffTerm = 0 := by
    have hdiff_nonneg_sum :
        0 ≤ Finset.sum (Finset.univ \ C) diffTerm :=
      Finset.sum_nonneg fun k hk ↦ hdiff_nonneg k hk
    linarith
  have hj_mem : j ∈ Finset.univ \ C := by
    simp [hj]
  have hterm_le_sum :
      diffTerm j ≤ Finset.sum (Finset.univ \ C) diffTerm := by
    exact Finset.single_le_sum (fun k hk ↦ hdiff_nonneg k hk) hj_mem
  have hterm_eq_zero : diffTerm j = 0 := by
    have hterm_nonneg : 0 ≤ diffTerm j := hdiff_nonneg j hj_mem
    linarith
  by_cases hxj : x j = 0
  · exact hxj
  · have hxj_nonneg : 0 ≤ x j := (ZeroOneKnapsack.coord_bounds hxP j).1
    have hxj_pos : 0 < x j := lt_of_le_of_ne hxj_nonneg (Ne.symm hxj)
    have hgap_pos : 0 < (h j : ℝ) - α j := sub_pos.mpr hstrict
    have hterm_pos : 0 < diffTerm j := by
      dsimp [diffTerm]
      exact mul_pos hgap_pos hxj_pos
    linarith

/-- Under the strengthened upper bound, the canonical lifted-cover face contains a tight point
with the chosen off-cover coordinate equal to `1`. -/
private theorem canonicalFaceWitness
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (h : Fin n → ℕ)
    (lam : ℕ)
    (hctx : OrderedKnapsackCover.IsSetup weights capacity C μ lam)
    (hinterval : HasIntervalIndices weights C μ h)
    (hupper : HasExcessMargin weights C μ h lam)
    {j : Fin n}
    (hj : j ∉ C) :
    ∃ x : Fin n → ℝ,
      x ∈
        lifted_cover_face
          (fun i ↦ (weights i : ℝ))
          (capacity : ℝ)
          C
          (fun k ↦ (h k : ℝ)) ∧
        x j = 1 := by
  rcases hctx with ⟨t, ht, rfl, hdescending, hweights_pos, hweights_le, hCmin, rfl, rfl⟩
  have hs : h j + 1 ≤ t := by
    -- The interval condition forces the chosen index to occur before the cover sum stabilizes.
    by_contra hs
    have ht_le_hj : t ≤ h j := by
      omega
    have ht_le_hj_succ : t ≤ h j + 1 := by
      omega
    have hμhj :
        OrderedKnapsackCover.prefixSum weights t ht (h j) = OrderedKnapsackCover.prefixSum weights t ht t :=
      OrderedKnapsackCover.prefixSum_eq_of_ge weights t ht (h j) ht_le_hj
    have hμhjsucc :
        OrderedKnapsackCover.prefixSum weights t ht (h j + 1) = OrderedKnapsackCover.prefixSum weights t ht t :=
      OrderedKnapsackCover.prefixSum_eq_of_ge weights t ht (h j + 1) ht_le_hj_succ
    have hjinterval := hinterval j hj
    rw [hμhj, hμhjsucc] at hjinterval
    omega
  let x : Fin n → ℝ := suffixWitness t j (h j + 1)
  have hupperj :
      weights j ≤
        OrderedKnapsackCover.prefixSum weights t ht (h j + 1) -
          OrderedKnapsackCover.excess weights capacity t ht :=
    hupper j hj
  have hweight_nat :
      weights j +
          (OrderedKnapsackCover.prefixSum weights t ht t - OrderedKnapsackCover.prefixSum weights t ht (h j + 1)) ≤
        capacity := by
    -- Normalize the strengthened upper bound to the suffix-witness feasibility inequality.
    have hposj : 0 < weights j := hweights_pos j
    have hcover_excess_lt :
        OrderedKnapsackCover.excess weights capacity t ht <
          OrderedKnapsackCover.prefixSum weights t ht (h j + 1) := by
      exact
        (Nat.sub_pos_iff_lt.mp <|
          lt_of_lt_of_le hposj hupperj)
    have hupperj_add :
        weights j + OrderedKnapsackCover.excess weights capacity t ht ≤
          OrderedKnapsackCover.prefixSum weights t ht (h j + 1) := by
      exact
        (Nat.le_sub_iff_add_le hcover_excess_lt.le).mp hupperj
    have hmu_prefix_le :
        OrderedKnapsackCover.prefixSum weights t ht (h j + 1) ≤ OrderedKnapsackCover.prefixSum weights t ht t := by
      have hs_le_n : h j + 1 ≤ n := Nat.le_trans hs ht
      have hprefix_sum_le :
          (OrderedKnapsackCover.prefix (n := n) (h j + 1)).sum weights ≤
            (OrderedKnapsackCover.prefix (n := n) t).sum weights :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (OrderedKnapsackCover.prefix_mono (n := n) hs)
          (by
            intro i hi hino
            exact Nat.zero_le _)
      have hprefix_sum_eq :
          (OrderedKnapsackCover.prefix (n := n) (h j + 1)).sum weights =
            OrderedKnapsackCover.prefixSum weights t ht (h j + 1) := by
        calc
          (OrderedKnapsackCover.prefix (n := n) (h j + 1)).sum weights
              = OrderedKnapsackCover.prefixSum weights (h j + 1) hs_le_n (h j + 1) := by
                  rw [OrderedKnapsackCover.sum_prefix_eq_prefixSum]
          _ = OrderedKnapsackCover.prefixSum weights t ht (h j + 1) := by
                rw [OrderedKnapsackCover.prefixSum_cutoff_eq weights hs_le_n ht hs]
      have hcover_sum_eq :
          (OrderedKnapsackCover.prefix (n := n) t).sum weights =
            OrderedKnapsackCover.prefixSum weights t ht t := by
        rw [OrderedKnapsackCover.sum_prefix_eq_prefixSum]
      rw [hprefix_sum_eq, hcover_sum_eq] at hprefix_sum_le
      exact hprefix_sum_le
    simp only [ge_iff_le] at hupperj_add ⊢
    have hmu_t_ge_capacity :
        capacity ≤ OrderedKnapsackCover.prefixSum weights t ht t := by
      have hcover : IsKnapsackCover weights capacity (OrderedKnapsackCover.prefix (n := n) t) :=
        inferInstance
      have hcover_lt :
          capacity < (OrderedKnapsackCover.prefix (n := n) t).sum weights :=
        (isKnapsackCover_iff weights capacity (OrderedKnapsackCover.prefix (n := n) t)).mp hcover
      rw [OrderedKnapsackCover.sum_prefix_eq_prefixSum weights t ht] at hcover_lt
      exact Nat.le_of_lt hcover_lt
    have hupperj_total :
        weights j + OrderedKnapsackCover.prefixSum weights t ht t ≤
          OrderedKnapsackCover.prefixSum weights t ht (h j + 1) + capacity := by
      have hupperj_add_capacity := Nat.add_le_add_right hupperj_add capacity
      calc
        weights j + OrderedKnapsackCover.prefixSum weights t ht t
            = weights j +
                ((OrderedKnapsackCover.prefixSum weights t ht t - capacity) + capacity) := by
                  rw [Nat.sub_add_cancel hmu_t_ge_capacity]
        _ = (weights j + (OrderedKnapsackCover.prefixSum weights t ht t - capacity)) + capacity := by
              omega
        _ ≤ OrderedKnapsackCover.prefixSum weights t ht (h j + 1) + capacity := hupperj_add_capacity
    have hmu_split :
        OrderedKnapsackCover.prefixSum weights t ht t =
          OrderedKnapsackCover.prefixSum weights t ht (h j + 1) +
            (OrderedKnapsackCover.prefixSum weights t ht t - OrderedKnapsackCover.prefixSum weights t ht (h j + 1)) := by
      omega
    have hcombined :
        weights j +
            (OrderedKnapsackCover.prefixSum weights t ht t - OrderedKnapsackCover.prefixSum weights t ht (h j + 1)) +
            OrderedKnapsackCover.prefixSum weights t ht (h j + 1) ≤
          OrderedKnapsackCover.prefixSum weights t ht (h j + 1) + capacity := by
      calc
        weights j +
            (OrderedKnapsackCover.prefixSum weights t ht t - OrderedKnapsackCover.prefixSum weights t ht (h j + 1)) +
            OrderedKnapsackCover.prefixSum weights t ht (h j + 1)
            = weights j + OrderedKnapsackCover.prefixSum weights t ht t := by
                rw [hmu_split]
                omega
        _ ≤ OrderedKnapsackCover.prefixSum weights t ht (h j + 1) + capacity := hupperj_total
    omega
  have hx_set :
      x ∈ zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) := by
    -- The explicit suffix witness is feasible exactly under the normalized residual inequality.
    refine
      suffixWitnessFeasible
        weights capacity t ht hj (h j + 1) hs ?_
    exact_mod_cast hweight_nat
  have hx_poly :
      x ∈ zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ) := by
    rw [zero_one_knapsack_polytope_eq_convexHull]
    exact subset_convexHull ℝ _ hx_set
  have hx_eq :
      KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := n) t) h ⬝ᵥ x =
        cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t) := by
    -- The same witness saturates the canonical lifted inequality at equality.
    calc
      KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := n) t) h ⬝ᵥ x
          =
            KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := n) t) h ⬝ᵥ
              suffixWitness t j (h j + 1) := by
                rfl
      _ = KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := n) t) h j +
            ((t - (h j + 1 : ℕ)) : ℝ) := by
              refine
                suffixWitnessCoeff
                  (t := t)
                  (ht := ht)
                  (α := KnapsackCoverLifting.natCoeff (OrderedKnapsackCover.prefix (n := n) t) h)
                  ?_
                  hj
                  (h j + 1)
                  hs
              intro i hi
              simpa using
                KnapsackCoverLifting.natCoeff_of_mem
                  (C := OrderedKnapsackCover.prefix (n := n) t)
                  (h := h)
                  hi
      _ = (h j : ℝ) + ((t - (h j + 1 : ℕ)) : ℝ) := by
            simp [KnapsackCoverLifting.natCoeff_of_not_mem hj]
      _ = cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t) := by
            rw [cover_inequality_rhs_eq, OrderedKnapsackCover.card_prefix (n := n) t ht]
            norm_num
            ring
  have hxj : x j = 1 := by
    -- The witness explicitly turns on the chosen pivot coordinate.
    simp [x, suffixWitness, suffixWitnessSupport]
  refine ⟨x, ?_, hxj⟩
  refine (mem_lifted_cover_face_iff).2 ⟨hx_poly, ?_⟩
  simpa [KnapsackCoverLifting.natCoeff_dotProduct] using hx_eq

/-- Every facet-defining lifting matches the interval-index coefficients on coordinates outside
the cover. -/
private theorem offCoverEqOfMemFacetDefining
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (h : Fin n → ℕ)
    (lam : ℕ)
    (hctx : OrderedKnapsackCover.IsSetup weights capacity C μ lam)
    (hinterval : HasIntervalIndices weights C μ h)
    (hupper : HasExcessMargin weights C μ h lam)
    {α : Fin n → ℝ}
    (hα : α ∈ facet_defining_liftings_of_minimal_cover_inequality weights capacity C)
    {j : Fin n}
    (hj : j ∉ C) :
    α j = (h j : ℝ) := by
  have hαvalid :
      α ∈ valid_liftings_of_minimal_cover_inequality weights capacity C :=
    (mem_facet_defining_liftings_of_minimal_cover_inequality_iff.mp hα).1
  have hhvalid_poly :
      is_valid_inequality
        (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
        (KnapsackCoverLifting.natCoeff C h)
        (cover_inequality_rhs C) := by
    -- Use the already-packaged binary-set validity and pass to the convex hull.
    exact
      polytopeValid_of_setValid
        (fun i ↦ (weights i : ℝ))
        (capacity : ℝ)
        (KnapsackCoverLifting.natCoeff C h)
        (cover_inequality_rhs C)
        (setValidOfIntervalIndices weights capacity C μ h ⟨lam, hctx⟩ hinterval)
  have hcoeff_le :
      ∀ k, k ∉ C → α k ≤ h k := by
    intro k hk
    exact
      coeff_le_of_mem_validLifting
        weights capacity C μ h lam hctx hupper hαvalid hk
  let P :=
    zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ)
  let Fα :=
    lifted_cover_face (fun i ↦ (weights i : ℝ)) (capacity : ℝ) C α
  let Fh :=
    lifted_cover_face (fun i ↦ (weights i : ℝ)) (capacity : ℝ) C (fun k ↦ (h k : ℝ))
  have hsubset : Fα ⊆ Fh := by
    -- Any face point for `α` also satisfies the interval-index inequality at equality.
    exact
      faceSubset_of_offCoverCoeff_le
        weights capacity C h hhvalid_poly hcoeff_le
  have hfacetα : IsFacetOf P Fα := by
    -- The given lifting is facet-defining by hypothesis.
    simpa [P, Fα] using
      (mem_facet_defining_liftings_of_cover_inequality_iff.mp
        (mem_facet_defining_liftings_of_minimal_cover_inequality_iff.mp hα).2)
  have hfaceth : IsFacetOf P Fh := by
    -- The interval-index lifting is also facet-defining under the stronger upper bound.
    have hfaceth_raw :
        IsFacetOf P
          (lifted_cover_face
            (fun i ↦ (weights i : ℝ))
            (capacity : ℝ)
            C
            (KnapsackCoverLifting.natCoeff C h)) := by
      simpa [P] using
        (mem_facet_defining_liftings_of_cover_inequality_iff.mp
          (coverFacetMembershipOfUpperBound
            weights capacity C μ h lam hctx hinterval hupper))
    have hface_eq :
        lifted_cover_face
            (fun i ↦ (weights i : ℝ))
            (capacity : ℝ)
            C
            (KnapsackCoverLifting.natCoeff C h) = Fh := by
      have hcoeff_eq :
          lifted_cover_inequality_coeff C (KnapsackCoverLifting.natCoeff C h) =
            lifted_cover_inequality_coeff C (fun k ↦ (h k : ℝ)) := by
        funext i
        by_cases hi : i ∈ C
        · simp [lifted_cover_inequality_coeff, hi]
        · simp [KnapsackCoverLifting.natCoeff, lifted_cover_inequality_coeff, hi]
      simp [Fh, lifted_cover_face, hcoeff_eq]
    simpa [hface_eq] using hfaceth_raw
  by_cases hEq : α j = (h j : ℝ)
  · exact hEq
  · have hstrict : α j < h j := lt_of_le_of_ne (hcoeff_le j hj) hEq
    have hzero_on_face :
        ∀ ⦃x : Fin n → ℝ⦄, x ∈ Fα → x j = 0 :=
      faceCoordinateZero_of_strictGap
        weights capacity C h hhvalid_poly hcoeff_le hj hstrict
    have hface_eq : Fα = Fh :=
      facet_eq_of_subset hfacetα hfaceth hsubset
    obtain ⟨xbar, hxbarFh, hxbarj⟩ :=
      canonicalFaceWitness
        weights capacity C μ h lam hctx hinterval hupper hj
    have hxbarFα : xbar ∈ Fα := by
      simpa [hface_eq] using hxbarFh
    have hxbar_zero : xbar j = 0 := hzero_on_face hxbarFα
    linarith

/-- For an ordered minimal cover `C` with partial sums `μ`, indices satisfying `μ (h j) ≤
weights j < μ (h j + 1)` off `C` give a valid lifting with coefficients `1` on `C` and `h j`
off `C`, at right-hand side `|C| - 1`. -/
theorem natCoeff_mem_validLiftings
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (h : Fin n → ℕ)
    (hctx : ∃ lam, OrderedKnapsackCover.IsSetup weights capacity C μ lam)
    (hinterval : HasIntervalIndices weights C μ h) :
    KnapsackCoverLifting.natCoeff C h ∈
      valid_liftings_of_minimal_cover_inequality weights capacity C := by
  rw [mem_valid_liftings_of_minimal_cover_inequality_iff]
  constructor
  · intro j hj
    -- The displayed lifting keeps the cover coefficients fixed by construction.
    simpa using KnapsackCoverLifting.natCoeff_of_mem (C := C) (h := h) hj
  · -- First prove validity on the binary knapsack set, then pass to the convex-hull polytope.
    exact
      polytopeValid_of_setValid
        (fun j ↦ (weights j : ℝ))
        (capacity : ℝ)
        (KnapsackCoverLifting.natCoeff C h)
        (cover_inequality_rhs C)
        (setValidOfIntervalIndices
          weights capacity C μ h hctx hinterval)

/-- Under the ordered cover setup and the interval conditions, the prescribed natural
coefficient vector defines a valid inequality on the binary knapsack polytope. -/
theorem natCoeff_isValid
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (h : Fin n → ℕ)
    (hctx : ∃ lam, OrderedKnapsackCover.IsSetup weights capacity C μ lam)
    (hinterval : HasIntervalIndices weights C μ h) :
    is_valid_inequality
      (zero_one_knapsack_polytope (fun j ↦ (weights j : ℝ)) (capacity : ℝ))
      (KnapsackCoverLifting.natCoeff C h)
      (cover_inequality_rhs C) := by
  exact
    (mem_valid_liftings_of_minimal_cover_inequality_iff.mp
      (natCoeff_mem_validLiftings
        weights capacity C μ h hctx hinterval)).2

/-- For an ordered minimal cover with the interval conditions, the additional bound `weights j
≤ μ (h j + 1) - lam` at each off-cover index makes the prescribed lifting facet-defining. -/
theorem natCoeff_mem_facetDefiningLiftings
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (h : Fin n → ℕ)
    (lam : ℕ)
    (hctx : OrderedKnapsackCover.IsSetup weights capacity C μ lam)
    (hinterval : HasIntervalIndices weights C μ h)
    (hupper : HasExcessMargin weights C μ h lam) :
    KnapsackCoverLifting.natCoeff C h ∈
      facet_defining_liftings_of_minimal_cover_inequality weights capacity C := by
  rw [mem_facet_defining_liftings_of_minimal_cover_inequality_iff]
  constructor
  · -- The facet statement already contains the valid-lifting part as its first component.
    exact natCoeff_mem_validLiftings weights capacity C μ h ⟨lam, hctx⟩ hinterval
  · -- The strengthened upper bound upgrades the valid lifting to a facet-defining one.
    exact
      coverFacetMembershipOfUpperBound
        weights capacity C μ h lam hctx hinterval hupper

/-- Under the ordered cover setup, interval conditions, and excess margin, the lifted equality
face of the natural coefficient vector is a facet of the knapsack polytope. -/
theorem natCoeff_mem_coverFacetLiftings
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (h : Fin n → ℕ)
    (lam : ℕ)
    (hctx : OrderedKnapsackCover.IsSetup weights capacity C μ lam)
    (hinterval : HasIntervalIndices weights C μ h)
    (hupper : HasExcessMargin weights C μ h lam) :
    KnapsackCoverLifting.natCoeff C h ∈
      facet_defining_liftings_of_cover_inequality
        (fun j ↦ (weights j : ℝ))
        (capacity : ℝ)
        C := by
  exact
    (mem_facet_defining_liftings_of_minimal_cover_inequality_iff.mp
      (natCoeff_mem_facetDefiningLiftings
        weights capacity C μ h lam hctx hinterval hupper)).2

/-- Under the ordered cover setup, interval conditions, and excess margin, every facet-defining
lifting coincides with the natural coefficient vector on all coordinates. -/
theorem eq_natCoeff_of_mem_facetDefiningLiftings
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (μ : ℕ → ℕ)
    (h : Fin n → ℕ)
    (lam : ℕ)
    (hctx : OrderedKnapsackCover.IsSetup weights capacity C μ lam)
    (hinterval : HasIntervalIndices weights C μ h)
    (hupper : HasExcessMargin weights C μ h lam)
    {α : Fin n → ℝ}
    (hα : α ∈ facet_defining_liftings_of_minimal_cover_inequality weights capacity C) :
    α = KnapsackCoverLifting.natCoeff C h := by
  ext j
  by_cases hj : j ∈ C
  · have hvalid :
        α ∈ valid_liftings_of_minimal_cover_inequality weights capacity C :=
      (mem_facet_defining_liftings_of_minimal_cover_inequality_iff.mp hα).1
    -- On the cover, every valid lifting matches the interval-index coefficient vector.
    simpa using eqOnCoverOfMemValidLiftings weights capacity C h hvalid hj
  · -- Off the cover, the strengthened upper bound forces the exact interval index.
    simpa [KnapsackCoverLifting.natCoeff_of_not_mem hj] using
      offCoverEqOfMemFacetDefining
        weights capacity C μ h lam hctx hinterval hupper hα hj

/-- The closed interval condition is `μ_h ≤ a_j ≤ μ_{h+1} - λ` in natural arithmetic. -/
def InExactInterval
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n)
    (j : Fin n)
    (h : ℕ) : Prop :=
  OrderedKnapsackCover.prefixSum weights t ht h ≤ weights j ∧
    weights j ≤ OrderedKnapsackCover.prefixSum weights t ht (h + 1) -
      OrderedKnapsackCover.excess weights capacity t ht

/-- Expanding `InExactInterval weights capacity t ht j h` recovers the
closed interval condition `μ_h ≤ a_j ≤ μ_{h+1} - λ`. -/
theorem inExactInterval_iff
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n)
    (j : Fin n)
    (h : ℕ) :
    InExactInterval weights capacity t ht j h ↔
      OrderedKnapsackCover.prefixSum weights t ht h ≤ weights j ∧
        weights j ≤ OrderedKnapsackCover.prefixSum weights t ht (h + 1) -
          OrderedKnapsackCover.excess weights capacity t ht :=
  Iff.rfl

/-- The open boundary interval condition is `μ_{h+1} - λ < a_j < μ_{h+1}` in natural arithmetic. -/
def InBoundaryInterval
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n)
    (j : Fin n)
    (h : ℕ) : Prop :=
  OrderedKnapsackCover.prefixSum weights t ht (h + 1) -
      OrderedKnapsackCover.excess weights capacity t ht <
    weights j ∧
    weights j < OrderedKnapsackCover.prefixSum weights t ht (h + 1)

/-- Expanding `InBoundaryInterval weights capacity t ht j h` recovers the
open interval condition `μ_{h+1} - λ < a_j < μ_{h+1}`. -/
theorem inBoundaryInterval_iff
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n)
    (j : Fin n)
    (h : ℕ) :
    InBoundaryInterval weights capacity t ht j h ↔
    OrderedKnapsackCover.prefixSum weights t ht (h + 1) -
          OrderedKnapsackCover.excess weights capacity t ht <
        weights j ∧
        weights j < OrderedKnapsackCover.prefixSum weights t ht (h + 1) :=
  Iff.rfl

/-- If the off-cover weight lies below `μ_s - λ`, then the suffix
starting at `s` together with the off-cover item fits within the knapsack capacity. -/
theorem suffixWeight_add_le_capacity
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n)
    (hC : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix t))
    {j : Fin n}
    {s : ℕ}
    (hst : s ≤ t)
    (hμs :
      OrderedKnapsackCover.excess weights capacity t ht ≤ OrderedKnapsackCover.prefixSum weights t ht s)
    (hupper :
      weights j ≤ OrderedKnapsackCover.prefixSum weights t ht s -
        OrderedKnapsackCover.excess weights capacity t ht) :
    weights j + (OrderedKnapsackCover.prefixSum weights t ht t - OrderedKnapsackCover.prefixSum weights t ht s) ≤ capacity := by
  have hmu_t_ge_capacity : capacity ≤ OrderedKnapsackCover.prefixSum weights t ht t := by
    have hcover : IsKnapsackCover weights capacity (OrderedKnapsackCover.prefix t) := inferInstance
    have hcover_lt :
        capacity < (OrderedKnapsackCover.prefix t).sum weights :=
      (isKnapsackCover_iff weights capacity (OrderedKnapsackCover.prefix t)).mp hcover
    rw [OrderedKnapsackCover.sum_prefix_eq_prefixSum weights t ht] at hcover_lt
    exact Nat.le_of_lt hcover_lt
  have hupper' :
      weights j + OrderedKnapsackCover.excess weights capacity t ht ≤ OrderedKnapsackCover.prefixSum weights t ht s :=
    (Nat.le_sub_iff_add_le hμs).mp hupper
  have hs_le_n : s ≤ n := Nat.le_trans hst ht
  have hmu_prefix_le :
      OrderedKnapsackCover.prefixSum weights t ht s ≤ OrderedKnapsackCover.prefixSum weights t ht t := by
    have hnonnegative :
        ∀ i ∈ OrderedKnapsackCover.prefix (n := n) t,
          i ∉ OrderedKnapsackCover.prefix (n := n) s → 0 ≤ weights i := by
      intro i hi hino
      exact Nat.zero_le _
    have hprefix_sum_le :
        (OrderedKnapsackCover.prefix (n := n) s).sum weights ≤
          (OrderedKnapsackCover.prefix (n := n) t).sum weights :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (OrderedKnapsackCover.prefix_mono (n := n) hst)
        hnonnegative
    have hprefix_sum_eq :
        (OrderedKnapsackCover.prefix (n := n) s).sum weights =
          OrderedKnapsackCover.prefixSum weights t ht s := by
      calc
        (OrderedKnapsackCover.prefix (n := n) s).sum weights
            = OrderedKnapsackCover.prefixSum weights s hs_le_n s := by
                rw [OrderedKnapsackCover.sum_prefix_eq_prefixSum]
        _ = OrderedKnapsackCover.prefixSum weights t ht s := by
              rw [OrderedKnapsackCover.prefixSum_cutoff_eq weights hs_le_n ht hst]
    have hcover_sum_eq :
        (OrderedKnapsackCover.prefix (n := n) t).sum weights =
          OrderedKnapsackCover.prefixSum weights t ht t := by
      rw [OrderedKnapsackCover.sum_prefix_eq_prefixSum]
    rw [hprefix_sum_eq, hcover_sum_eq] at hprefix_sum_le
    exact hprefix_sum_le
  -- Rewrite the residual-capacity inequality into the target suffix form once.
  have hupper'' :
      weights j + (OrderedKnapsackCover.prefixSum weights t ht t - capacity) ≤ OrderedKnapsackCover.prefixSum weights t ht s := by
    simpa [OrderedKnapsackCover.excess] using hupper'
  omega

/-- The exact interval hypothesis already forces the upper bound
`α j ≤ h` from validity. -/
theorem coeff_le_of_inExactInterval
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n)
    (hC : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix t))
    {α : Fin n → ℝ}
    (hαvalid :
      α ∈ valid_liftings_of_minimal_cover_inequality weights capacity (OrderedKnapsackCover.prefix t))
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    {h : ℕ}
    (hh : h < t)
    (hinterval : InExactInterval weights capacity t ht j h) :
    α j ≤ h := by
  have hαcover :
      ∀ i ∈ OrderedKnapsackCover.prefix t, α i = 1 :=
    (mem_valid_liftings_of_minimal_cover_inequality_iff.mp hαvalid).1
  have hαvalid_poly :
      is_valid_inequality
        (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
        α
        (cover_inequality_rhs (OrderedKnapsackCover.prefix t)) :=
    (mem_valid_liftings_of_minimal_cover_inequality_iff.mp hαvalid).2
  -- Move validity from the convex hull owner back to the binary knapsack set.
  have hαvalid_set :
      is_valid_inequality
        (zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
        α
        (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t)) := by
    rw [zero_one_knapsack_polytope_eq_convexHull] at hαvalid_poly
    exact is_valid_inequality_convexHull_iff.mp hαvalid_poly
  have hs : h + 1 ≤ t := Nat.succ_le_of_lt hh
  have hlam_le_mu :
      OrderedKnapsackCover.excess weights capacity t ht ≤ OrderedKnapsackCover.prefixSum weights t ht (h + 1) := by
    -- Minimality bounds the cover excess by every cover weight, hence by the next partial sum.
    rw [OrderedKnapsackCover.prefixSum_succ_of_lt weights t ht h hh]
    have hlam_le_weight :
        OrderedKnapsackCover.excess weights capacity t ht ≤
          OrderedKnapsackCover.prefixWeights weights ht ⟨h, hh⟩ :=
      OrderedKnapsackCover.excess_le_prefixWeight weights capacity t ht hC ⟨h, hh⟩
    omega
  have hfeasible_nat :
      weights j + (OrderedKnapsackCover.prefixSum weights t ht t - OrderedKnapsackCover.prefixSum weights t ht (h + 1)) ≤
        capacity :=
    suffixWeight_add_le_capacity
      weights capacity t ht hC hs hlam_le_mu hinterval.2
  have hfeasible :
      (weights j : ℝ) +
          (((OrderedKnapsackCover.prefixSum weights t ht t - OrderedKnapsackCover.prefixSum weights t ht (h + 1) : ℕ) : ℝ)) ≤
        capacity := by
    exact_mod_cast hfeasible_nat
  have hx_mem :
      suffixWitness t j (h + 1) ∈
        zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) :=
    suffixWitnessFeasible weights capacity t ht hj (h + 1) hs hfeasible
  have hx_valid := is_valid_inequality_iff.mp hαvalid_set hx_mem
  have hcoeff := suffixWitnessCoeff t ht hαcover hj (h + 1) hs
  have hcover_rhs :
      cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t) = (t : ℝ) - 1 := by
    rw [cover_inequality_rhs_eq, OrderedKnapsackCover.card_prefix (n := n) t ht]
  have hsucc_real :
      ((h + 1 : ℕ) : ℝ) = (h : ℝ) + 1 := by
    norm_num
  -- Evaluate the witness and compare it with the cover right-hand side.
  rw [hcoeff, hcover_rhs] at hx_valid
  linarith [hsucc_real]

/-- The boundary interval hypothesis still gives the upper bound
`α j ≤ h + 1` from validity. -/
theorem coeff_le_succ_of_inBoundaryInterval
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n)
    (hweights_le : ∀ j, weights j ≤ capacity)
    (hC : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix t))
    {α : Fin n → ℝ}
    (hαvalid :
      α ∈ valid_liftings_of_minimal_cover_inequality weights capacity (OrderedKnapsackCover.prefix t))
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    {h : ℕ}
    (hh : h < t)
    (hinterval : InBoundaryInterval weights capacity t ht j h) :
    α j ≤ h + 1 := by
  have hαcover :
      ∀ i ∈ OrderedKnapsackCover.prefix t, α i = 1 :=
    (mem_valid_liftings_of_minimal_cover_inequality_iff.mp hαvalid).1
  have hαvalid_poly :
      is_valid_inequality
        (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
        α
        (cover_inequality_rhs (OrderedKnapsackCover.prefix t)) :=
    (mem_valid_liftings_of_minimal_cover_inequality_iff.mp hαvalid).2
  -- Move validity from the convex hull owner back to the binary knapsack set.
  have hαvalid_set :
      is_valid_inequality
        (zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
        α
        (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t)) := by
    rw [zero_one_knapsack_polytope_eq_convexHull] at hαvalid_poly
    exact is_valid_inequality_convexHull_iff.mp hαvalid_poly
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hh) with hs | hs
  · have hs' : h + 2 ≤ t := Nat.succ_le_of_lt hs
    have hlam_le_mu :
        OrderedKnapsackCover.excess weights capacity t ht ≤ OrderedKnapsackCover.prefixSum weights t ht (h + 2) := by
      -- In the strict case, the next cover weight still dominates the cover excess.
      rw [OrderedKnapsackCover.prefixSum_succ_of_lt weights t ht (h + 1) hs]
      have hlam_le_weight :
          OrderedKnapsackCover.excess weights capacity t ht ≤
            OrderedKnapsackCover.prefixWeights weights ht ⟨h + 1, hs⟩ :=
        OrderedKnapsackCover.excess_le_prefixWeight weights capacity t ht hC ⟨h + 1, hs⟩
      omega
    have hupper :
        weights j ≤ OrderedKnapsackCover.prefixSum weights t ht (h + 2) -
          OrderedKnapsackCover.excess weights capacity t ht := by
      have hmu_gap :
          OrderedKnapsackCover.prefixSum weights t ht (h + 1) ≤
            OrderedKnapsackCover.prefixSum weights t ht (h + 2) -
              OrderedKnapsackCover.excess weights capacity t ht := by
        rw [OrderedKnapsackCover.prefixSum_succ_of_lt weights t ht (h + 1) hs]
        have hlam_le_weight :
            OrderedKnapsackCover.excess weights capacity t ht ≤
              OrderedKnapsackCover.prefixWeights weights ht ⟨h + 1, hs⟩ :=
          OrderedKnapsackCover.excess_le_prefixWeight weights capacity t ht hC ⟨h + 1, hs⟩
        omega
      have hweights_le_mu : weights j ≤ OrderedKnapsackCover.prefixSum weights t ht (h + 1) :=
        Nat.le_of_lt hinterval.2
      exact le_trans hweights_le_mu hmu_gap
    have hfeasible_nat :
        weights j + (OrderedKnapsackCover.prefixSum weights t ht t - OrderedKnapsackCover.prefixSum weights t ht (h + 2)) ≤
          capacity :=
      suffixWeight_add_le_capacity
        weights capacity t ht hC hs' hlam_le_mu hupper
    have hfeasible :
        (weights j : ℝ) +
            (((OrderedKnapsackCover.prefixSum weights t ht t - OrderedKnapsackCover.prefixSum weights t ht (h + 2) : ℕ) : ℝ)) ≤
          capacity := by
      exact_mod_cast hfeasible_nat
    have hx_mem :
        suffixWitness t j (h + 2) ∈
          zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) :=
      suffixWitnessFeasible weights capacity t ht hj (h + 2) hs' hfeasible
    have hx_valid := is_valid_inequality_iff.mp hαvalid_set hx_mem
    have hcoeff := suffixWitnessCoeff t ht hαcover hj (h + 2) hs'
    have hcover_rhs :
        cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t) = (t : ℝ) - 1 := by
      rw [cover_inequality_rhs_eq, OrderedKnapsackCover.card_prefix (n := n) t ht]
    have hsucc_real :
        ((h + 2 : ℕ) : ℝ) = (h : ℝ) + 2 := by
      norm_num
    -- The shifted suffix witness leaves room for at most the coefficient `h + 1`.
    rw [hcoeff, hcover_rhs] at hx_valid
    linarith [hsucc_real]
  · have hmu_t_ge_capacity : capacity ≤ OrderedKnapsackCover.prefixSum weights t ht t := by
      have hcover : IsKnapsackCover weights capacity (OrderedKnapsackCover.prefix t) := inferInstance
      have hcover_lt :
          capacity < (OrderedKnapsackCover.prefix t).sum weights :=
        (isKnapsackCover_iff weights capacity (OrderedKnapsackCover.prefix t)).mp hcover
      rw [OrderedKnapsackCover.sum_prefix_eq_prefixSum weights t ht] at hcover_lt
      exact Nat.le_of_lt hcover_lt
    have hcapacity_eq :
        OrderedKnapsackCover.prefixSum weights t ht (h + 1) -
            OrderedKnapsackCover.excess weights capacity t ht =
          capacity := by
      have hs' : h + 1 = t := by
        simpa using hs
      rw [hs', OrderedKnapsackCover.excess]
      omega
    have hcapacity_lt : capacity < weights j := by
      simpa [hcapacity_eq] using hinterval.1
    -- At the last step the open interval would require
    -- `capacity < weights j < μ_t`, contradicting the individual weight bound.
    exact (False.elim <| not_lt_of_ge (hweights_le j) hcapacity_lt)

/-- Replacing a selected item by
a no-heavier family of zero coordinates preserves binary knapsack feasibility. -/
private theorem coverExchange_mem_knapsack
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    {x : Fin n → ℝ}
    (hx : x ∈ zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
    {j : Fin n}
    (hxj : x j = 1)
    (H : Finset (Fin n))
    (hjH : j ∉ H)
    (hzero : ∀ i ∈ H, x i = 0)
    (hweight : H.sum weights ≤ weights j) :
    x + cover_indicator H - Pi.single j (1 : ℝ) ∈
      zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) := by
  have hxData := (mem_zero_one_knapsack_set_iff _ _ _).mp hx
  let y : Fin n → ℝ := x + cover_indicator H - Pi.single j (1 : ℝ)
  change y ∈ zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ)
  rw [mem_zero_one_knapsack_set_iff]
  constructor
  · intro i
    by_cases hiH : i ∈ H
    · have hij : i ≠ j := by
        intro hij
        subst i
        exact hjH hiH
      right
      simp [y, Pi.add_apply, Pi.sub_apply, cover_indicator, hiH, hzero i hiH, hij]
    · by_cases hij : i = j
      · subst i
        left
        simp [y, Pi.add_apply, Pi.sub_apply, cover_indicator, hiH, hxj]
      · rcases hxData.1 i with hxi | hxi
        · left
          simp [y, Pi.add_apply, Pi.sub_apply, cover_indicator, hiH, hxi, hij]
        · right
          simp [y, Pi.add_apply, Pi.sub_apply, cover_indicator, hiH, hxi, hij]
  · have hweightReal : ((H.sum weights : ℕ) : ℝ) ≤ weights j := by
      exact_mod_cast hweight
    have hdot :
        ∑ i, (weights i : ℝ) * y i =
          ∑ i, (weights i : ℝ) * x i + ((H.sum weights : ℕ) : ℝ) - weights j := by
      calc
        ∑ i, (weights i : ℝ) * y i =
            (fun i ↦ (weights i : ℝ)) ⬝ᵥ
              (x + cover_indicator H - Pi.single j (1 : ℝ)) := by
                simp [y, dotProduct]
        _ = (fun i ↦ (weights i : ℝ)) ⬝ᵥ x +
              (fun i ↦ (weights i : ℝ)) ⬝ᵥ cover_indicator H -
                (fun i ↦ (weights i : ℝ)) ⬝ᵥ Pi.single j (1 : ℝ) := by
                  rw [dotProduct_sub, dotProduct_add]
        _ = ∑ i, (weights i : ℝ) * x i +
              H.sum (fun i ↦ (weights i : ℝ)) - weights j := by
                rw [dotProduct_comm (fun i ↦ (weights i : ℝ)) (cover_indicator H),
                  coverIndicator_dot_eq_sum]
                simp [dotProduct, Pi.single_apply]
        _ = ∑ i, (weights i : ℝ) * x i + ((H.sum weights : ℕ) : ℝ) - weights j := by
              rw [Nat.cast_sum]
    -- The exchange does not increase total weight, so the old capacity bound closes the goal.
    rw [hdot]
    linarith [hxData.2]

/-- Exchanging a selected
off-cover item for `h` zero cover coordinates identifies the updated and old objectives. -/
private theorem updatedCoeff_dot_exchange
    {t h : ℕ}
    {x α : Fin n → ℝ}
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    (hxj : x j = 1)
    (H : Finset (Fin n))
    (hHC : H ⊆ OrderedKnapsackCover.prefix t)
    (hHcard : H.card = h) :
    lifted_cover_inequality_coeff
          (OrderedKnapsackCover.prefix t) (Function.update α j (h : ℝ)) ⬝ᵥ x =
      lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α ⬝ᵥ
        (x + cover_indicator H - Pi.single j (1 : ℝ)) := by
  have hjH : j ∉ H := fun hj' ↦ hj (hHC hj')
  have hHcoeff :
      H.sum (lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α) = (h : ℝ) := by
    calc
      H.sum (lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α) =
          H.sum (fun _ ↦ (1 : ℝ)) := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [lifted_cover_inequality_coeff, hHC hi]
      _ = (H.card : ℝ) := by simp
      _ = (h : ℝ) := by rw [hHcard]
  have hbasej : lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α j = α j := by
    simp [lifted_cover_inequality_coeff, hj]
  have hupdate :
      lifted_cover_inequality_coeff
          (OrderedKnapsackCover.prefix t) (Function.update α j (h : ℝ)) =
        lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α +
          Pi.single j ((h : ℝ) - α j) := by
    funext i
    by_cases hij : i = j
    · subst i
      simp [lifted_cover_inequality_coeff, hj]
    · by_cases hi : i ∈ OrderedKnapsackCover.prefix t
      · simp [lifted_cover_inequality_coeff, hi, hij]
      · simp [lifted_cover_inequality_coeff, hi, hij, Function.update]
  have hleft :
      lifted_cover_inequality_coeff
          (OrderedKnapsackCover.prefix t) (Function.update α j (h : ℝ)) ⬝ᵥ x =
        lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α ⬝ᵥ x +
          ((h : ℝ) - α j) := by
    rw [hupdate, add_dotProduct]
    simp [dotProduct, Pi.single_apply, hxj]
  have hright :
      lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α ⬝ᵥ
          (x + cover_indicator H - Pi.single j (1 : ℝ)) =
        lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α ⬝ᵥ x +
          (h : ℝ) - α j := by
    calc
      lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α ⬝ᵥ
            (x + cover_indicator H - Pi.single j (1 : ℝ)) =
          lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α ⬝ᵥ x +
            lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α ⬝ᵥ cover_indicator H -
              lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α ⬝ᵥ
                Pi.single j (1 : ℝ) := by
                  rw [dotProduct_sub, dotProduct_add]
      _ = lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α ⬝ᵥ x +
            H.sum (lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α) -
              lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α j := by
                rw [dotProduct_comm
                    (lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α)
                    (cover_indicator H),
                  coverIndicator_dot_eq_sum]
                simp [dotProduct, Pi.single_apply]
      _ = lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α ⬝ᵥ x +
            (h : ℝ) - α j := by rw [hHcoeff, hbasej]
  -- Both objectives are the same singleton perturbation of the old lifted objective.
  rw [hleft, hright]
  ring

/-- If the first `h` cover
weights fit under an off-cover weight, replacing that lifting coefficient by `h` remains valid. -/
private theorem validCoefficientUpdateOfMuLeWeight
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n)
    (hC : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix t))
    (hdescending : OrderedKnapsackCover.HasDescendingWeights weights ht)
    {α : Fin n → ℝ}
    (hαvalid :
      α ∈ valid_liftings_of_minimal_cover_inequality
        weights capacity (OrderedKnapsackCover.prefix t))
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    {h : ℕ}
    (hmu : OrderedKnapsackCover.prefixSum weights t ht h ≤ weights j) :
    is_valid_inequality
      (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
      (lifted_cover_inequality_coeff
        (OrderedKnapsackCover.prefix t) (Function.update α j (h : ℝ)))
      (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t)) := by
  classical
  have hαcover : ∀ i ∈ OrderedKnapsackCover.prefix t, α i = 1 :=
    (mem_valid_liftings_of_minimal_cover_inequality_iff.mp hαvalid).1
  have hαfixed :
      lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α = α := by
    funext i
    by_cases hi : i ∈ OrderedKnapsackCover.prefix t
    · simp [lifted_cover_inequality_coeff, hi, hαcover i hi]
    · simp [lifted_cover_inequality_coeff, hi]
  have hαpoly := (mem_valid_liftings_of_minimal_cover_inequality_iff.mp hαvalid).2
  have hαset :
      is_valid_inequality
        (zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
        (lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α)
        (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t)) := by
    rw [zero_one_knapsack_polytope_eq_convexHull] at hαpoly
    simpa [hαfixed] using is_valid_inequality_convexHull_iff.mp hαpoly
  rw [zero_one_knapsack_polytope_eq_convexHull]
  apply is_valid_inequality_convexHull_iff.mpr
  apply is_valid_inequality_iff.mpr
  intro x hx
  have hxData := (mem_zero_one_knapsack_set_iff _ _ _).mp hx
  rcases hxData.1 j with hxj | hxj
  · -- When the pivot is zero, updating its coefficient does not alter the objective.
    have hcoeffEq :
        lifted_cover_inequality_coeff
              (OrderedKnapsackCover.prefix t) (Function.update α j (h : ℝ)) ⬝ᵥ x =
          lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α ⬝ᵥ x := by
      rw [dotProduct, dotProduct]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hij : i = j
      · subst i
        simp [lifted_cover_inequality_coeff, hj, hxj]
      · simp [lifted_cover_inequality_coeff, hij, Function.update]
    rw [hcoeffEq]
    exact is_valid_inequality_iff.mp hαset hx
  · let Z : Finset (Fin n) :=
      (OrderedKnapsackCover.prefix t).filter (fun i ↦ x i = 0)
    have hZsubset : Z ⊆ OrderedKnapsackCover.prefix t := by
      intro i hi
      exact (Finset.mem_filter.mp hi).1
    have hZzero : ∀ i ∈ Z, x i = 0 := by
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    have hZcard : h ≤ Z.card := by
      by_contra hnot
      have hZcard_lt : Z.card < h := Nat.lt_of_not_ge hnot
      have hZsum_le_muCard : Z.sum weights ≤ OrderedKnapsackCover.prefixSum weights t ht Z.card :=
        coverSubset_sum_le_prefixSum_card weights t ht hdescending Z hZsubset
      have hZsum_le_weight : Z.sum weights ≤ weights j :=
        le_trans hZsum_le_muCard
          (le_trans (prefixSum_mono weights t ht (Nat.le_of_lt hZcard_lt)) hmu)
      let X : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i = 1)
      have hXone : ∀ i ∈ X, x i = 1 := by
        intro i hi
        exact (Finset.mem_filter.mp hi).2
      have hXzero : ∀ i ∉ X, x i = 0 := by
        intro i hi
        rcases hxData.1 i with hxi | hxi
        · exact hxi
        · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩))
      have hweightSupport :
          ∑ i, (weights i : ℝ) * x i = ((X.sum weights : ℕ) : ℝ) := by
        calc
          ∑ i, (weights i : ℝ) * x i =
              ∑ i, if i ∈ X then (weights i : ℝ) else 0 := by
                apply Finset.sum_congr rfl
                intro i hi
                by_cases hiX : i ∈ X
                · simp [hiX, hXone i hiX]
                · simp [hiX, hXzero i hiX]
          _ = X.sum (fun i ↦ (weights i : ℝ)) := by
                simp only [X, Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and]
          _ = ((X.sum weights : ℕ) : ℝ) := by rw [Nat.cast_sum]
      have hXcapacity : X.sum weights ≤ capacity := by
        have hreal : ((X.sum weights : ℕ) : ℝ) ≤ capacity := by
          simpa [hweightSupport] using hxData.2
        exact_mod_cast hreal
      have hjX : j ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
      have hselectedSubset :
          insert j (OrderedKnapsackCover.prefix t \ Z) ⊆ X := by
        intro i hi
        rcases Finset.mem_insert.mp hi with hij | hiCover
        · simpa [hij] using hjX
        · have hiC : i ∈ OrderedKnapsackCover.prefix t := (Finset.mem_sdiff.mp hiCover).1
          have hiZ : i ∉ Z := (Finset.mem_sdiff.mp hiCover).2
          rcases hxData.1 i with hxi | hxi
          · exact False.elim (hiZ (Finset.mem_filter.mpr ⟨hiC, hxi⟩))
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
      have hselectedWeight :
          (insert j (OrderedKnapsackCover.prefix t \ Z)).sum weights ≤ X.sum weights :=
        Finset.sum_le_sum_of_subset_of_nonneg hselectedSubset
          (fun _ _ _ ↦ Nat.zero_le _)
      have hjDiff : j ∉ OrderedKnapsackCover.prefix t \ Z := by
        intro hj'
        exact hj (Finset.mem_sdiff.mp hj').1
      have hcoverSplit :
          Z.sum weights + (OrderedKnapsackCover.prefix t \ Z).sum weights =
            (OrderedKnapsackCover.prefix t).sum weights := by
        simpa [add_comm] using Finset.sum_sdiff hZsubset (f := weights)
      have hcoverLe : (OrderedKnapsackCover.prefix t).sum weights ≤ X.sum weights := by
        calc
          (OrderedKnapsackCover.prefix t).sum weights =
              Z.sum weights + (OrderedKnapsackCover.prefix t \ Z).sum weights := hcoverSplit.symm
          _ ≤ weights j + (OrderedKnapsackCover.prefix t \ Z).sum weights :=
            Nat.add_le_add_right hZsum_le_weight _
          _ = (insert j (OrderedKnapsackCover.prefix t \ Z)).sum weights := by
            rw [Finset.sum_insert hjDiff]
          _ ≤ X.sum weights := hselectedWeight
      have hcoverLt : capacity < (OrderedKnapsackCover.prefix t).sum weights :=
        (isKnapsackCover_iff weights capacity (OrderedKnapsackCover.prefix t)).mp hC.toIsKnapsackCover
      omega
    obtain ⟨H, hHZ, hHcard⟩ := Finset.exists_subset_card_eq hZcard
    have hHC : H ⊆ OrderedKnapsackCover.prefix t := Set.Subset.trans hHZ hZsubset
    have hjH : j ∉ H := fun hj' ↦ hj (hHC hj')
    have hHzero : ∀ i ∈ H, x i = 0 := by
      intro i hi
      exact hZzero i (hHZ hi)
    have hHweight : H.sum weights ≤ weights j := by
      have hmuAtCard : OrderedKnapsackCover.prefixSum weights t ht H.card ≤ weights j := by
        simpa [hHcard] using hmu
      exact le_trans
        (coverSubset_sum_le_prefixSum_card weights t ht hdescending H hHC)
        hmuAtCard
    have hy :
        x + cover_indicator H - Pi.single j (1 : ℝ) ∈
          zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) :=
      coverExchange_mem_knapsack
        weights capacity hx hxj H hjH hHzero hHweight
    have hobjective :=
      updatedCoeff_dot_exchange (α := α) hj hxj H hHC hHcard
    -- Apply the old valid lifting to the exchanged point and transport its objective back to `x`.
    rw [hobjective]
    exact is_valid_inequality_iff.mp hαset hy

/-- Increasing an off-cover coefficient only changes the lifted cover
coefficient vector by a singleton at that coordinate. -/
private theorem updatedLiftedCoeff_eq
    {t : ℕ}
    {α : Fin n → ℝ}
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    (σ : ℝ) :
    lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) (Function.update α j σ) =
      lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α +
        Pi.single j (σ - α j) := by
  -- The update is a single-coordinate perturbation.
  funext i
  by_cases hij : i = j
  · subst i
    simp [lifted_cover_inequality_coeff, hj]
  · by_cases hi : i ∈ OrderedKnapsackCover.prefix t
    · simp [lifted_cover_inequality_coeff, hi, hij]
    · simp [lifted_cover_inequality_coeff, hi, hij, Function.update]

/-- If a strictly larger off-cover coefficient is still valid, every point
on the old lifted-cover face has zero in that coordinate. -/
private theorem faceCoordinateZero_of_strict_update
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    {α : Fin n → ℝ}
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    {σ : ℝ}
    (hασ : α j < σ)
    (hvalidσ :
      is_valid_inequality
        (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
        (lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) (Function.update α j σ))
        (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t))) :
    ∀ ⦃x : Fin n → ℝ⦄,
      x ∈ lifted_cover_face (fun i ↦ (weights i : ℝ)) (capacity : ℝ) (OrderedKnapsackCover.prefix t) α →
        x j = 0 := by
  intro x hx
  have hxFace : x ∈ face_set
      (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
      (lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α)
      (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t)) := by
    simpa [lifted_cover_face] using hx
  rcases mem_face_set_iff.mp hxFace with ⟨hxP, hxEq⟩
  have hxUpdated : (lifted_cover_inequality_coeff
      (OrderedKnapsackCover.prefix t) (Function.update α j σ)) ⬝ᵥ x ≤
        cover_inequality_rhs (OrderedKnapsackCover.prefix t) :=
    is_valid_inequality_iff.mp hvalidσ hxP
  have hxNonneg : 0 ≤ x j :=
    (ZeroOneKnapsack.coord_bounds hxP j).1
  have hxUpdatedEq :
      (lifted_cover_inequality_coeff
          (OrderedKnapsackCover.prefix t) (Function.update α j σ)) ⬝ᵥ x =
        lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α ⬝ᵥ x +
          (σ - α j) * x j := by
    -- Expand the singleton perturbation and evaluate its dot product.
    rw [updatedLiftedCoeff_eq (t := t) (α := α) (j := j) hj σ, add_dotProduct]
    simp [dotProduct, Pi.single_apply]
  have hdiffPos : 0 < σ - α j := sub_pos.mpr hασ
  rw [hxUpdatedEq, hxEq] at hxUpdated
  rcases lt_or_eq_of_le hxNonneg with hxPos | hxZero
  · -- A positive `x_j` would make the stricter valid inequality exceed the old face value.
    have hprodPos : 0 < (σ - α j) * x j := mul_pos hdiffPos hxPos
    linarith
  · exact hxZero.symm

/-- Once the stricter updated inequality is valid, the old lifted-cover
face sits inside the updated face. -/
private theorem faceSubset_of_strict_update
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    {α : Fin n → ℝ}
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    {σ : ℝ}
    (hασ : α j < σ)
    (hvalidσ :
      is_valid_inequality
        (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
        (lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) (Function.update α j σ))
        (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t))) :
    lifted_cover_face (fun i ↦ (weights i : ℝ)) (capacity : ℝ) (OrderedKnapsackCover.prefix t) α ⊆
      lifted_cover_face
        (fun i ↦ (weights i : ℝ))
        (capacity : ℝ)
        (OrderedKnapsackCover.prefix t)
        (Function.update α j σ) := by
  intro x hx
  have hxFace : x ∈ face_set
      (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
      (lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α)
      (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t)) := by
    simpa [lifted_cover_face] using hx
  rcases mem_face_set_iff.mp hxFace with ⟨hxP, hxEq⟩
  have hxj0 :
      x j = 0 :=
    faceCoordinateZero_of_strict_update
      weights capacity t hj hασ hvalidσ hx
  have hxUpdatedEq :
      (lifted_cover_inequality_coeff
          (OrderedKnapsackCover.prefix t) (Function.update α j σ)) ⬝ᵥ x =
        lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α ⬝ᵥ x +
          (σ - α j) * x j := by
    -- The singleton perturbation vanishes because `x_j = 0` on the old face.
    rw [updatedLiftedCoeff_eq (t := t) (α := α) (j := j) hj σ, add_dotProduct]
    simp [dotProduct, Pi.single_apply]
  -- Reuse the old face equality after deleting the zero pivot contribution.
  refine (mem_face_set_iff.mpr ?_)
  refine ⟨hxP, ?_⟩
  rw [hxUpdatedEq, hxEq, hxj0]
  ring

/-- A valid single-coordinate
update of a facet lifting cannot exceed the facet's coefficient at that off-cover coordinate. -/
private theorem validUpdate_le_facetCoefficient
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (hweights_le : ∀ i, weights i ≤ capacity)
    (hC : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix t))
    {α : Fin n → ℝ}
    (hαfacet :
      α ∈ facet_defining_liftings_of_minimal_cover_inequality weights capacity
        (OrderedKnapsackCover.prefix t))
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    {σ : ℝ}
    (hvalidσ :
      is_valid_inequality
        (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
        (lifted_cover_inequality_coeff
          (OrderedKnapsackCover.prefix t) (Function.update α j σ))
        (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t))) :
    σ ≤ α j := by
  by_contra hnot
  have hstrict : α j < σ := lt_of_not_ge hnot
  let P := zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ)
  let c := lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α
  let F := lifted_cover_face
    (fun i ↦ (weights i : ℝ)) (capacity : ℝ) (OrderedKnapsackCover.prefix t) α
  have hfacet : IsFacetOf P F := by
    simpa [P, F] using
      mem_facet_defining_liftings_of_cover_inequality_iff.mp
        (mem_facet_defining_liftings_of_minimal_cover_inequality_iff.mp hαfacet).2
  rcases (isFacetOf_iff.mp hfacet) with ⟨hFnonempty, -, hFcodim⟩
  obtain ⟨x₀, hx₀⟩ := hFnonempty
  have hzeroOn : ∀ {x : Fin n → ℝ}, x ∈ F → x j = 0 := by
    intro x hx
    have hxFace :
        x ∈ lifted_cover_face
          (fun i ↦ (weights i : ℝ)) (capacity : ℝ) (OrderedKnapsackCover.prefix t) α := by
      simpa [F] using hx
    exact faceCoordinateZero_of_strict_update
      weights capacity t hj hstrict hvalidσ hxFace
  have hfaceHyperplane :
      F ⊆ {x | Pi.single j (1 : ℝ) ⬝ᵥ x = 0} := by
    intro x hx
    simpa [dotProduct, Pi.single_apply] using hzeroOn hx
  have hspanZero :
      (affineSpan ℝ F : Set (Fin n → ℝ)) ⊆
        {x | Pi.single j (1 : ℝ) ⬝ᵥ x = 0} :=
    affineSpan_subset_hyperplane_of_subset (c := Pi.single j (1 : ℝ)) hfaceHyperplane
  have hx₀span : x₀ ∈ affineSpan ℝ F := subset_affineSpan ℝ F hx₀
  have hdirectionCoord :
      (affineSpan ℝ F).direction ≤
        LinearMap.ker (dotProductStrongDual (Pi.single j (1 : ℝ))).toLinearMap := by
    intro v hv
    rw [LinearMap.mem_ker]
    rw [AffineSubspace.mem_direction_iff_eq_vsub_right hx₀span] at hv
    rcases hv with ⟨x, hxspan, rfl⟩
    have hxjZero : x j = 0 := by
      simpa [dotProduct, Pi.single_apply] using hspanZero hxspan
    simp [dotProductStrongDual_apply, dotProduct, Pi.single_apply, vsub_eq_sub,
      hxjZero, hzeroOn hx₀]
  have hsurjective :
      Function.Surjective
        (dotProductStrongDual (Pi.single j (1 : ℝ))).toLinearMap := by
    intro y
    refine ⟨y • Pi.single j (1 : ℝ), ?_⟩
    simp [dotProductStrongDual_apply, dotProduct, Pi.single_apply]
  have hrange :
      LinearMap.range (dotProductStrongDual (Pi.single j (1 : ℝ))).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurjective
  have hrangeFinrank :
      Module.finrank ℝ
          (LinearMap.range (dotProductStrongDual (Pi.single j (1 : ℝ))).toLinearMap) = 1 := by
    rw [hrange, finrank_top]
    simp
  have hkernelFinrank :
      Module.finrank ℝ
          (LinearMap.ker (dotProductStrongDual (Pi.single j (1 : ℝ))).toLinearMap) + 1 = n := by
    have hrankNull :=
      LinearMap.finrank_range_add_finrank_ker
        (dotProductStrongDual (Pi.single j (1 : ℝ))).toLinearMap
    rw [hrangeFinrank] at hrankNull
    simpa [Module.finrank_fintype_fun_eq_card, add_comm] using hrankNull
  have hoverweight :
      zero_one_knapsack_overweight_indices
          (fun i ↦ (weights i : ℝ)) (capacity : ℝ) = ∅ := by
    ext i
    simp [zero_one_knapsack_overweight_indices, hweights_le i]
  have hPdim : Module.finrank ℝ (affineSpan ℝ P).direction = n := by
    have hweightsNonnegative : ∀ i, 0 ≤ (weights i : ℝ) := by
      intro i
      positivity
    have hcapacityNonnegative : (0 : ℝ) ≤ capacity := by positivity
    simpa [P, hoverweight] using
      zero_one_knapsack_polytope_finrank_direction_affineSpan
        (fun i ↦ (weights i : ℝ))
        (capacity : ℝ)
        hweightsNonnegative
        hcapacityNonnegative
  have hFdim : Module.finrank ℝ (affineSpan ℝ F).direction + 1 = n := by
    simpa [hPdim] using hFcodim
  have hdirectionEq :
      (affineSpan ℝ F).direction =
        LinearMap.ker (dotProductStrongDual (Pi.single j (1 : ℝ))).toLinearMap := by
    apply Submodule.eq_of_le_of_finrank_eq hdirectionCoord
    omega
  have hspanCoeff :
      (affineSpan ℝ F : Set (Fin n → ℝ)) ⊆
        {x | c ⬝ᵥ x = cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t)} := by
    apply affineSpan_subset_hyperplane_of_subset
    intro x hx
    have hxFace : x ∈ face_set P c
        (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t)) := by
      simpa [F, lifted_cover_face, c] using hx
    exact (mem_face_set_iff.mp hxFace).2
  have hdirectionCoeff :
      (affineSpan ℝ F).direction ≤
        LinearMap.ker (dotProductStrongDual c).toLinearMap := by
    intro v hv
    rw [LinearMap.mem_ker]
    rw [AffineSubspace.mem_direction_iff_eq_vsub_right hx₀span] at hv
    rcases hv with ⟨x, hxspan, rfl⟩
    have hxEq := hspanCoeff hxspan
    have hx₀Eq := hspanCoeff hx₀span
    change c ⬝ᵥ x = cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t) at hxEq
    change c ⬝ᵥ x₀ = cover_inequality_rhs (OrderedKnapsackCover.prefix (n := n) t) at hx₀Eq
    simp [dotProductStrongDual_apply, vsub_eq_sub, hxEq, hx₀Eq]
  have hcoverCard : 2 ≤ (OrderedKnapsackCover.prefix (n := n) t).card :=
    cover_card_ge_two weights capacity hweights_le _ hC.toIsKnapsackCover
  have hcoverCardPos : 0 < (OrderedKnapsackCover.prefix (n := n) t).card := by omega
  obtain ⟨i, hi⟩ : (OrderedKnapsackCover.prefix (n := n) t).Nonempty := by
    exact Finset.card_pos.mp hcoverCardPos
  have hbasisCoordKer :
      Pi.single i (1 : ℝ) ∈
        LinearMap.ker (dotProductStrongDual (Pi.single j (1 : ℝ))).toLinearMap := by
    rw [LinearMap.mem_ker]
    have hij : i ≠ j := by
      intro hij
      subst i
      exact hj hi
    simp [dotProductStrongDual_apply, dotProduct, Pi.single_apply, hij]
  have hbasisDirection : Pi.single i (1 : ℝ) ∈ (affineSpan ℝ F).direction := by
    rw [hdirectionEq]
    exact hbasisCoordKer
  have hbasisCoeffKer :
      Pi.single i (1 : ℝ) ∈ LinearMap.ker (dotProductStrongDual c).toLinearMap :=
    hdirectionCoeff hbasisDirection
  have hciZero : c i = 0 := by
    have hzero := LinearMap.mem_ker.mp hbasisCoeffKer
    simpa [dotProductStrongDual_apply, dotProduct, Pi.single_apply] using hzero
  have hciOne : c i = 1 := by
    simp [c, hi]
  -- A cover coordinate cannot simultaneously have coefficient zero and coefficient one.
  linarith

/-- A coefficient vector already
normalized to one on its cover is fixed by `lifted_cover_inequality_coeff`. -/
private theorem liftedCoeff_eq_self_of_cover
    (C : Finset (Fin n))
    (α : Fin n → ℝ)
    (hα : ∀ i ∈ C, α i = 1) :
    lifted_cover_inequality_coeff C α = α := by
  -- Split on cover membership, where normalization is either the hypothesis or definitional.
  funext i
  by_cases hi : i ∈ C
  · simp [lifted_cover_inequality_coeff, hi, hα i hi]
  · simp [lifted_cover_inequality_coeff, hi]

/-- A facet lifting on a prefix
knapsack problem extends by the greatest valid last-coordinate coefficient to a facet lifting after one
new coordinate is appended. -/
private theorem existsSuccessorFacetLifting
    {m t : ℕ}
    (weights : Fin (m + 1) → ℕ)
    (capacity : ℕ)
    (ht : t ≤ m)
    (htwo : 2 ≤ t)
    (hweights_le : ∀ i, weights i ≤ capacity)
    {α : Fin m → ℝ}
    (hα :
      α ∈ facet_defining_liftings_of_minimal_cover_inequality
        (fun i : Fin m ↦ weights i.castSucc) capacity (OrderedKnapsackCover.prefix t)) :
    ∃ γ : ℝ,
      Fin.snoc α γ ∈ facet_defining_liftings_of_minimal_cover_inequality
        weights capacity (OrderedKnapsackCover.prefix t) ∧
      IsGreatest
        (valid_last_coordinate_lifting_coefficients
          (zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ)) α
          (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m + 1) t)))
        γ := by
  let S := zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ)
  let P := convexHull ℝ S
  have hP_eq : zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ) = P :=
    zero_one_knapsack_polytope_eq_convexHull _ _
  let oldP :=
    zero_one_knapsack_polytope
      (fun i : Fin m ↦ (weights i.castSucc : ℝ)) (capacity : ℝ)
  let β := cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m + 1) t)
  let coeff := last_coordinate_lifting_coefficient S α β
  let oldFace : Set (Fin m → ℝ) := face_set oldP α β
  let zeroSliceFace : Set (Fin (m + 1) → ℝ) :=
    face_set (P ∩ last_coordinate_eq_set m 0) (Fin.snoc α 0) β
  let liftedFace : Set (Fin (m + 1) → ℝ) := face_set P (Fin.snoc α coeff) β
  have hαvalid := (mem_facet_defining_liftings_of_minimal_cover_inequality_iff.mp hα).1
  have hαcover : ∀ i ∈ OrderedKnapsackCover.prefix t, α i = 1 :=
    (mem_valid_liftings_of_minimal_cover_inequality_iff.mp hαvalid).1
  have hαnorm : lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) α = α :=
    liftedCoeff_eq_self_of_cover _ _ hαcover
  have hbetaEq :
      cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m) t) = β := by
    -- Consecutive stages have the same `t` cover coordinates.
    simp [β, cover_inequality_rhs_eq,
      OrderedKnapsackCover.card_prefix (n := m) t ht,
      OrderedKnapsackCover.card_prefix (n := m + 1) t (Nat.le_trans ht (Nat.le_succ m))]
  have hfacetOldRaw :=
    (mem_facet_defining_liftings_of_cover_inequality_iff.mp
      (mem_facet_defining_liftings_of_minimal_cover_inequality_iff.mp hα).2)
  rw [lifted_cover_face, hαnorm] at hfacetOldRaw
  have hfacetOld : IsFacetOf oldP oldFace := by
    simpa [oldP, oldFace, hbetaEq] using hfacetOldRaw
  rcases isFacetOf_iff.mp hfacetOld with ⟨holdNonempty, -, holdCodim⟩
  have holdOverweight :
      zero_one_knapsack_overweight_indices
          (fun i : Fin m ↦ (weights i.castSucc : ℝ)) (capacity : ℝ) = ∅ := by
    ext i
    simp [zero_one_knapsack_overweight_indices, hweights_le i.castSucc]
  have holdDim : Module.finrank ℝ (affineSpan ℝ oldP).direction = m := by
    have hnonnegative : ∀ i : Fin m, 0 ≤ (weights i.castSucc : ℝ) := by
      intro i
      positivity
    have hcapacityNonnegative : (0 : ℝ) ≤ capacity := by positivity
    simpa [oldP, holdOverweight] using
      zero_one_knapsack_polytope_finrank_direction_affineSpan
        (fun i : Fin m ↦ (weights i.castSucc : ℝ))
        (capacity : ℝ) hnonnegative hcapacityNonnegative
  have holdFaceDim : Module.finrank ℝ (affineSpan ℝ oldFace).direction + 1 = m := by
    rw [holdCodim, holdDim]
  have hzeroSliceNonempty : zeroSliceFace.Nonempty := by
    rcases holdNonempty with ⟨y, hy⟩
    refine ⟨Fin.snoc y 0, ?_⟩
    simpa [zeroSliceFace, P, S, oldFace, oldP, zero_one_knapsack_polytope_eq_convexHull] using
      snocZero_mem_zeroSliceFace weights capacity α β hy
  have holdDimLeZeroSliceDim :
      Module.finrank ℝ (affineSpan ℝ oldFace).direction ≤
        Module.finrank ℝ (affineSpan ℝ zeroSliceFace).direction := by
    unfold zeroSliceFace
    rw [← hP_eq]
    exact oldFace_finrank_le_zeroSliceFace weights capacity α β
  have hvalidPrevPoly :=
    (mem_valid_liftings_of_minimal_cover_inequality_iff.mp hαvalid).2
  have hvalidPrevSet :
      is_valid_inequality
        (zero_one_knapsack_set
          (fun i : Fin m ↦ (weights i.castSucc : ℝ)) (capacity : ℝ)) α β := by
    rw [zero_one_knapsack_polytope_eq_convexHull] at hvalidPrevPoly
    simpa [hbetaEq] using is_valid_inequality_convexHull_iff.mp hvalidPrevPoly
  have hvalidZero :
      is_valid_inequality (S ∩ last_coordinate_eq_set m 0) (Fin.snoc α 0) β := by
    exact lastCoordinateZeroSliceValid weights capacity α β hvalidPrevSet
  have hSBinary :
      S ⊆ zero_one_points (Nat.le_refl (m + 1)) (Set.univ : Set (Fin (m + 1) → ℝ)) := by
    simpa [S] using zeroOneKnapsackSet_subset_zeroOnePointsUniv weights capacity
  have hlastSingletonValue :
      (Pi.single (Fin.last m) (1 : ℝ) : Fin (m + 1) → ℝ) (Fin.last m) = 1 := by
    simp
  have honeSliceNonempty : Set.Nonempty (S ∩ last_coordinate_eq_set m 1) := by
    refine ⟨Pi.single (Fin.last m) (1 : ℝ), ?_⟩
    refine ⟨?_, mem_last_coordinate_eq_set_iff.mpr hlastSingletonValue⟩
    simpa [S] using lastSingletonFeasible weights capacity hweights_le
  have hvalidSet : is_valid_inequality S (Fin.snoc α coeff) β := by
    exact binary_last_coordinate_lifting_is_valid S α β hSBinary hvalidZero honeSliceNonempty
  let d := Module.finrank ℝ (affineSpan ℝ zeroSliceFace).direction
  have hzeroSliceDim :
      Module.finrank ℝ
          (affineSpan ℝ
            (face_set (convexHull ℝ S ∩ last_coordinate_eq_set m 0)
              (Fin.snoc α 0) β)).direction = d := by
    rfl
  have hzeroSliceNonemptyForStep :
      Set.Nonempty
        (face_set (convexHull ℝ S ∩ last_coordinate_eq_set m 0)
          (Fin.snoc α 0) β) := by
    simpa [zeroSliceFace, P] using hzeroSliceNonempty
  have hdimensionStep :=
    binary_last_coordinate_lifting_face_dimension_lower_bound
      S α β d hSBinary hvalidZero honeSliceNonempty
      hzeroSliceNonemptyForStep hzeroSliceDim
  have hliftedExposed : IsExposed ℝ P liftedFace := by
    simpa [P, liftedFace, coeff] using hdimensionStep.1
  have hliftedDimLower : m ≤ Module.finrank ℝ (affineSpan ℝ liftedFace).direction := by
    -- The old facet contributes `m - 1` directions, and lifting adds one more.
    have hstepDim :
        d + 1 ≤ Module.finrank ℝ (affineSpan ℝ liftedFace).direction := by
      simpa [P, liftedFace, coeff] using hdimensionStep.2
    dsimp [d] at hstepDim
    omega
  have htPositive : 0 < t := by omega
  have hmPositive : 0 < m := lt_of_lt_of_le htPositive ht
  have hliftedNonempty : liftedFace.Nonempty := by
    by_contra hnot
    have hempty : liftedFace = ∅ := Set.not_nonempty_iff_eq_empty.mp hnot
    rw [hempty, AffineSubspace.span_empty, AffineSubspace.direction_bot,
      finrank_bot] at hliftedDimLower
    omega
  have hnextCover :
      ∀ i ∈ OrderedKnapsackCover.prefix t, (Fin.snoc α coeff : Fin (m + 1) → ℝ) i = 1 := by
    intro i hi
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · have hklt : k < t := by
        simpa using OrderedKnapsackCover.mem_prefix_iff.mp hi
      simpa using hαcover k (OrderedKnapsackCover.mem_prefix_iff.mpr hklt)
    · exact False.elim (Nat.not_lt_of_ge ht (OrderedKnapsackCover.mem_prefix_iff.mp hi))
  have hnextNorm :
      lifted_cover_inequality_coeff (OrderedKnapsackCover.prefix t) (Fin.snoc α coeff) =
        Fin.snoc α coeff :=
    liftedCoeff_eq_self_of_cover _ _ hnextCover
  have hzeroMem : (0 : Fin (m + 1)) ∈ OrderedKnapsackCover.prefix t := by
    exact OrderedKnapsackCover.mem_prefix_iff.mpr htPositive
  have hzeroCoeff :
      (Fin.snoc α coeff : Fin (m + 1) → ℝ) (0 : Fin (m + 1)) = 1 :=
    hnextCover 0 hzeroMem
  have hliftedDimUpper :
      Module.finrank ℝ (affineSpan ℝ liftedFace).direction + 1 ≤ m + 1 := by
    simpa [liftedFace, P] using
      faceSet_finrank_add_one_le 0 hzeroCoeff hliftedNonempty
  have hliftedDim : Module.finrank ℝ (affineSpan ℝ liftedFace).direction = m := by
    omega
  have hcurrentOverweight :
      zero_one_knapsack_overweight_indices
          (fun i ↦ (weights i : ℝ)) (capacity : ℝ) = ∅ := by
    ext i
    simp [zero_one_knapsack_overweight_indices, hweights_le i]
  have hpolytopeDim : Module.finrank ℝ (affineSpan ℝ P).direction = m + 1 := by
    have hnonnegative : ∀ i, 0 ≤ (weights i : ℝ) := by
      intro i
      positivity
    have hcapacityNonnegative : (0 : ℝ) ≤ capacity := by positivity
    rw [← hP_eq]
    simpa only [hcurrentOverweight, Finset.card_empty, Nat.sub_zero] using
      zero_one_knapsack_polytope_finrank_direction_affineSpan
        (fun i ↦ (weights i : ℝ)) (capacity : ℝ) hnonnegative hcapacityNonnegative
  have hliftedCodim :
      Module.finrank ℝ (affineSpan ℝ liftedFace).direction + 1 =
        Module.finrank ℝ (affineSpan ℝ P).direction := by
    rw [hliftedDim, hpolytopeDim]
  have hvalidPoly :
      is_valid_inequality
        (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
        (Fin.snoc α coeff) β := by
    rw [zero_one_knapsack_polytope_eq_convexHull]
    exact is_valid_inequality_convexHull_iff.mpr hvalidSet
  refine ⟨coeff, ?_, ?_⟩
  · rw [mem_facet_defining_liftings_of_minimal_cover_inequality_iff]
    constructor
    · exact (mem_valid_liftings_of_minimal_cover_inequality_iff.mpr ⟨hnextCover, hvalidPoly⟩)
    · rw [mem_facet_defining_liftings_of_cover_inequality_iff, lifted_cover_face, hnextNorm]
      simpa [P, S, liftedFace, β, zero_one_knapsack_polytope_eq_convexHull] using
        (isFacetOf_iff.mpr ⟨hliftedNonempty, hliftedExposed, hliftedCodim⟩)
  · simpa [S, β, coeff] using
      binary_last_coordinate_lifting_maximal S α β hSBinary hvalidZero honeSliceNonempty

/-- Iterating maximal
last-coordinate lifts extends a prefix facet while preserving every coefficient already present. -/
private theorem existsFacetLiftingExtension
    (m r t : ℕ)
    (ht : t ≤ m)
    (htwo : 2 ≤ t)
    (weights : Fin (m + r) → ℕ)
    (capacity : ℕ)
    (hweights_le : ∀ i, weights i ≤ capacity)
    (α : Fin m → ℝ)
    (hα :
      α ∈ facet_defining_liftings_of_minimal_cover_inequality
        (fun i : Fin m ↦ weights (i.castLE (Nat.le_add_right m r)))
        capacity (OrderedKnapsackCover.prefix t)) :
    ∃ extendedCoeff : Fin (m + r) → ℝ,
      extendedCoeff ∈ facet_defining_liftings_of_minimal_cover_inequality
        weights capacity (OrderedKnapsackCover.prefix t) ∧
      ∀ i : Fin m, extendedCoeff (i.castLE (Nat.le_add_right m r)) = α i := by
  induction r with
  | zero =>
      -- With no new coordinates, the given facet and its coefficients are unchanged.
      refine ⟨α, ?_, ?_⟩
      · simpa using hα
      · intro i
        rfl
  | succ r ih =>
      let previousWeights : Fin (m + r) → ℕ := fun i ↦ weights i.castSucc
      have hpreviousWeights_le : ∀ i, previousWeights i ≤ capacity := by
        intro i
        exact hweights_le i.castSucc
      have hαPrevious :
          α ∈ facet_defining_liftings_of_minimal_cover_inequality
            (fun i : Fin m ↦ previousWeights (i.castLE (Nat.le_add_right m r)))
            capacity
            (OrderedKnapsackCover.prefix t) := by
        simpa [previousWeights] using hα
      obtain ⟨αPrevious, hfacetPrevious, hpreservedPrevious⟩ :=
        ih previousWeights hpreviousWeights_le hαPrevious
      obtain ⟨γ, hfacetCurrent, -⟩ :=
        existsSuccessorFacetLifting
          weights capacity (Nat.le_trans ht (Nat.le_add_right m r)) htwo hweights_le hfacetPrevious
      refine ⟨Fin.snoc αPrevious γ, hfacetCurrent, ?_⟩
      intro i
      -- `Fin.snoc` agrees with the previous vector on every inherited prefix coordinate.
      have hindex :
          i.castLE (Nat.le_add_right m (Nat.succ r)) =
            (i.castLE (Nat.le_add_right m r)).castSucc := by
        exact Fin.ext rfl
      have hsnoc :
          (Fin.snoc αPrevious γ : Fin ((m + r) + 1) → ℝ)
              ((i.castLE (Nat.le_add_right m r)).castSucc) =
            αPrevious (i.castLE (Nat.le_add_right m r)) := by
        rw [Fin.snoc_castSucc]
      calc
        (Fin.snoc αPrevious γ : Fin (m + Nat.succ r) → ℝ)
              (i.castLE (Nat.le_add_right m (Nat.succ r))) =
            (Fin.snoc αPrevious γ : Fin ((m + r) + 1) → ℝ)
              ((i.castLE (Nat.le_add_right m r)).castSucc) :=
          congrArg (Fin.snoc αPrevious γ) hindex
        _ = αPrevious (i.castLE (Nat.le_add_right m r)) := hsnoc
        _ = α i := hpreservedPrevious i

/-- Restricting a prefix minimal
cover across any finite suffix preserves its minimal-cover property. -/
private theorem minimalCover_castLE
    (m r t : ℕ)
    (ht : t ≤ m)
    (weights : Fin (m + r) → ℕ)
    (capacity : ℕ)
    (hC : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix t)) :
    IsMinimalKnapsackCover
      (fun i : Fin m ↦ weights (i.castLE (Nat.le_add_right m r)))
      capacity
      (OrderedKnapsackCover.prefix t) := by
  induction r with
  | zero =>
      -- Restriction across an empty suffix is the original minimal cover.
      simpa using hC
  | succ r ih =>
      let previousWeights : Fin (m + r) → ℕ := fun i ↦ weights i.castSucc
      have hpreviousCover :
          IsMinimalKnapsackCover
            previousWeights capacity (OrderedKnapsackCover.prefix t) :=
        minimalCover_castSucc
          capacity (Nat.le_trans ht (Nat.le_add_right m r)) weights hC
      have hrestricted := ih previousWeights hpreviousCover
      -- Composing the last-coordinate deletion with the prefix embedding is `Fin.castLE`.
      simpa [previousWeights] using hrestricted

/-- On binary coordinates, the
sum over a finite set is its cardinality minus the number of zero coordinates. -/
private theorem sum_binary_eq_card_sub_zeros
    (C : Finset (Fin n))
    (x : Fin n → ℝ)
    (hbinary : ∀ i ∈ C, x i = 0 ∨ x i = 1) :
    C.sum x =
      ((C.card - (C.filter (fun i ↦ x i = 0)).card : ℕ) : ℝ) := by
  classical
  let Z := C.filter fun i ↦ x i = 0
  have hsumIndicator :
      C.sum x = C.sum (fun i ↦ if i ∈ Z then (0 : ℝ) else 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hiZ : i ∈ Z
    · have hxi : x i = 0 := (Finset.mem_filter.mp hiZ).2
      simp [hiZ, hxi]
    · have hxi : x i = 1 := by
        rcases hbinary i hi with hzero | hone
        · exact False.elim (hiZ (Finset.mem_filter.mpr ⟨hi, hzero⟩))
        · exact hone
      simp [hiZ, hxi]
  have hfilter : C.filter (fun i ↦ i ∉ Z) = C \ Z := by
    ext i
    simp
  have hZsubset : Z ⊆ C := by
    intro i hi
    exact (Finset.mem_filter.mp hi).1
  rw [hsumIndicator]
  calc
    C.sum (fun i ↦ if i ∈ Z then (0 : ℝ) else 1) =
        C.sum (fun i ↦ if i ∉ Z then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hiZ : i ∈ Z
      · simp [hiZ]
      · simp [hiZ]
    _ =
        ((C.filter (fun i ↦ i ∉ Z)).card : ℝ) := by
      simpa using (Finset.sum_boole (R := ℝ) (fun i ↦ i ∉ Z) C)
    _ = ((C \ Z).card : ℝ) := by rw [hfilter]
    _ = ((C.card - Z.card : ℕ) : ℝ) := by rw [Finset.card_sdiff_of_subset hZsubset]
    _ = ((C.card - (C.filter (fun i ↦ x i = 0)).card : ℕ) : ℝ) := by rfl

/-- For a binary knapsack with positive weights bounded by capacity, let the first `t` items
form a minimal cover with descending weights. If an off-cover item `j` satisfies
`μ_h ≤ a_j ≤ μ_{h+1} - λ` for `h < t`, every facet-defining lifting of the cover inequality
has coefficient `α j = h`. The cover coefficients are one and the right-hand side is `|C| - 1`. -/
theorem coeff_eq_of_inExactInterval
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n)
    (hweights_pos : ∀ j, 0 < weights j)
    (hweights_le : ∀ j, weights j ≤ capacity)
    (hC : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix t))
    (hordered : OrderedKnapsackCover.HasDescendingWeights weights ht)
    {α : Fin n → ℝ}
    (hαfacet :
      α ∈ facet_defining_liftings_of_minimal_cover_inequality weights capacity
        (OrderedKnapsackCover.prefix t))
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    {h : ℕ}
    (hh : h < t)
    (hinterval : InExactInterval weights capacity t ht j h) :
    α j = h :=
  by
  have hαvalid :
      α ∈ valid_liftings_of_minimal_cover_inequality weights capacity (OrderedKnapsackCover.prefix t) :=
    (mem_facet_defining_liftings_of_minimal_cover_inequality_iff.mp hαfacet).1
  have hupper : α j ≤ h := by
    -- The exact interval already supplies the validity upper bound.
    exact coeff_le_of_inExactInterval weights capacity t ht hC hαvalid hj hh hinterval
  have hlower : (h : ℝ) ≤ α j := by
    -- Exchange validity and facet maximality force coefficient `h` below `α j`.
    apply validUpdate_le_facetCoefficient weights capacity t hweights_le hC hαfacet hj
    exact
      validCoefficientUpdateOfMuLeWeight
        weights capacity t ht hC hordered hαvalid hj hinterval.1
  -- The matching bounds determine the coefficient exactly.
  by_cases hjpos : 0 < weights j
  · exact le_antisymm hupper hlower
  · exact False.elim (hjpos (hweights_pos j))

/-- For a binary knapsack with positive weights bounded by capacity and a minimal prefix
cover with descending weights, every facet-defining lifting has `h ≤ α j ≤ h + 1` when
`j` is outside the cover, `h < t`, and `μ_{h+1} - λ < a_j < μ_{h+1}`. -/
theorem coeff_bounds_of_inBoundaryInterval
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n)
    (hweights_pos : ∀ j, 0 < weights j)
    (hweights_le : ∀ j, weights j ≤ capacity)
    (hC : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix t))
    (hordered : OrderedKnapsackCover.HasDescendingWeights weights ht)
    {α : Fin n → ℝ}
    (hαfacet :
      α ∈ facet_defining_liftings_of_minimal_cover_inequality weights capacity
        (OrderedKnapsackCover.prefix t))
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    {h : ℕ}
    (hh : h < t)
    (hinterval : InBoundaryInterval weights capacity t ht j h) :
    (h : ℝ) ≤ α j ∧ α j ≤ h + 1 :=
  by
  have hαvalid :
      α ∈ valid_liftings_of_minimal_cover_inequality weights capacity (OrderedKnapsackCover.prefix t) :=
    (mem_facet_defining_liftings_of_minimal_cover_inequality_iff.mp hαfacet).1
  have hupper : α j ≤ h + 1 := by
    -- The shifted suffix witness gives the validity upper bound on the boundary interval.
    exact
      coeff_le_succ_of_inBoundaryInterval
        weights capacity t ht hweights_le hC hαvalid hj hh hinterval
  have hlam_le :
      OrderedKnapsackCover.excess weights capacity t ht ≤
        OrderedKnapsackCover.prefixWeights weights ht ⟨h, hh⟩ := by
    -- Minimality bounds the cover excess by every cover weight, in particular the next summand.
    exact OrderedKnapsackCover.excess_le_prefixWeight weights capacity t ht hC ⟨h, hh⟩
  have hmu_le_lower :
      OrderedKnapsackCover.prefixSum weights t ht h ≤
        OrderedKnapsackCover.prefixSum weights t ht (h + 1) -
          OrderedKnapsackCover.excess weights capacity t ht := by
    -- Expand `μ_(h+1)` and cancel the excess using the preceding minimal-cover bound.
    rw [OrderedKnapsackCover.prefixSum_succ_of_lt weights t ht h hh]
    omega
  have hmu_le_weight : OrderedKnapsackCover.prefixSum weights t ht h ≤ weights j := by
    -- The open lower boundary places the item strictly above this admissible prefix sum.
    exact le_trans hmu_le_lower (Nat.le_of_lt hinterval.1)
  have hlower : (h : ℝ) ≤ α j := by
    -- Reuse the exchange validity and facet-maximality bridge from part (1).
    apply validUpdate_le_facetCoefficient weights capacity t hweights_le hC hαfacet hj
    exact
      validCoefficientUpdateOfMuLeWeight
        weights capacity t ht hC hordered hαvalid hj hmu_le_weight
  -- The two independent witness bounds give the claimed closed interval.
  by_cases hjpos : 0 < weights j
  · exact ⟨hlower, hupper⟩
  · exact False.elim (hjpos (hweights_pos j))

/-- When the prefix cover is the
whole coordinate set, its normalized cover coefficient cuts out a facet of the knapsack polytope. -/
private theorem univCoverFacetLifting
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (hweights_le : ∀ i, weights i ≤ capacity)
    (hC : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix n)) :
    (fun _ : Fin n ↦ (1 : ℝ)) ∈
      facet_defining_liftings_of_minimal_cover_inequality
        weights capacity (OrderedKnapsackCover.prefix n) := by
  have hnTwo : 2 ≤ n := by
    simpa [OrderedKnapsackCover.card_prefix (n := n) n (Nat.le_refl n)] using
      cover_card_ge_two weights capacity hweights_le _ hC.toIsKnapsackCover
  have hnPositive : 0 < n := by omega
  rcases Nat.exists_eq_succ_of_ne_zero hnPositive.ne' with ⟨m, rfl⟩
  let C := OrderedKnapsackCover.prefix (n := m + 1) (m + 1)
  let coeff : Fin (m + 1) → ℝ := cover_indicator C
  let P := zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ)
  let F := face_set P coeff (cover_inequality_rhs C)
  have hCUniv : C = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    exact OrderedKnapsackCover.mem_prefix_iff.mpr i.isLt
  have honesEq : (fun _ : Fin (m + 1) ↦ (1 : ℝ)) = coeff := by
    funext i
    simp [coeff, C, hCUniv, cover_indicator]
  have hvalidHull : is_valid_inequality P coeff (cover_inequality_rhs C) := by
    simpa [P, coeff, C] using
      coverInequality_validOnKnapsackPolytope
        weights capacity (OrderedKnapsackCover.prefix (m + 1)) hC.toIsKnapsackCover
  have hpMem : ∀ i : Fin (m + 1), omitPoint C i ∈ F := by
    intro i
    have hi : i ∈ C := by simp [hCUniv]
    rw [mem_face_set_iff]
    constructor
    · simpa only [P, zero_one_knapsack_polytope_eq_convexHull] using
        subset_convexHull ℝ
          (zero_one_knapsack_set (fun k ↦ (weights k : ℝ)) (capacity : ℝ))
          (omitPoint_mem_zeroOneKnapsackSet weights capacity C hC hi)
    · simpa [coeff, coverIndicator_dot_eq_sum] using omitPoint_coverSum_eq_rhs C hi
  let p : Fin (m + 1) → Fin (m + 1) → ℝ := fun i ↦ omitPoint C i
  have hpAffine : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_linearIndependent_tail_sub p, Fintype.linearIndependent_iff]
    intro g hg i
    have hcoord := congrArg (fun x : Fin (m + 1) → ℝ ↦ x i.succ) hg
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, omitPoint, Finset.mem_erase,
      ne_eq, Fin.succ_inj, OrderedKnapsackCover.mem_prefix_iff, Fin.val_succ, Order.lt_add_one_iff,
      Order.add_one_le_iff, Fin.is_lt, and_true, ite_not, Fin.succ_ne_zero, not_false_eq_true,
      and_self, ↓reduceIte, smul_eq_mul, Pi.zero_apply, p, C] at hcoord
    rw [Fintype.sum_eq_single i] at hcoord
    · simpa using hcoord
    · intro j hji
      simp [Ne.symm hji]
  have hFNonempty : F.Nonempty := ⟨p 0, hpMem 0⟩
  have hFExposed : IsExposed ℝ P F := by
    simpa [F, P] using isExposed_face_set_of_valid_inequality hvalidHull
  have hdimLower : m ≤ Module.finrank ℝ (affineSpan ℝ F).direction := by
    let u : Fin m → Fin (m + 1) → ℝ := fun i ↦ p i.succ - p 0
    have huDirection : ∀ i : Fin m, u i ∈ (affineSpan ℝ F).direction := by
      intro i
      exact
        AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ F (hpMem i.succ))
          (subset_affineSpan ℝ F (hpMem 0))
    have hspanLe : Submodule.span ℝ (Set.range u) ≤ (affineSpan ℝ F).direction := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact huDirection i
    have huIndependent : LinearIndependent ℝ u := by
      simpa [u] using (affineIndependent_iff_linearIndependent_tail_sub p).mp hpAffine
    have hspanRank : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = m := by
      simpa [u] using finrank_span_eq_card (R := ℝ) (b := u) huIndependent
    simpa [hspanRank] using Submodule.finrank_mono hspanLe
  have hdimUpper : Module.finrank ℝ (affineSpan ℝ F).direction ≤ m := by
    have hcoeffZero : coeff 0 = 1 := by simp [coeff, C, cover_indicator]
    have hcodim := faceSet_finrank_add_one_le 0 hcoeffZero hFNonempty
    have hcodim' : Module.finrank ℝ (affineSpan ℝ F).direction + 1 ≤ m + 1 := by
      simpa [F] using hcodim
    omega
  have hFDim : Module.finrank ℝ (affineSpan ℝ F).direction = m :=
    le_antisymm hdimUpper hdimLower
  have hoverweight :
      zero_one_knapsack_overweight_indices
          (fun i ↦ (weights i : ℝ)) (capacity : ℝ) = ∅ := by
    ext i
    simp [zero_one_knapsack_overweight_indices, hweights_le i]
  have hPDim : Module.finrank ℝ (affineSpan ℝ P).direction = m + 1 := by
    have hnonnegative : ∀ i, 0 ≤ (weights i : ℝ) := by
      intro i
      positivity
    have hcapacityNonnegative : (0 : ℝ) ≤ capacity := by positivity
    simpa [P, hoverweight] using
      zero_one_knapsack_polytope_finrank_direction_affineSpan
        (fun i ↦ (weights i : ℝ)) (capacity : ℝ) hnonnegative hcapacityNonnegative
  have hFCodim :
      Module.finrank ℝ (affineSpan ℝ F).direction + 1 =
        Module.finrank ℝ (affineSpan ℝ P).direction := by
    rw [hFDim, hPDim]
  have hcoverOnes : ∀ i ∈ C, (fun _ : Fin (m + 1) ↦ (1 : ℝ)) i = 1 := by
    simp
  have hvalidOnes :
      is_valid_inequality P (fun _ : Fin (m + 1) ↦ (1 : ℝ)) (cover_inequality_rhs C) := by
    simpa [honesEq] using hvalidHull
  rw [mem_facet_defining_liftings_of_minimal_cover_inequality_iff]
  constructor
  · rw [mem_valid_liftings_of_minimal_cover_inequality_iff]
    have hvalidOriginal :
        is_valid_inequality
          (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
          (fun _ : Fin (m + 1) ↦ (1 : ℝ))
          (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := m + 1) (m + 1))) := by
      simpa [P, C] using hvalidOnes
    exact ⟨hcoverOnes, hvalidOriginal⟩
  · rw [mem_facet_defining_liftings_of_cover_inequality_iff, lifted_cover_face]
    have hnorm :
        lifted_cover_inequality_coeff C (fun _ : Fin (m + 1) ↦ (1 : ℝ)) =
          (fun _ : Fin (m + 1) ↦ (1 : ℝ)) :=
      liftedCoeff_eq_self_of_cover C _ hcoverOnes
    rw [hnorm]
    simpa [F, P, C, honesEq] using
      (isFacetOf_iff.mpr ⟨hFNonempty, hFExposed, hFCodim⟩)

/-- On the first stage consisting
of the prefix cover and one boundary item, `h + 1` is the greatest valid lifting coefficient. -/
private theorem boundaryFirstStageCoefficientIsGreatest
    (weights : Fin (t + 1) → ℕ)
    (capacity : ℕ)
    (hweights_le : ∀ i, weights i ≤ capacity)
    (hC : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix t))
    (hdescending :
      OrderedKnapsackCover.HasDescendingWeights weights (Nat.le_succ t))
    {h : ℕ}
    (hh : h < t)
    (hinterval :
      InBoundaryInterval
        weights capacity t (Nat.le_succ t) (Fin.last t) h) :
    IsGreatest
      (valid_last_coordinate_lifting_coefficients
        (zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
        (fun _ : Fin t ↦ (1 : ℝ))
        (cover_inequality_rhs (OrderedKnapsackCover.prefix (n := t + 1) t)))
      (h + 1 : ℝ) := by
  classical
  let C := OrderedKnapsackCover.prefix (n := t + 1) t
  let S := zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ)
  let α : Fin t → ℝ := fun _ ↦ 1
  let β := cover_inequality_rhs C
  have hjLast : Fin.last t ∉ C := by
    simp [C, OrderedKnapsackCover.mem_prefix_iff]
  have hCprev :
      IsMinimalKnapsackCover
        (fun i : Fin t ↦ weights i.castSucc) capacity (OrderedKnapsackCover.prefix t) :=
    minimalCover_castSucc capacity (Nat.le_refl t) weights hC
  have hprevUniv : OrderedKnapsackCover.prefix (n := t) t = Finset.univ := by
    ext i
    simp [OrderedKnapsackCover.mem_prefix_iff]
  have hαeq : α = cover_indicator (OrderedKnapsackCover.prefix (n := t) t) := by
    funext i
    simp [α, hprevUniv, cover_indicator]
  have hbetaEq : cover_inequality_rhs (OrderedKnapsackCover.prefix (n := t) t) = β := by
    simp [β, C, cover_inequality_rhs_eq,
      OrderedKnapsackCover.card_prefix (n := t) t (Nat.le_refl t),
      OrderedKnapsackCover.card_prefix (n := t + 1) t (Nat.le_succ t)]
  have hvalidPrevPoly :
      is_valid_inequality
        (zero_one_knapsack_polytope
          (fun i : Fin t ↦ (weights i.castSucc : ℝ)) (capacity : ℝ)) α β := by
    have hbase :=
      coverInequality_validOnKnapsackPolytope
        (fun i : Fin t ↦ weights i.castSucc)
        capacity
        (OrderedKnapsackCover.prefix t)
        hCprev.toIsKnapsackCover
    simpa [hαeq, hbetaEq] using hbase
  have hvalidPrevSet :
      is_valid_inequality
        (zero_one_knapsack_set
          (fun i : Fin t ↦ (weights i.castSucc : ℝ)) (capacity : ℝ)) α β := by
    rw [zero_one_knapsack_polytope_eq_convexHull] at hvalidPrevPoly
    exact is_valid_inequality_convexHull_iff.mp hvalidPrevPoly
  have hcandidateValid :
      is_valid_inequality S (Fin.snoc α (h + 1 : ℝ)) β := by
    apply is_valid_inequality_iff.mpr
    intro x hx
    have hxData := (mem_zero_one_knapsack_set_iff _ _ _).mp hx
    rcases hxData.1 (Fin.last t) with hxlast | hxlast
    · have hy :
          (fun i : Fin t ↦ x i.castSucc) ∈
            zero_one_knapsack_set
              (fun i : Fin t ↦ (weights i.castSucc : ℝ)) (capacity : ℝ) := by
        rw [mem_zero_one_knapsack_set_iff]
        constructor
        · intro i
          exact hxData.1 i.castSucc
        · simpa [Fin.sum_univ_castSucc, hxlast] using hxData.2
      have hyValid := is_valid_inequality_iff.mp hvalidPrevSet hy
      have hpartialEq :
          partial_lifting_value α x = α ⬝ᵥ (fun i : Fin t ↦ x i.castSucc) := by
        simp [partial_lifting_value, dotProduct]
      -- On the zero slice the candidate reduces to the old cover inequality.
      rw [dotProduct_last_coordinate_lifting_coeffs, hxlast, mul_zero, add_zero, hpartialEq]
      exact hyValid
    · let Z : Finset (Fin (t + 1)) := C.filter fun i ↦ x i = 0
      have hZsubset : Z ⊆ C := by
        intro i hi
        exact (Finset.mem_filter.mp hi).1
      have hZcard : h + 2 ≤ Z.card := by
        by_contra hnot
        have hZcardLe : Z.card ≤ h + 1 := by omega
        have hZsubsetPrefix : Z ⊆ OrderedKnapsackCover.prefix (n := t + 1) t := by
          simpa [C] using hZsubset
        have hZweight : Z.sum weights ≤ OrderedKnapsackCover.prefixSum weights t (Nat.le_succ t) (h + 1) :=
          le_trans
            (coverSubset_sum_le_prefixSum_card
              weights t (Nat.le_succ t) hdescending Z hZsubsetPrefix)
            (prefixSum_mono weights t (Nat.le_succ t) hZcardLe)
        let X : Finset (Fin (t + 1)) := Finset.univ.filter fun i ↦ x i = 1
        have hXcapacity : X.sum weights ≤ capacity := by
          have hsupportWeight :
              ∑ i, (weights i : ℝ) * x i = ((X.sum weights : ℕ) : ℝ) := by
            calc
              ∑ i, (weights i : ℝ) * x i =
                  ∑ i, if i ∈ X then (weights i : ℝ) else 0 := by
                apply Finset.sum_congr rfl
                intro i hi
                by_cases hiX : i ∈ X
                · have hxi : x i = 1 := (Finset.mem_filter.mp hiX).2
                  simp [hiX, hxi]
                · have hxi : x i = 0 := by
                    rcases hxData.1 i with hzero | hone
                    · exact hzero
                    · exact False.elim (hiX (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hone⟩))
                  simp [hiX, hxi]
              _ = X.sum (fun i ↦ (weights i : ℝ)) := by
                simp only [X, Finset.sum_filter, Finset.mem_filter, Finset.mem_univ, true_and]
              _ = ((X.sum weights : ℕ) : ℝ) := by rw [Nat.cast_sum]
          have hreal : ((X.sum weights : ℕ) : ℝ) ≤ capacity := by
            simpa [hsupportWeight] using hxData.2
          exact_mod_cast hreal
        have hjX : Fin.last t ∈ X :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxlast⟩
        have hselectedSubset : insert (Fin.last t) (C \ Z) ⊆ X := by
          intro i hi
          rcases Finset.mem_insert.mp hi with hiLast | hiCover
          · simpa [hiLast] using hjX
          · have hiC : i ∈ C := (Finset.mem_sdiff.mp hiCover).1
            have hiZ : i ∉ Z := (Finset.mem_sdiff.mp hiCover).2
            rcases hxData.1 i with hzero | hone
            · exact False.elim (hiZ (Finset.mem_filter.mpr ⟨hiC, hzero⟩))
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hone⟩
        have hselectedWeight :
            (insert (Fin.last t) (C \ Z)).sum weights ≤ X.sum weights :=
          Finset.sum_le_sum_of_subset_of_nonneg hselectedSubset
            (fun _ _ _ ↦ Nat.zero_le _)
        have hcoverSplit : Z.sum weights + (C \ Z).sum weights = C.sum weights := by
          simpa [add_comm] using Finset.sum_sdiff hZsubset (f := weights)
        have hlastNotDiff : Fin.last t ∉ C \ Z := by
          intro hi
          exact hjLast (Finset.mem_sdiff.mp hi).1
        have hselectedCapacity : weights (Fin.last t) + (C \ Z).sum weights ≤ capacity := by
          calc
            weights (Fin.last t) + (C \ Z).sum weights =
                (insert (Fin.last t) (C \ Z)).sum weights := by
              rw [Finset.sum_insert hlastNotDiff]
            _ ≤ X.sum weights := hselectedWeight
            _ ≤ capacity := hXcapacity
        have hcoverSum : C.sum weights = OrderedKnapsackCover.prefixSum weights t (Nat.le_succ t) t := by
          simpa [C] using OrderedKnapsackCover.sum_prefix_eq_prefixSum weights t (Nat.le_succ t)
        have hcoverLarge : capacity < C.sum weights :=
          (isKnapsackCover_iff weights capacity C).mp hC.toIsKnapsackCover
        -- Too few zero cover coordinates would make a feasible point heavier than the cover.
        unfold InBoundaryInterval OrderedKnapsackCover.excess at hinterval
        omega
      have hcoverBinary : ∀ i ∈ C, x i = 0 ∨ x i = 1 := by
        intro i hi
        exact hxData.1 i
      have hcoverSumX :
          C.sum x = ((C.card - Z.card : ℕ) : ℝ) := by
        simpa [Z] using sum_binary_eq_card_sub_zeros C x hcoverBinary
      have hprefixSum :
          ∑ i : Fin t, x i.castSucc = ((t - Z.card : ℕ) : ℝ) := by
        have hreindex : C.sum x = ∑ i : Fin t, x i.castSucc := by
          dsimp [C]
          rw [cover_eq_castSuccImage (Nat.le_refl t), Finset.sum_map, hprevUniv]
          rfl
        rw [← hreindex, hcoverSumX]
        simp [C, OrderedKnapsackCover.card_prefix (n := t + 1) t (Nat.le_succ t)]
      have hZcardLe : Z.card ≤ t := by
        calc
          Z.card ≤ C.card := Finset.card_le_card hZsubset
          _ = t := by simp [C, OrderedKnapsackCover.card_prefix (n := t + 1) t (Nat.le_succ t)]
      have hnat : t - Z.card + (h + 1) ≤ t - 1 := by omega
      have hreal :
          ((t - Z.card : ℕ) : ℝ) + ((h + 1 : ℕ) : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have htPositive : 1 ≤ t := by omega
      have hbetaValue : β = (t : ℝ) - 1 := by
        dsimp [β, C]
        rw [cover_inequality_rhs_eq,
          OrderedKnapsackCover.card_prefix (n := t + 1) t (Nat.le_succ t)]
      have hpartialValue :
          partial_lifting_value α x = ((t - Z.card : ℕ) : ℝ) := by
        simpa [partial_lifting_value, α] using hprefixSum
      rw [dotProduct_last_coordinate_lifting_coeffs, hxlast]
      rw [hpartialValue, hbetaValue]
      norm_num [Nat.cast_sub htPositive] at hreal ⊢
      exact hreal
  constructor
  · -- The preceding binary argument proves that `h + 1` is an admissible first coefficient.
    exact mem_valid_last_coordinate_lifting_coefficients_iff.mpr hcandidateValid
  · intro σ hσ
    have hσValidSet : is_valid_inequality S (Fin.snoc α σ) β :=
      mem_valid_last_coordinate_lifting_coefficients_iff.mp hσ
    have hσValidPoly :
        is_valid_inequality
          (zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ))
          (Fin.snoc α σ) β := by
      rw [zero_one_knapsack_polytope_eq_convexHull]
      exact is_valid_inequality_convexHull_iff.mpr hσValidSet
    have hσCover : ∀ i ∈ C, (Fin.snoc α σ : Fin (t + 1) → ℝ) i = 1 := by
      intro i hi
      rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
      · simp [α]
      · exact False.elim (hjLast hi)
    have hσLifting :
        Fin.snoc α σ ∈ valid_liftings_of_minimal_cover_inequality weights capacity C :=
      mem_valid_liftings_of_minimal_cover_inequality_iff.mpr ⟨hσCover, hσValidPoly⟩
    -- The already-proved boundary upper bound applies to every valid first-stage coefficient.
    simpa [S, α, β, C] using
      coeff_le_succ_of_inBoundaryInterval
        weights capacity t (Nat.le_succ t) hweights_le hC hσLifting hjLast hh hinterval

/-- The boundary coefficient
`h + 1` produces a facet at the first stage containing the prefix cover and one new coordinate. -/
private theorem boundaryFirstStageFacetLifting
    (weights : Fin (t + 1) → ℕ)
    (capacity : ℕ)
    (hweights_le : ∀ i, weights i ≤ capacity)
    (hC : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix t))
    (hdescending : OrderedKnapsackCover.HasDescendingWeights weights (Nat.le_succ t))
    {h : ℕ}
    (hh : h < t)
    (hinterval :
      InBoundaryInterval
        weights capacity t (Nat.le_succ t) (Fin.last t) h) :
    Fin.snoc (fun _ : Fin t ↦ (1 : ℝ)) (h + 1 : ℝ) ∈
      facet_defining_liftings_of_minimal_cover_inequality
        weights capacity (OrderedKnapsackCover.prefix t) := by
  have hCprev :
      IsMinimalKnapsackCover
        (fun i : Fin t ↦ weights i.castSucc) capacity (OrderedKnapsackCover.prefix t) :=
    minimalCover_castSucc capacity (Nat.le_refl t) weights hC
  have hweightsPrev : ∀ i : Fin t, weights i.castSucc ≤ capacity := by
    intro i
    exact hweights_le i.castSucc
  have hbaseFacet :
      (fun _ : Fin t ↦ (1 : ℝ)) ∈
        facet_defining_liftings_of_minimal_cover_inequality
          (fun i : Fin t ↦ weights i.castSucc) capacity (OrderedKnapsackCover.prefix t) :=
    univCoverFacetLifting
      (fun i : Fin t ↦ weights i.castSucc) capacity hweightsPrev hCprev
  have htwo : 2 ≤ t := by
    simpa [OrderedKnapsackCover.card_prefix (n := t + 1) t (Nat.le_succ t)] using
      cover_card_ge_two weights capacity hweights_le _ hC.toIsKnapsackCover
  obtain ⟨γ, hγfacet, hγgreatest⟩ :=
    existsSuccessorFacetLifting
      weights capacity (Nat.le_refl t) htwo hweights_le hbaseFacet
  have hboundaryGreatest :=
    boundaryFirstStageCoefficientIsGreatest
      weights capacity hweights_le hC hdescending hh hinterval
  have hγle : γ ≤ (h + 1 : ℝ) := hboundaryGreatest.2 hγgreatest.1
  have hcandidateLe : (h + 1 : ℝ) ≤ γ := hγgreatest.2 hboundaryGreatest.1
  have hγeq : γ = (h + 1 : ℝ) := le_antisymm hγle hcandidateLe
  -- Uniqueness of the greatest valid coefficient identifies the first-stage facet lifting.
  simpa [hγeq] using hγfacet

/-- A permutation of indices
induces the corresponding continuous linear equivalence on coordinate vectors. -/
private def reindexCoordinateEquiv
    (e : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e.symm).symm

/-- The coordinate equivalence
places the old coordinate `e i` at the reindexed coordinate `i`. -/
private theorem reindexCoordinateEquiv_apply
    (e : Equiv.Perm (Fin n))
    (x : Fin n → ℝ)
    (i : Fin n) :
    reindexCoordinateEquiv e x (e i) = x i := by
  -- This is the computation rule for the coordinate permutation equivalence.
  change
    (Equiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e.symm).symm x (e i) = x i
  simp

/-- Dot products are invariant
under simultaneous reindexing of their coefficient and coordinate vectors. -/
private theorem dotProduct_reindex
    (e : Equiv.Perm (Fin n))
    (α x : Fin n → ℝ) :
    (fun i ↦ α (e i)) ⬝ᵥ x =
      α ⬝ᵥ reindexCoordinateEquiv e x := by
  -- Reindex the finite sum and evaluate the transported coordinate at `e i`.
  rw [dotProduct, dotProduct]
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  rw [reindexCoordinateEquiv_apply]

/-- A coordinate permutation
transports membership in a binary knapsack set with the correspondingly reindexed weights. -/
private theorem mem_knapsackSet_reindex_iff
    (e : Equiv.Perm (Fin n))
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (x : Fin n → ℝ) :
    x ∈ zero_one_knapsack_set (fun i ↦ (weights (e i) : ℝ)) (capacity : ℝ) ↔
      reindexCoordinateEquiv e x ∈
        zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) := by
  rw [mem_zero_one_knapsack_set_iff, mem_zero_one_knapsack_set_iff]
  constructor
  · rintro ⟨hbinary, hweight⟩
    constructor
    · intro j
      have hcoordinate := hbinary (e.symm j)
      have hindex : e (e.symm j) = j := e.apply_symm_apply j
      rw [← hindex, reindexCoordinateEquiv_apply]
      exact hcoordinate
    · have hsum :=
        dotProduct_reindex e (fun i ↦ (weights i : ℝ)) x
      have hsum' :
          (∑ i, (weights (e i) : ℝ) * x i) =
            ∑ i, (weights i : ℝ) * reindexCoordinateEquiv e x i := by
        simpa only [dotProduct] using hsum
      calc
        ∑ i, (weights i : ℝ) * reindexCoordinateEquiv e x i =
            ∑ i, (weights (e i) : ℝ) * x i := hsum'.symm
        _ ≤ capacity := hweight
  · rintro ⟨hbinary, hweight⟩
    constructor
    · intro i
      simpa [reindexCoordinateEquiv_apply] using hbinary (e i)
    · have hsum :=
        dotProduct_reindex e (fun i ↦ (weights i : ℝ)) x
      have hsum' :
          (∑ i, (weights (e i) : ℝ) * x i) =
            ∑ i, (weights i : ℝ) * reindexCoordinateEquiv e x i := by
        simpa only [dotProduct] using hsum
      calc
        ∑ i, (weights (e i) : ℝ) * x i =
            ∑ i, (weights i : ℝ) * reindexCoordinateEquiv e x i := hsum'
        _ ≤ capacity := hweight

/-- The coordinate equivalence
maps the reindexed binary knapsack set onto the original one. -/
private theorem knapsackSet_reindex_image
    (e : Equiv.Perm (Fin n))
    (weights : Fin n → ℕ)
    (capacity : ℕ) :
    reindexCoordinateEquiv e ''
        zero_one_knapsack_set (fun i ↦ (weights (e i) : ℝ)) (capacity : ℝ) =
      zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ) := by
  -- The pointwise membership equivalence supplies both image inclusions.
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_knapsackSet_reindex_iff e weights capacity x).mp hx
  · intro hy
    refine ⟨(reindexCoordinateEquiv e).symm y, ?_, ?_⟩
    · apply (mem_knapsackSet_reindex_iff e weights capacity _).mpr
      simpa using hy
    · exact (reindexCoordinateEquiv e).apply_symm_apply y

/-- The coordinate equivalence
maps the reindexed knapsack polytope onto the original one. -/
private theorem knapsackPolytope_reindex_image
    (e : Equiv.Perm (Fin n))
    (weights : Fin n → ℕ)
    (capacity : ℕ) :
    reindexCoordinateEquiv e ''
        zero_one_knapsack_polytope (fun i ↦ (weights (e i) : ℝ)) (capacity : ℝ) =
      zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ) := by
  -- Linear equivalences commute with convex hull, and the generating sets correspond.
  rw [zero_one_knapsack_polytope_eq_convexHull,
    zero_one_knapsack_polytope_eq_convexHull]
  calc
    reindexCoordinateEquiv e ''
          convexHull ℝ
            (zero_one_knapsack_set (fun i ↦ (weights (e i) : ℝ)) (capacity : ℝ)) =
        convexHull ℝ
          (reindexCoordinateEquiv e ''
            zero_one_knapsack_set (fun i ↦ (weights (e i) : ℝ)) (capacity : ℝ)) := by
              exact
                LinearMap.image_convexHull
                  (reindexCoordinateEquiv e).toLinearMap _
    _ = convexHull ℝ
        (zero_one_knapsack_set (fun i ↦ (weights i : ℝ)) (capacity : ℝ)) := by
          rw [knapsackSet_reindex_image]

/-- Membership in the original
and reindexed knapsack polytopes is equivalent under the coordinate equivalence. -/
private theorem mem_knapsackPolytope_reindex_iff
    (e : Equiv.Perm (Fin n))
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (x : Fin n → ℝ) :
    x ∈ zero_one_knapsack_polytope (fun i ↦ (weights (e i) : ℝ)) (capacity : ℝ) ↔
      reindexCoordinateEquiv e x ∈
        zero_one_knapsack_polytope (fun i ↦ (weights i : ℝ)) (capacity : ℝ) := by
  constructor
  · intro hx
    have himage :
        reindexCoordinateEquiv e x ∈
          reindexCoordinateEquiv e ''
            zero_one_knapsack_polytope
              (fun i ↦ (weights (e i) : ℝ)) (capacity : ℝ) :=
      ⟨x, hx, rfl⟩
    rwa [knapsackPolytope_reindex_image] at himage
  · intro hx
    have himage :
        reindexCoordinateEquiv e x ∈
          reindexCoordinateEquiv e ''
            zero_one_knapsack_polytope
              (fun i ↦ (weights (e i) : ℝ)) (capacity : ℝ) := by
      rwa [knapsackPolytope_reindex_image]
    rcases himage with ⟨y, hy, hyx⟩
    have hy_eq_x : y = x := (reindexCoordinateEquiv e).injective hyx
    simpa [hy_eq_x] using hy

/-- Lifted-cover coefficients
commute with a coordinate permutation that preserves the cover. -/
private theorem liftedCoverCoeff_reindex
    (e : Equiv.Perm (Fin n))
    (C : Finset (Fin n))
    (hC : ∀ i, e i ∈ C ↔ i ∈ C)
    (α : Fin n → ℝ) :
    lifted_cover_inequality_coeff C (fun i ↦ α (e i)) =
      fun i ↦ lifted_cover_inequality_coeff C α (e i) := by
  ext i
  rw [lifted_cover_inequality_coeff_apply, lifted_cover_inequality_coeff_apply]
  simp only [hC]

/-- The reindexed lifted-cover
functional agrees with the original functional after the coordinate equivalence. -/
private theorem liftedCoverDot_reindex
    (e : Equiv.Perm (Fin n))
    (C : Finset (Fin n))
    (hC : ∀ i, e i ∈ C ↔ i ∈ C)
    (α x : Fin n → ℝ) :
    lifted_cover_inequality_coeff C (fun i ↦ α (e i)) ⬝ᵥ x =
      lifted_cover_inequality_coeff C α ⬝ᵥ
        reindexCoordinateEquiv e x := by
  calc
    lifted_cover_inequality_coeff C (fun i ↦ α (e i)) ⬝ᵥ x =
        (fun i ↦ lifted_cover_inequality_coeff C α (e i)) ⬝ᵥ x := by
          rw [liftedCoverCoeff_reindex e C hC α]
    _ = lifted_cover_inequality_coeff C α ⬝ᵥ
        reindexCoordinateEquiv e x :=
      dotProduct_reindex e _ _

/-- The coordinate equivalence
preserves membership in lifted-cover faces when the permutation preserves the cover. -/
private theorem mem_liftedCoverFace_reindex_iff
    (e : Equiv.Perm (Fin n))
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (hC : ∀ i, e i ∈ C ↔ i ∈ C)
    (α x : Fin n → ℝ) :
    x ∈ lifted_cover_face
        (fun i ↦ (weights (e i) : ℝ)) (capacity : ℝ) C (fun i ↦ α (e i)) ↔
      reindexCoordinateEquiv e x ∈
        lifted_cover_face (fun i ↦ (weights i : ℝ)) (capacity : ℝ) C α := by
  rw [lifted_cover_face, lifted_cover_face, mem_face_set_iff, mem_face_set_iff]
  constructor
  · rintro ⟨hx, heq⟩
    refine ⟨(mem_knapsackPolytope_reindex_iff e weights capacity x).mp hx, ?_⟩
    rw [← liftedCoverDot_reindex e C hC]
    exact heq
  · rintro ⟨hx, heq⟩
    refine ⟨(mem_knapsackPolytope_reindex_iff e weights capacity x).mpr hx, ?_⟩
    rw [liftedCoverDot_reindex e C hC]
    exact heq

/-- The coordinate equivalence
maps the reindexed lifted-cover face onto the original lifted-cover face. -/
private theorem liftedCoverFace_reindex_image
    (e : Equiv.Perm (Fin n))
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (hC : ∀ i, e i ∈ C ↔ i ∈ C)
    (α : Fin n → ℝ) :
    reindexCoordinateEquiv e ''
        lifted_cover_face
          (fun i ↦ (weights (e i) : ℝ)) (capacity : ℝ) C (fun i ↦ α (e i)) =
      lifted_cover_face (fun i ↦ (weights i : ℝ)) (capacity : ℝ) C α := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_liftedCoverFace_reindex_iff e weights capacity C hC α x).mp hx
  · intro hy
    refine ⟨(reindexCoordinateEquiv e).symm y, ?_, ?_⟩
    · apply
        (mem_liftedCoverFace_reindex_iff
          e weights capacity C hC α _).mpr
      simpa using hy
    · exact (reindexCoordinateEquiv e).apply_symm_apply y

/-- Facet-defining minimal-cover
liftings are invariant under a coordinate permutation that preserves the cover. -/
private theorem facetDefiningLifting_reindex_iff
    (e : Equiv.Perm (Fin n))
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n))
    (hC : ∀ i, e i ∈ C ↔ i ∈ C)
    (α : Fin n → ℝ) :
    α ∈ facet_defining_liftings_of_minimal_cover_inequality weights capacity C ↔
      (fun i ↦ α (e i)) ∈
        facet_defining_liftings_of_minimal_cover_inequality
          (fun i ↦ weights (e i)) capacity C := by
  rw [mem_facet_defining_liftings_of_minimal_cover_inequality_iff,
    mem_facet_defining_liftings_of_minimal_cover_inequality_iff]
  have hfacetTransport :
      α ∈ facet_defining_liftings_of_cover_inequality
          (fun i ↦ (weights i : ℝ)) (capacity : ℝ) C ↔
        (fun i ↦ α (e i)) ∈ facet_defining_liftings_of_cover_inequality
          (fun i ↦ (weights (e i) : ℝ)) (capacity : ℝ) C := by
    rw [mem_facet_defining_liftings_of_cover_inequality_iff,
      mem_facet_defining_liftings_of_cover_inequality_iff]
    have htransport :=
      isFacetOf_image_continuousLinearEquiv
        (reindexCoordinateEquiv e)
        (A := zero_one_knapsack_polytope
          (fun i ↦ (weights (e i) : ℝ)) (capacity : ℝ))
        (B := lifted_cover_face
          (fun i ↦ (weights (e i) : ℝ)) (capacity : ℝ) C (fun i ↦ α (e i)))
    rw [knapsackPolytope_reindex_image,
      liftedCoverFace_reindex_image e weights capacity C hC α] at htransport
    exact htransport.symm
  constructor
  · rintro ⟨hvalid, hfacet⟩
    constructor
    · rw [mem_valid_liftings_of_minimal_cover_inequality_iff] at hvalid ⊢
      constructor
      · intro i hi
        exact hvalid.1 (e i) ((hC i).mpr hi)
      · rw [is_valid_inequality_iff] at hvalid ⊢
        intro x hx
        have hineq :=
          hvalid.2 ((mem_knapsackPolytope_reindex_iff e weights capacity x).mp hx)
        rw [dotProduct_reindex]
        exact hineq
    · exact hfacetTransport.mp hfacet
  · rintro ⟨hvalid, hfacet⟩
    constructor
    · rw [mem_valid_liftings_of_minimal_cover_inequality_iff] at hvalid ⊢
      constructor
      · intro j hj
        have himage : e (e.symm j) ∈ C := by simpa using hj
        have hprefix := (hC (e.symm j)).mp himage
        have hcoeff := hvalid.1 (e.symm j) hprefix
        simpa using hcoeff
      · rw [is_valid_inequality_iff] at hvalid ⊢
        intro y hy
        have hyimage :
            reindexCoordinateEquiv e
                ((reindexCoordinateEquiv e).symm y) ∈
              zero_one_knapsack_polytope
                (fun i ↦ (weights i : ℝ)) (capacity : ℝ) := by
          simpa using hy
        have hpreimage :=
          (mem_knapsackPolytope_reindex_iff
            e weights capacity ((reindexCoordinateEquiv e).symm y)).mpr hyimage
        have hineq := hvalid.2 hpreimage
        rw [dotProduct_reindex] at hineq
        simpa using hineq
    · exact hfacetTransport.mpr hfacet

/-- For a binary knapsack with positive weights bounded by capacity and a minimal prefix
cover with descending weights, the open interval `μ_{h+1} - λ < a_j < μ_{h+1}` for an off-cover
item `j` and `h < t` admits a facet-defining lifting with coefficient `h + 1` at `j`. -/
theorem exists_facetLifting_coeff_eq_succ_of_inBoundaryInterval
    (weights : Fin n → ℕ)
    (capacity t : ℕ)
    (ht : t ≤ n)
    (hweights_pos : ∀ j, 0 < weights j)
    (hweights_le : ∀ j, weights j ≤ capacity)
    (hC : IsMinimalKnapsackCover weights capacity (OrderedKnapsackCover.prefix t))
    (hordered : OrderedKnapsackCover.HasDescendingWeights weights ht)
    {j : Fin n}
    (hj : j ∉ OrderedKnapsackCover.prefix t)
    {h : ℕ}
    (hh : h < t)
    (hinterval : InBoundaryInterval weights capacity t ht j h) :
    ∃ α' : Fin n → ℝ,
      α' ∈ facet_defining_liftings_of_minimal_cover_inequality weights capacity (OrderedKnapsackCover.prefix t) ∧
        α' j = h + 1 :=
  by
  -- Move the boundary item to the first coordinate after the cover.
  classical
  have hjge : t ≤ j := by
    apply Nat.le_of_not_gt
    intro hjlt
    exact hj (OrderedKnapsackCover.mem_prefix_iff.mpr hjlt)
  have htlt : t < n := lt_of_le_of_lt hjge j.isLt
  have hstageFull : t + 1 ≤ n := Nat.succ_le_of_lt htlt
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hstageFull
  have hkLt : t < t + 1 + r := by omega
  let k : Fin (t + 1 + r) := ⟨t, hkLt⟩
  let e : Equiv.Perm (Fin (t + 1 + r)) := Equiv.swap k j
  let reindexedWeights : Fin (t + 1 + r) → ℕ := fun i ↦ weights (e i)
  have heFixBelow (i : Fin (t + 1 + r)) (hi : i < t) : e i = i := by
    have hik : i ≠ k := by
      intro hik
      have hval := congrArg Fin.val hik
      dsimp [k] at hval
      omega
    have hij : i ≠ j := by
      intro hij
      subst i
      exact hj (OrderedKnapsackCover.mem_prefix_iff.mpr hi)
    simp [e, Equiv.swap_apply_of_ne_of_ne hik hij]
  have hePreservesCover :
      ∀ i : Fin (t + 1 + r),
        e i ∈ OrderedKnapsackCover.prefix t ↔ i ∈ OrderedKnapsackCover.prefix t := by
    intro i
    by_cases hik : i = k
    · subst i
      simp [e, k, OrderedKnapsackCover.mem_prefix_iff, hj]
    · by_cases hij : i = j
      · subst i
        simp [e, k, OrderedKnapsackCover.mem_prefix_iff, hj]
      · have hei : e i = i := by
          simp [e, Equiv.swap_apply_of_ne_of_ne hik hij]
        rw [hei]
  have hreindexedCover :
      IsMinimalKnapsackCover
        reindexedWeights capacity (OrderedKnapsackCover.prefix t) := by
    have hsumEq
        (D : Finset (Fin (t + 1 + r)))
        (hD : D ⊆ OrderedKnapsackCover.prefix t) :
        D.sum reindexedWeights = D.sum weights := by
      apply Finset.sum_congr rfl
      intro i hi
      have hiCover := hD hi
      have hiLt : i < t := OrderedKnapsackCover.mem_prefix_iff.mp hiCover
      dsimp [reindexedWeights]
      rw [heFixBelow i hiLt]
    rw [isMinimalKnapsackCover_iff] at hC ⊢
    constructor
    · rw [isKnapsackCover_iff] at hC ⊢
      rw [hsumEq (OrderedKnapsackCover.prefix t) (fun _ hi ↦ hi)]
      exact hC.1
    · intro i hi
      rw [hsumEq ((OrderedKnapsackCover.prefix t).erase i) (Finset.erase_subset i _)]
      exact hC.2 i hi
  have hfull : t + 1 ≤ t + 1 + r := Nat.le_add_right (t + 1) r
  let firstWeights : Fin (t + 1) → ℕ :=
    fun i ↦ reindexedWeights (i.castLE hfull)
  have hfirstWeights_le : ∀ i, firstWeights i ≤ capacity := by
    intro i
    exact hweights_le (e (i.castLE hfull))
  have hfirstCover :
      IsMinimalKnapsackCover
        firstWeights capacity (OrderedKnapsackCover.prefix t) := by
    simpa [firstWeights] using
      minimalCover_castLE
        (t + 1) r t (Nat.le_succ t) reindexedWeights capacity hreindexedCover
  have hfirstCoverWeight
      (i : Fin t) :
      OrderedKnapsackCover.prefixWeights firstWeights (Nat.le_succ t) i =
        OrderedKnapsackCover.prefixWeights weights ht i := by
    have hiLt :
        (i.castLE (Nat.le_succ t)).castLE hfull < t := by
      exact i.isLt
    dsimp [OrderedKnapsackCover.prefixWeights, firstWeights, reindexedWeights]
    rw [heFixBelow _ hiLt]
    apply congrArg weights
    exact Fin.ext rfl
  have hfirstDescending :
      OrderedKnapsackCover.HasDescendingWeights firstWeights (Nat.le_succ t) := by
    rw [OrderedKnapsackCover.hasDescendingWeights_iff] at hordered ⊢
    intro i l hil
    rw [hfirstCoverWeight, hfirstCoverWeight]
    exact hordered hil
  have hmuEq (q : ℕ) :
      OrderedKnapsackCover.prefixSum firstWeights t (Nat.le_succ t) q =
        OrderedKnapsackCover.prefixSum weights t ht q := by
    unfold OrderedKnapsackCover.prefixSum
    apply Finset.sum_congr rfl
    intro l hl
    by_cases hlt : l < t
    · simp only [hlt, ↓reduceDIte]
      dsimp [firstWeights, reindexedWeights]
      have hindexLt :
          (⟨l, Nat.lt_of_lt_of_le hlt ht⟩ : Fin (t + 1 + r)) < t := by
        simpa
      rw [heFixBelow _ hindexLt]
    · simp [hlt]
  have hcoverExcessEq :
      OrderedKnapsackCover.excess firstWeights capacity t (Nat.le_succ t) =
        OrderedKnapsackCover.excess weights capacity t ht := by
    unfold OrderedKnapsackCover.excess
    rw [hmuEq]
  have hlastIndex : (Fin.last t).castLE hfull = k := by
    exact Fin.ext rfl
  have hlastWeight : firstWeights (Fin.last t) = weights j := by
    dsimp [firstWeights, reindexedWeights]
    rw [hlastIndex]
    simp [e]
  have hfirstInterval :
      InBoundaryInterval
        firstWeights capacity t (Nat.le_succ t) (Fin.last t) h := by
    unfold InBoundaryInterval at hinterval ⊢
    rw [hmuEq, hcoverExcessEq, hlastWeight]
    exact hinterval
  have hfirstFacet :
      Fin.snoc (fun _ : Fin t ↦ (1 : ℝ)) (h + 1 : ℝ) ∈
        facet_defining_liftings_of_minimal_cover_inequality
          firstWeights capacity (OrderedKnapsackCover.prefix t) :=
    boundaryFirstStageFacetLifting
      firstWeights capacity hfirstWeights_le hfirstCover hfirstDescending hh hfirstInterval
  have htwo : 2 ≤ t := by
    simpa [OrderedKnapsackCover.card_prefix (n := t + 1 + r) t
      (Nat.le_trans (Nat.le_succ t) hfull)] using
      cover_card_ge_two weights capacity hweights_le _ hC.1
  obtain ⟨αReindexed, hαReindexed, hpreserved⟩ :=
    existsFacetLiftingExtension
      (t + 1) r t (Nat.le_succ t) htwo reindexedWeights capacity
      (fun i ↦ hweights_le (e i))
      (Fin.snoc (fun _ : Fin t ↦ (1 : ℝ)) (h + 1 : ℝ)) hfirstFacet
  let α' : Fin (t + 1 + r) → ℝ := fun i ↦ αReindexed (e.symm i)
  have hα' :
      α' ∈ facet_defining_liftings_of_minimal_cover_inequality weights capacity (OrderedKnapsackCover.prefix t) := by
    apply
      (facetDefiningLifting_reindex_iff
        e weights capacity (OrderedKnapsackCover.prefix t) hePreservesCover α').mpr
    simpa [α'] using hαReindexed
  have hpreservedLast := hpreserved (Fin.last t)
  have hαReindexedK : αReindexed k = h + 1 := by
    rw [← hlastIndex]
    simpa using hpreservedLast
  have hα'j : α' j = h + 1 := by
    dsimp [α']
    simpa [e] using hαReindexedK
  -- Transport the completed facet back through the same swap; the chosen coefficient is fixed.
  exact ⟨α', hα', hα'j⟩

end KnapsackIntervalLifting
