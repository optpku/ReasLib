/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import ReasLib.Optimization.IntegerProgramming.FlowCover
import ReasLib.Analysis.Convex.SupportingHyperplane
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed flow-cover inequalities

A single-node flow set has binary selectors and nonnegative flows bounded by the selected
capacities. Its balance constraint bounds the difference between the head and tail flows.

The staged inequalities track which tail variables are released and which receive lifted
coefficients. The module proves validity on the staged convex hulls and identifies the
tight faces at the initial stage, at the fully released stage, and on zero-selector slices.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.7.
-/

public section

open scoped BigOperators

namespace SignedFlowCover

variable {n : ℕ}

/-- The head block on `Fin n` consists of indices whose zero-based value is less than `k`. -/
@[expose] def headIndices (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ j.1 < k

/-- An index belongs to the head block exactly when its zero-based value is less than `k`. -/
theorem mem_headIndices_iff
    (k : ℕ) (j : Fin n) :
    j ∈ headIndices k ↔ j.1 < k := by
  -- This is just membership in a filtered copy of `Finset.univ`.
  simp [headIndices]

/-- The tail block on `Fin n` consists of indices whose zero-based value is at least `k`. -/
@[expose] def tailIndices (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ k ≤ j.1

/-- An index belongs to the tail block exactly when its zero-based value is at least `k`. -/
theorem mem_tailIndices_iff
    (k : ℕ) (j : Fin n) :
    j ∈ tailIndices k ↔ k ≤ j.1 := by
  -- This is the same filtered-universal membership computation for the tail block.
  simp [tailIndices]

/-- The complement of the lifted set `L` within the tail block at cut `k`. -/
@[expose] def tailComplement (k : ℕ) (L : Finset (Fin n)) : Finset (Fin n) :=
  tailIndices k \ L

/-- An index belongs to `tailComplement k L` exactly when its zero-based value is at least
`k` and it lies outside `L`. -/
theorem mem_tailComplement_iff
    (k : ℕ) (L : Finset (Fin n)) (j : Fin n) :
    j ∈ tailComplement k L ↔
      k ≤ j.1 ∧ j ∉ L := by
  -- The source complement is a finset difference of the tail block by `L`.
  simp [tailComplement, mem_tailIndices_iff]

/-- The signed mixed-integer flow set at cut `k`, with binary selectors, nonnegative flows,
head flow minus tail flow at most `b`, and capacity bounds `y j ≤ a j * x j`. -/
@[expose] def flowSet
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p |
      (∀ j, p.1 j = 0 ∨ p.1 j = 1) ∧
      (∀ j, 0 ≤ p.2 j) ∧
        ((Finset.sum (headIndices k) fun j ↦ p.2 j) -
            (Finset.sum (tailIndices k) fun j ↦ p.2 j)) ≤
          b ∧
          ∀ j, p.2 j ≤ a j * p.1 j}

/-- Membership in `flowSet k b a` is equivalent to binary selectors, nonnegative flows, the
signed balance bound, and the coordinatewise capacity bounds. -/
theorem mem_flowSet_iff
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    p ∈ flowSet k b a ↔
      (∀ j, p.1 j = 0 ∨ p.1 j = 1) ∧
        (∀ j, 0 ≤ p.2 j) ∧
          ((Finset.sum (headIndices k) fun j ↦ p.2 j) -
              (Finset.sum (tailIndices k) fun j ↦ p.2 j)) ≤
            b ∧
            ∀ j, p.2 j ≤ a j * p.1 j := by
  -- Membership is definitionally the conjunction of the four source constraints.
  rfl

/-- The left-hand side of the signed lifted flow-cover inequality at `p = (x, y)`. It adds
cover flows and the positive-part cover penalty and subtracts unlifted tail flows and
lifted selector charges. -/
@[expose] def liftedValue
    (k : ℕ) (a : Fin n → ℝ) (C L : Finset (Fin n)) (lam : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ((Finset.sum C fun j ↦ p.2 j) -
    (Finset.sum (tailComplement k L) fun j ↦ p.2 j)) +
      (Finset.sum C fun j ↦ max (a j - lam) 0 * (1 - p.1 j)) -
        (Finset.sum L fun j ↦ lam * p.1 j)

/-- The signed lifted flow-cover value is
`∑_{j ∈ C} y_j - ∑_{j ∈ \bar L} y_j + ∑_{j ∈ C} (a_j - λ)^+ (1 - x_j) - ∑_{j ∈ L} λ x_j`,
where `\bar L` is the complement of `L` within the tail block. -/
theorem liftedValue_eq
    (k : ℕ) (a : Fin n → ℝ) (C L : Finset (Fin n)) (lam : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    liftedValue k a C L lam p =
      ((Finset.sum C fun j ↦ p.2 j) -
        (Finset.sum (tailComplement k L) fun j ↦ p.2 j)) +
          (Finset.sum C fun j ↦ max (a j - lam) 0 * (1 - p.1 j)) -
            (Finset.sum L fun j ↦ lam * p.1 j) := by
  -- The left-hand side is introduced precisely by this definition.
  rfl

/-- Inserting one tail index into `L` replaces the corresponding
`-y_i` contribution by `-λ x_i`, so the lifted value changes by `y_i - λ x_i`. -/
theorem liftedValue_insert_tail
    (k : ℕ) (a : Fin n → ℝ) (C L : Finset (Fin n)) (lam : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ))
    {i : Fin n}
    (hiL : i ∉ L)
    (htail : k ≤ i.1) :
    liftedValue k a C (insert i L) lam p =
      liftedValue k a C L lam p + p.2 i - lam * p.1 i := by
  have hsplit_tail :
      Finset.sum (tailIndices k \ L) (fun j ↦ p.2 j) =
        p.2 i + Finset.sum (tailIndices k \ insert i L) (fun j ↦ p.2 j) := by
    -- The old tail complement is the new one plus the single index `i`.
    have hset :
        tailIndices k \ L =
          insert i (tailIndices k \ insert i L) := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp [tailIndices, hiL, htail]
      · simp [tailIndices, hji]
    rw [hset]
    have hi_not_mem :
        i ∉ tailIndices k \ insert i L := by
      simp [tailIndices]
    rw [Finset.sum_insert hi_not_mem]
  have hsplit_L :
      Finset.sum (insert i L) (fun j ↦ lam * p.1 j) =
        lam * p.1 i + Finset.sum L (fun j ↦ lam * p.1 j) := by
    -- The lifted `L`-term gains exactly the new coefficient at `i`.
    rw [Finset.sum_insert hiL]
  -- After splitting the two affected sums, the identity is a polynomial rearrangement.
  rw [liftedValue, liftedValue,
    tailComplement, tailComplement, hsplit_tail, hsplit_L]
  ring

/-- The staged signed flow-cover value with released tail set `S` and lifted set `L`.
In addition to the cover flow and positive-part cover penalty, it counts `-y_i` on
`S \ L` and `-λ * x_i` on `L`. Unreleased, unlifted tail flows do not contribute. -/
@[expose] def stageValue
    (a : Fin n → ℝ) (C S L : Finset (Fin n)) (lam : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ((Finset.sum C fun j ↦ p.2 j) -
    (Finset.sum (S \ L) fun j ↦ p.2 j)) +
      (Finset.sum C fun j ↦ max (a j - lam) 0 * (1 - p.1 j)) -
        (Finset.sum L fun j ↦ lam * p.1 j)

/-- With no released or lifted tails, the stage value is the cover flow sum plus the
positive-part cover penalty. -/
theorem stageValue_empty
    (a : Fin n → ℝ) (C : Finset (Fin n)) (lam : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    stageValue a C ∅ ∅ lam p =
      (Finset.sum C fun j ↦ p.2 j) +
        (Finset.sum C fun j ↦ max (a j - lam) 0 * (1 - p.1 j)) := by
  -- At the zero-tail stage both tail-indexed sums vanish.
  simp [stageValue]

/-- The staged ambient set where the unreleased tail coordinates are
frozen to `y_j = 0`. -/
@[expose] def stageSet
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n)) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p |
    p ∈ flowSet k b a ∧
      ∀ j, k ≤ j.1 → j ∉ S → p.2 j = 0}

/-- Membership in `stageSet k b a S` means mixed-set feasibility together with the
stage freeze `y_j = 0` on every unreleased tail coordinate. -/
theorem mem_stageSet_iff
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n))
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    p ∈ stageSet k b a S ↔
      p ∈ flowSet k b a ∧
        ∀ j, k ≤ j.1 → j ∉ S → p.2 j = 0 := by
  -- The staged ambient owner is defined by this mixed-set plus freeze conjunction.
  rfl

/-- The equality locus at budget `b` of the staged flow-cover value in the convex hull of the
staged feasible set. -/
@[expose] def stageFace
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S L : Finset (Fin n)) (lam : ℝ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p |
    p ∈ convexHull ℝ (stageSet k b a S) ∧
      stageValue a C S L lam p = b}

/-- Membership in `stageFace k b a C S L lam` means lying in the convex hull of the
staged ambient set and meeting the staged inequality at equality. -/
theorem mem_stageFace_iff
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S L : Finset (Fin n)) (lam : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    p ∈ stageFace k b a C S L lam ↔
      p ∈ convexHull ℝ (stageSet k b a S) ∧
        stageValue a C S L lam p = b := by
  -- The staged face owner is defined as this equality slice.
  rfl

/-- With nonnegative capacities, the zero-tail feasible set equals the single-node flow set
with tail capacities truncated to zero. -/
theorem stageSet_empty_eq_singleNodeFlowSet
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (ha_nonneg : ∀ j, 0 ≤ a j) :
    stageSet k b a ∅ =
      single_node_flow_set (fun j ↦ if j.1 < k then a j else 0) b := by
  ext p
  constructor
  · rintro ⟨hp, hfreeze⟩
    rcases (mem_flowSet_iff k b a p).mp hp with
      ⟨hx_bin, hy_nonneg, hbalance, hcap⟩
    refine (mem_single_node_flow_set_iff (fun j ↦ if j.1 < k then a j else 0) b p).mpr ?_
    refine ⟨hx_bin, hy_nonneg, ?_, ?_⟩
    · have hsplit_univ :
        Finset.sum (headIndices k) (fun j ↦ p.2 j) +
            Finset.sum (tailIndices k) (fun j ↦ p.2 j) =
          ∑ j, p.2 j := by
        -- Split the total `y`-sum into the head block and the tail block.
        simpa [headIndices, tailIndices, Nat.not_lt] using
          (Finset.sum_filter_add_sum_filter_not
            (s := Finset.univ) (p := fun j : Fin n ↦ j.1 < k) (f := fun j ↦ p.2 j))
      have htail_zero :
          Finset.sum (tailIndices k) (fun j ↦ p.2 j) = 0 := by
        -- Every tail coordinate is frozen to `0` at the base stage.
        refine Finset.sum_eq_zero ?_
        intro j hj
        exact hfreeze j ((mem_tailIndices_iff k j).mp hj) (by simp)
      have hhead_le :
          Finset.sum (headIndices k) (fun j ↦ p.2 j) ≤ b := by
        -- The signed balance reduces to the head-capacity bound once the tail sum vanishes.
        simpa [htail_zero] using hbalance
      calc
        ∑ j, p.2 j =
            Finset.sum (headIndices k) (fun j ↦ p.2 j) +
              Finset.sum (tailIndices k) (fun j ↦ p.2 j) := by
              simpa using hsplit_univ.symm
        _ = Finset.sum (headIndices k) (fun j ↦ p.2 j) := by simp [htail_zero]
        _ ≤ b := hhead_le
    · intro j
      by_cases hj : j.1 < k
      · -- On head coordinates the truncated capacities agree with the original capacities.
        simpa [hj] using hcap j
      · have hy_zero : p.2 j = 0 := by
          -- Tail coordinates are frozen to `0` at the base stage.
          exact hfreeze j (Nat.not_lt.mp hj) (by simp)
        -- On frozen tails the truncated right-hand side is also zero.
        simp [hj, hy_zero]
  · intro hp
    rcases (mem_single_node_flow_set_iff (fun j ↦ if j.1 < k then a j else 0) b p).mp hp with
      ⟨hx_bin, hy_nonneg, hsum, hcap⟩
    have htail_zero_point : ∀ j, k ≤ j.1 → p.2 j = 0 := by
      intro j htail
      have hle_zero : p.2 j ≤ 0 := by
        -- Tail capacities are zero in the truncated single-node owner.
        simpa [ite_eq_right (Nat.not_lt.mpr htail)] using hcap j
      exact le_antisymm hle_zero (hy_nonneg j)
    have hsplit_univ :
        Finset.sum (headIndices k) (fun j ↦ p.2 j) +
            Finset.sum (tailIndices k) (fun j ↦ p.2 j) =
          ∑ j, p.2 j := by
      -- Use the same head-tail partition of `Fin n` to recover the mixed balance inequality.
      simpa [headIndices, tailIndices, Nat.not_lt] using
        (Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ) (p := fun j : Fin n ↦ j.1 < k) (f := fun j ↦ p.2 j))
    have htail_zero_sum :
        Finset.sum (tailIndices k) (fun j ↦ p.2 j) = 0 := by
      -- The truncated single-node model forces every tail `y_j` to be zero.
      refine Finset.sum_eq_zero ?_
      intro j hj
      exact htail_zero_point j ((mem_tailIndices_iff k j).mp hj)
    have hhead_le :
        Finset.sum (headIndices k) (fun j ↦ p.2 j) ≤ b := by
      -- The total single-node capacity bound becomes the mixed head bound after removing zeros.
      calc
        Finset.sum (headIndices k) (fun j ↦ p.2 j) =
            ∑ j, p.2 j := by
              rw [← hsplit_univ, htail_zero_sum, add_zero]
        _ ≤ b := hsum
    refine ⟨(mem_flowSet_iff k b a p).mpr ?_, ?_⟩
    · refine ⟨hx_bin, hy_nonneg, ?_, ?_⟩
      · -- The mixed signed balance again reduces to the head bound because the tail sum is zero.
        simpa [htail_zero_sum] using hhead_le
      · intro j
        by_cases hj : j.1 < k
        · -- On the head coordinates the original and truncated capacities coincide.
          simpa [hj] using hcap j
        · have hy_zero : p.2 j = 0 := htail_zero_point j (Nat.not_lt.mp hj)
          have hx_nonneg : 0 ≤ p.1 j := by
            rcases hx_bin j with hzero | hone <;> linarith
          have hax_nonneg : 0 ≤ a j * p.1 j := mul_nonneg (ha_nonneg j) hx_nonneg
          -- Frozen tails satisfy the original upper bound because the right-hand side is
          -- nonnegative.
          simpa [hy_zero] using hax_nonneg
    · intro j htail hjS
      -- The zero-tail stage remembers exactly the tail coordinates forced to vanish.
      exact htail_zero_point j htail

/-- For a head cover of total capacity `b + lam`, the zero-tail stage value equals the
single-node flow-cover value with tail capacities truncated to zero. -/
theorem stageValue_empty_eq_flowCoverValue
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C : Finset (Fin n)) (lam : ℝ)
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hcover : C.sum a = b + lam)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    stageValue a C ∅ ∅ lam p =
      flow_cover_value (fun j ↦ if j.1 < k then a j else 0) b C p := by
  let a0 : Fin n → ℝ := fun j ↦ if j.1 < k then a j else 0
  have hcover0 : C.sum a0 = b + lam := by
    -- The truncated capacity function agrees with `a` on the cover `C`.
    calc
      C.sum a0 = C.sum a := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        simp [a0, hCsub hj]
      _ = b + lam := hcover
  have hpenalty :
      ∑ j ∈ C, max (a j - lam) 0 * (1 - p.1 j) =
        ∑ j ∈ C, max (a0 j - lam) 0 * (1 - p.1 j) := by
    -- The positive-part coefficients also agree on `C`.
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp [a0, hCsub hj]
  -- Expand the staged owner and then rewrite it to the canonical zero-lifted owner on `a0`.
  rw [stageValue_empty, hpenalty]
  symm
  simpa [a0] using flow_cover_value_eq_zero_lifted_value a0 b lam C hcover0 p

/-- Adding a new unlifted coordinate to the released set adds its contribution `-y_i`
to the stage value. -/
theorem stageValue_insert_released
    (a : Fin n → ℝ) (C S L : Finset (Fin n)) (lam : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ))
    {i : Fin n}
    (hiS : i ∉ S)
    (hiL : i ∉ L) :
    stageValue a C (insert i S) L lam p =
      stageValue a C S L lam p - p.2 i := by
  have hset : insert i S \ L = insert i (S \ L) := by
    ext j
    by_cases hji : j = i
    · subst hji
      simp [hiL]
    · simp [hji]
  have hi_not_mem : i ∉ S \ L := by
    simp [hiS]
  -- Split the released-tail sum at the new coordinate and rearrange the affine expression.
  rw [stageValue, stageValue, hset, Finset.sum_insert hi_not_mem]
  ring

/-- Once a released tail index is lifted, its staged contribution
changes from `-y_i` to `-λ x_i`. -/
theorem stageValue_insert_lifted
    (a : Fin n → ℝ) (C S L : Finset (Fin n)) (lam : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ))
    {i : Fin n}
    (hiS : i ∈ S)
    (hiL : i ∉ L) :
    stageValue a C S (insert i L) lam p =
      stageValue a C S L lam p + p.2 i - lam * p.1 i := by
  have hsplit_released :
      Finset.sum (S \ L) (fun j ↦ p.2 j) =
        p.2 i + Finset.sum (S \ insert i L) (fun j ↦ p.2 j) := by
    have hset : S \ L = insert i (S \ insert i L) := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp [hiS, hiL]
      · simp [hji]
    rw [hset]
    have hi_not_mem : i ∉ S \ insert i L := by
      simp
    rw [Finset.sum_insert hi_not_mem]
  have hsplit_L :
      Finset.sum (insert i L) (fun j ↦ lam * p.1 j) =
        lam * p.1 i + Finset.sum L (fun j ↦ lam * p.1 j) := by
    -- The lifted sum gains only the new `i`-coordinate.
    rw [Finset.sum_insert hiL]
  -- After isolating the old `-y_i` term and the new `-λ x_i` term, the stage update is linear.
  rw [stageValue, stageValue, hsplit_released, hsplit_L]
  ring

/-- Releasing and lifting a previously unreleased tail index changes
the staged value only by the selector term `-lam * x_i`. -/
theorem stageValue_insert_released_lifted
    (a : Fin n → ℝ) (C S L : Finset (Fin n)) (lam : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ))
    {i : Fin n}
    (hiS : i ∉ S)
    (hLsub : L ⊆ S) :
    stageValue a C (insert i S) (insert i L) lam p =
      stageValue a C S L lam p - lam * p.1 i := by
  have hiL : i ∉ L := fun hi ↦ hiS (hLsub hi)
  have hiInsert : i ∈ insert i S := Finset.mem_insert_self i S
  -- First expose the released flow term, then cancel it against the lifted update.
  rw [stageValue_insert_lifted a C (insert i S) L lam p hiInsert hiL]
  rw [stageValue_insert_released a C S L lam p hiS hiL]
  ring

/-- When the released set is the whole tail block, the stage value equals the full signed
lifted flow-cover value. -/
theorem stageValue_tail_eq_liftedValue
    (k : ℕ) (a : Fin n → ℝ) (C L : Finset (Fin n)) (lam : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    stageValue a C (tailIndices k) L lam p =
      liftedValue k a C L lam p := by
  -- The full released stage uses the same tail-complement owner as the target definition.
  rfl

/-- Once every tail index is released, the staged ambient set is the
original mixed integer set. -/
theorem stageSet_tail_eq_flowSet
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) :
    stageSet k b a (tailIndices k) =
      flowSet k b a := by
  ext p
  constructor
  · intro hp
    -- Forgetting the vacuous full-release freeze returns the original mixed feasibility.
    exact hp.1
  · intro hp
    refine (mem_stageSet_iff k b a (tailIndices k) p).mpr ?_
    refine ⟨hp, ?_⟩
    intro j htail hjS
    -- Every tail index already belongs to the full released set, so the freeze condition is
    -- vacuous here.
    exact False.elim (hjS ((mem_tailIndices_iff k j).2 htail))

/-- For nonnegative capacities and a head cover of total capacity `b + lam`, the zero-tail
stage face equals the single-node flow-cover face with tail capacities truncated to zero. -/
theorem stageFace_empty_eq_flowCoverFace
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C : Finset (Fin n)) (lam : ℝ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hcover : C.sum a = b + lam) :
    stageFace k b a C ∅ ∅ lam =
      flow_cover_face (fun j ↦ if j.1 < k then a j else 0) b C := by
  ext p
  -- Normalize the base-stage ambient set and the staged owner to the canonical flow-cover API.
  rw [mem_stageFace_iff, mem_flow_cover_face_iff,
    stageSet_empty_eq_singleNodeFlowSet k b a ha_nonneg,
    stageValue_empty_eq_flowCoverValue k b a C lam hCsub hcover]

/-- If every released coordinate has zero flow, the stage value with no lifted coordinates
equals the zero-tail stage value. -/
theorem stageValue_eq_empty_of_released_zero
    (a : Fin n → ℝ) (C S : Finset (Fin n)) (lam : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ))
    (hzero : ∀ j ∈ S, p.2 j = 0) :
    stageValue a C S ∅ lam p =
      stageValue a C ∅ ∅ lam p := by
  have hsumS : ∑ j ∈ S, p.2 j = 0 := by
    -- Every released coordinate contributes zero to the released-tail sum.
    refine Finset.sum_eq_zero ?_
    intro j hj
    exact hzero j hj
  -- Once the released-tail sum vanishes, the only surviving terms are the zero-tail ones.
  simp [stageValue, hsumS]

/-- The linear map evaluating the flow component at index `i`. -/
@[expose] def flowCoordinate
    (i : Fin n) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (LinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))

/-- The linear map evaluating the selector component at index `i`. -/
@[expose] def selectorCoordinate
    (i : Fin n) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
  (LinearMap.proj i).comp (LinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))

/-- The linear projection that replaces `x_i` by zero and leaves all
other coordinates unchanged. -/
@[expose] def zeroSelector
    (i : Fin n) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ]
      ((Fin n → ℝ) × (Fin n → ℝ)) :=
  LinearMap.id -
    (selectorCoordinate i).smulRight
      ((Pi.single i (1 : ℝ), 0) : (Fin n → ℝ) × (Fin n → ℝ))

/-- The zero-selector projection sets its chosen selector coordinate to
zero and preserves every other selector coordinate. -/
theorem zeroSelector_fst_apply
    (i j : Fin n)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    (zeroSelector i p).1 j = if j = i then 0 else p.1 j := by
  by_cases hji : j = i
  · subst hji
    simp [zeroSelector, selectorCoordinate]
  · simp [zeroSelector, selectorCoordinate, hji]

/-- The zero-selector projection leaves the entire flow block
unchanged. -/
theorem zeroSelector_snd_apply
    (i : Fin n)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    (zeroSelector i p).2 = p.2 := by
  -- The subtracted standard-basis vector has zero flow component.
  simp [zeroSelector, selectorCoordinate]

/-- The coordinate subspace in which flow vanishes at every unreleased tail coordinate. -/
@[expose] def stageCoordinateSubmodule
    (k : ℕ) (S : Finset (Fin n)) :
    Submodule ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
  ⨅ j, ⨅ (_ : k ≤ j.1 ∧ j ∉ S), LinearMap.ker (flowCoordinate j)

/-- Membership in the staged coordinate subspace is exactly vanishing
of every unreleased tail-flow coordinate. -/
theorem mem_stageCoordinateSubmodule_iff
    (k : ℕ) (S : Finset (Fin n))
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    p ∈ stageCoordinateSubmodule k S ↔
      ∀ j, k ≤ j.1 → j ∉ S → p.2 j = 0 := by
  -- Membership in the iterated infimum of coordinate kernels is pointwise vanishing.
  simp [stageCoordinateSubmodule, flowCoordinate]

/-- The linear part of the staged supporting functional. -/
@[expose] def stageLinearMap
    (a : Fin n → ℝ) (C S L : Finset (Fin n)) (lam : ℝ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
  { toFun := fun p ↦
      ((Finset.sum C fun j ↦ p.2 j) -
        (Finset.sum (S \ L) fun j ↦ p.2 j)) -
          (Finset.sum C fun j ↦ max (a j - lam) 0 * p.1 j) -
            (Finset.sum L fun j ↦ lam * p.1 j)
    map_add' p q := by
      -- Expanding the four sums shows that the staged linear part is additive.
      simp [Finset.sum_add_distrib, sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_add]
    map_smul' t p := by
      -- Push the scalar through each finite sum and factor the common multiplier.
      calc
        (((Finset.sum C fun j ↦ (t • p).2 j) -
              (Finset.sum (S \ L) fun j ↦ (t • p).2 j)) -
            (Finset.sum C fun j ↦ max (a j - lam) 0 * (t • p).1 j) -
              (Finset.sum L fun j ↦ lam * (t • p).1 j)) =
            (((Finset.sum C fun j ↦ t * p.2 j) -
                  (Finset.sum (S \ L) fun j ↦ t * p.2 j)) -
                (Finset.sum C fun j ↦ t * (max (a j - lam) 0 * p.1 j)) -
                  (Finset.sum L fun j ↦ t * (lam * p.1 j))) := by
              simp [Pi.smul_apply, mul_assoc, mul_left_comm, mul_comm]
        _ = ((t * ∑ j ∈ C, p.2 j) -
                (t * ∑ j ∈ S \ L, p.2 j)) -
              (t * ∑ j ∈ C, max (a j - lam) 0 * p.1 j) -
                (t * ∑ j ∈ L, lam * p.1 j) := by
                  simp [Finset.mul_sum, Finset.sum_mul, sub_eq_add_neg, mul_assoc]
        _ = t *
              (((Finset.sum C fun j ↦ p.2 j) -
                    (Finset.sum (S \ L) fun j ↦ p.2 j)) -
                  (Finset.sum C fun j ↦ max (a j - lam) 0 * p.1 j) -
                    (Finset.sum L fun j ↦ lam * p.1 j)) := by
              ring }

/-- The stage linear map sums the cover flow and subtracts the released unlifted flow, the
positive-part coefficient times each cover selector, and the excess times each lifted selector. -/
theorem stageLinearMap_apply
    (a : Fin n → ℝ) (C S L : Finset (Fin n)) (lam : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    stageLinearMap a C S L lam p =
      ((Finset.sum C fun j ↦ p.2 j) -
        (Finset.sum (S \ L) fun j ↦ p.2 j)) -
          (Finset.sum C fun j ↦ max (a j - lam) 0 * p.1 j) -
            (Finset.sum L fun j ↦ lam * p.1 j) := rfl

/-- The stage value is its linear part plus the sum of the positive-part cover coefficients. -/
theorem stageValue_eq_linear_add_constant
    (a : Fin n → ℝ) (C S L : Finset (Fin n)) (lam : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    stageValue a C S L lam p =
      stageLinearMap a C S L lam p +
        ∑ j ∈ C, max (a j - lam) 0 := by
  have hpenalty :
      ∑ j ∈ C, max (a j - lam) 0 * (1 - p.1 j) =
        (∑ j ∈ C, max (a j - lam) 0) -
          ∑ j ∈ C, max (a j - lam) 0 * p.1 j := by
    -- Split the positive-part penalty into its constant and linear pieces.
    calc
      ∑ j ∈ C, max (a j - lam) 0 * (1 - p.1 j) =
          ∑ j ∈ C, (max (a j - lam) 0 - max (a j - lam) 0 * p.1 j) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            ring
      _ = (∑ j ∈ C, max (a j - lam) 0) -
            ∑ j ∈ C, max (a j - lam) 0 * p.1 j := by
              rw [Finset.sum_sub_distrib]
  -- After expanding the penalty, only a constant remains outside the staged linear part.
  simp [stageValue, stageLinearMap, hpenalty]
  ring

/-- For nonnegative capacities and positive excess, the stage inequality holds on the
staged feasible set when the cover is in the head block, the released set is in the
tail block, and the lifted set is contained in the released set. -/
theorem stageValue_le_of_mem_stageSet
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S L : Finset (Fin n)) (lam : ℝ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hSsub : ∀ ⦃j : Fin n⦄, j ∈ S → k ≤ j.1)
    (hLsub : L ⊆ S)
    (hcover : C.sum a = b + lam)
    (hlam_pos : 0 < lam)
    {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ stageSet k b a S) :
    stageValue a C S L lam p ≤ b := by
  classical
  rcases (mem_stageSet_iff k b a S p).mp hp with ⟨hpMixed, hfreeze⟩
  rcases (mem_flowSet_iff k b a p).mp hpMixed with
    ⟨hxBinary, hyNonneg, hbalance, hcapacity⟩
  have hCsubset : C ⊆ headIndices k := by
    intro j hj
    exact (mem_headIndices_iff k j).2 (hCsub hj)
  have hSsubset : S ⊆ tailIndices k := by
    intro j hj
    exact (mem_tailIndices_iff k j).2 (hSsub hj)
  have hcoverTerm :
      ∀ j ∈ C,
        p.2 j + max (a j - lam) 0 * (1 - p.1 j) ≤ a j := by
    intro j hj
    rcases hxBinary j with hxZero | hxOne
    · have hyZero : p.2 j = 0 := by
        have hyLe : p.2 j ≤ 0 := by
          simpa [hxZero] using hcapacity j
        exact le_antisymm hyLe (hyNonneg j)
      have hmaxLe : max (a j - lam) 0 ≤ a j := by
        exact max_le (by linarith) (ha_nonneg j)
      simpa [hxZero, hyZero] using hmaxLe
    · simpa [hxOne] using hcapacity j
  have hcoverSum :
      (∑ j ∈ C, p.2 j) +
          ∑ j ∈ C, max (a j - lam) 0 * (1 - p.1 j) ≤
        C.sum a := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hcoverTerm
  by_cases hactive : ∃ i ∈ L, p.1 i = 1
  · rcases hactive with ⟨i, hiL, hxi⟩
    have hxNonneg : ∀ j ∈ L, 0 ≤ p.1 j := by
      intro j hj
      rcases hxBinary j with hxZero | hxOne
      · simp [hxZero]
      · simp [hxOne]
    have hliftedLower : lam ≤ ∑ j ∈ L, lam * p.1 j := by
      have htermNonneg : ∀ j ∈ L, 0 ≤ lam * p.1 j := by
        intro j hj
        exact mul_nonneg hlam_pos.le (hxNonneg j hj)
      calc
        lam = lam * p.1 i := by rw [hxi, mul_one]
        _ ≤ ∑ j ∈ L, lam * p.1 j := by
          exact Finset.single_le_sum htermNonneg hiL
    have hreleasedNonneg : 0 ≤ ∑ j ∈ S \ L, p.2 j := by
      exact Finset.sum_nonneg fun j hj ↦ hyNonneg j
    -- An active lifted selector pays at least one full `lam`; the remaining cover terms are
    -- bounded by the total cover capacity `b + lam`.
    rw [stageValue]
    linarith [hcoverSum]
  · have hxLiftedZero : ∀ j ∈ L, p.1 j = 0 := by
      intro j hj
      rcases hxBinary j with hxZero | hxOne
      · exact hxZero
      · exact False.elim (hactive ⟨j, hj, hxOne⟩)
    have hyLiftedZero : ∀ j ∈ L, p.2 j = 0 := by
      intro j hj
      have hyLe : p.2 j ≤ 0 := by
        simpa [hxLiftedZero j hj] using hcapacity j
      exact le_antisymm hyLe (hyNonneg j)
    have htailSum :
        ∑ j ∈ S \ L, p.2 j =
          ∑ j ∈ tailIndices k, p.2 j := by
      refine Finset.sum_subset ?_ ?_
      · intro j hj
        exact hSsubset (Finset.mem_sdiff.mp hj).1
      · intro j hjTail hjNotReleased
        by_cases hjS : j ∈ S
        · have hjL : j ∈ L := by
            by_contra hjNotL
            exact hjNotReleased (Finset.mem_sdiff.mpr ⟨hjS, hjNotL⟩)
          exact hyLiftedZero j hjL
        · exact hfreeze j ((mem_tailIndices_iff k j).mp hjTail) hjS
    have hcoverBalance :
        (∑ j ∈ C, p.2 j) - ∑ j ∈ S \ L, p.2 j ≤ b := by
      have hheadOutsideNonneg :
          0 ≤ ∑ j ∈ headIndices k \ C, p.2 j := by
        exact Finset.sum_nonneg fun j hj ↦ hyNonneg j
      have hheadSplit :
          ∑ j ∈ headIndices k, p.2 j =
            (∑ j ∈ C, p.2 j) +
              ∑ j ∈ headIndices k \ C, p.2 j := by
        simpa [add_comm] using
          (Finset.sum_sdiff
            (s₁ := C)
            (s₂ := headIndices k)
            (f := fun j ↦ p.2 j)
            hCsubset).symm
      rw [hheadSplit, ← htailSum] at hbalance
      linarith
    let M : Finset (Fin n) := C.filter (fun j ↦ p.1 j = 0)
    have hpenaltyEq :
        ∑ j ∈ C, max (a j - lam) 0 * (1 - p.1 j) =
          ∑ j ∈ M, max (a j - lam) 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro j hj
      rcases hxBinary j with hxZero | hxOne
      · simp [hxZero]
      · simp [hxOne]
    have hweightedEq :
        ∑ j ∈ C, a j * p.1 j = C.sum a - M.sum a := by
      have hsplit :
          C.sum a = M.sum a + (C.filter (fun j ↦ p.1 j ≠ 0)).sum a := by
        simpa [M, add_comm, add_left_comm, add_assoc] using
          (Finset.sum_filter_add_sum_filter_not
            (s := C) (p := fun j ↦ p.1 j = 0) a).symm
      calc
        ∑ j ∈ C, a j * p.1 j = (C.filter (fun j ↦ p.1 j ≠ 0)).sum a := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl ?_
          intro j hj
          rcases hxBinary j with hxZero | hxOne
          · simp [hxZero]
          · simp [hxOne]
        _ = C.sum a - M.sum a := by linarith
    have hflowLeGap :
        (∑ j ∈ C, p.2 j) - ∑ j ∈ S \ L, p.2 j ≤
          b - max (M.sum a - lam) 0 := by
      have hcapacityBound :
          (∑ j ∈ C, p.2 j) - ∑ j ∈ S \ L, p.2 j ≤
            b - (M.sum a - lam) := by
        have hreleasedNonneg : 0 ≤ ∑ j ∈ S \ L, p.2 j := by
          exact Finset.sum_nonneg fun j hj ↦ hyNonneg j
        have hsumCap : ∑ j ∈ C, p.2 j ≤ ∑ j ∈ C, a j * p.1 j := by
          exact Finset.sum_le_sum fun j hj ↦ hcapacity j
        calc
          (∑ j ∈ C, p.2 j) - ∑ j ∈ S \ L, p.2 j ≤
              (∑ j ∈ C, a j * p.1 j) - ∑ j ∈ S \ L, p.2 j := by
                exact sub_le_sub_right hsumCap _
          _ ≤ ∑ j ∈ C, a j * p.1 j := by linarith
          _ = b - (M.sum a - lam) := by
                rw [hweightedEq, hcover]
                ring
      by_cases hgap : 0 ≤ M.sum a - lam
      · rwa [max_eq_left hgap]
      · rw [max_eq_right (le_of_not_ge hgap)]
        simpa using hcoverBalance
    have hpenaltyLe :
        ∑ j ∈ M, max (a j - lam) 0 ≤ max (M.sum a - lam) 0 :=
      coverPenalty_le_missingGap a lam M ha_nonneg hlam_pos
    have hliftedSumZero : ∑ j ∈ L, lam * p.1 j = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      simp [hxLiftedZero j hj]
    -- With no active lifted selector, all lifted flows vanish and the ordinary flow-cover
    -- missing-set estimate combines with the signed-balance bound.
    rw [stageValue, hpenaltyEq, hliftedSumZero]
    linarith

/-- For nonnegative capacities and positive excess, the stage inequality holds throughout
the real convex hull of the staged feasible set when the cover lies in the head block,
the released set lies in the tail block, and the lifted set lies in the released set. -/
theorem stageValue_le_of_mem_convexHull
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S L : Finset (Fin n)) (lam : ℝ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hSsub : ∀ ⦃j : Fin n⦄, j ∈ S → k ≤ j.1)
    (hLsub : L ⊆ S)
    (hcover : C.sum a = b + lam)
    (hlam_pos : 0 < lam)
    {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ convexHull ℝ (stageSet k b a S)) :
    stageValue a C S L lam p ≤ b := by
  let A := stageLinearMap a C S L lam
  let c : ℝ := ∑ j ∈ C, max (a j - lam) 0
  let H : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {q | A q ≤ b - c}
  have hsplit :
      ∀ q : (Fin n → ℝ) × (Fin n → ℝ),
        stageValue a C S L lam q = A q + c := by
    intro q
    simpa [A, c] using stageValue_eq_linear_add_constant a C S L lam q
  have hconvex : Convex ℝ H := by
    simpa [H] using convex_halfSpace_le A.isLinear (b - c)
  have hsubset : stageSet k b a S ⊆ H := by
    intro q hq
    have hqValid :=
      stageValue_le_of_mem_stageSet
        k b a C S L lam ha_nonneg hCsub hSsub hLsub hcover hlam_pos hq
    have hqSplit := hsplit q
    dsimp [H]
    linarith
  have hpH : p ∈ H := convexHull_min hsubset hconvex hp
  have hpSplit := hsplit p
  dsimp [H] at hpH
  linarith

/-- The origin belongs to every staged mixed-integer set when `b` is
nonnegative. -/
theorem zero_mem_stageSet
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n))
    (hb_nonneg : 0 ≤ b) :
    ((0, 0) : (Fin n → ℝ) × (Fin n → ℝ)) ∈ stageSet k b a S := by
  -- All flow coordinates vanish, so the mixed constraints and every stage freeze are immediate.
  rw [mem_stageSet_iff, mem_flowSet_iff]
  simp [hb_nonneg]

/-- Every selector standard-basis point belongs to every staged set
when capacities are nonnegative and `b` is nonnegative. -/
theorem selectorBasisPoint_mem_stageSet
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n))
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hb_nonneg : 0 ≤ b)
    (i : Fin n) :
    ((Pi.single i (1 : ℝ), 0) : (Fin n → ℝ) × (Fin n → ℝ)) ∈
      stageSet k b a S := by
  rw [mem_stageSet_iff, mem_flowSet_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [Pi.single_eq_of_ne hji]
  · simp
  · simpa using hb_nonneg
  · intro j
    by_cases hji : j = i
    · change 0 ≤ a j * (Pi.single i (1 : ℝ) : Fin n → ℝ) j
      rw [hji, Pi.single_eq_same, mul_one]
      exact ha_nonneg i
    · simp [Pi.single_eq_of_ne hji]
  · intro j hjTail hjS
    simp

/-- With positive budget and capacities, turning on a single head or released tail selector
and sending flow `min (a i) b` along that coordinate gives a feasible stage point. -/
theorem flowBasisPoint_mem_stageSet
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n))
    (hb : 0 < b)
    (ha : ∀ j, 0 < a j)
    (hSsub : ∀ ⦃j : Fin n⦄, j ∈ S → k ≤ j.1)
    (i : Fin n)
    (hiAllowed : i.1 < k ∨ i ∈ S) :
    let t := min (a i) b
    ((Pi.single i (1 : ℝ), Pi.single i t) :
        (Fin n → ℝ) × (Fin n → ℝ)) ∈ stageSet k b a S := by
  let t : ℝ := min (a i) b
  have ht_pos : 0 < t := lt_min (ha i) hb
  have ht_nonneg : 0 ≤ t := ht_pos.le
  have ht_le_ai : t ≤ a i := min_le_left _ _
  have ht_le_b : t ≤ b := min_le_right _ _
  have hpMixed :
      ((Pi.single i (1 : ℝ), Pi.single i t) :
          (Fin n → ℝ) × (Fin n → ℝ)) ∈
        flowSet k b a := by
    rw [mem_flowSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hji : j = i
      · subst hji
        simp
      · simp [Pi.single_eq_of_ne hji]
    · intro j
      by_cases hji : j = i
      · subst hji
        simpa using ht_nonneg
      · simp [Pi.single_eq_of_ne hji]
    · rcases hiAllowed with hiHead | hiS
      · have hiHeadMem : i ∈ headIndices k :=
          (mem_headIndices_iff k i).2 hiHead
        have hiNotTail : i ∉ tailIndices k := by
          intro hiTail
          exact not_le_of_gt hiHead ((mem_tailIndices_iff k i).mp hiTail)
        simpa [Finset.sum_ite_irrel, Pi.single_apply, hiHeadMem, hiNotTail] using ht_le_b
      · have hiTail : k ≤ i.1 := hSsub hiS
        have hiTailMem : i ∈ tailIndices k :=
          (mem_tailIndices_iff k i).2 hiTail
        have hiNotHead : i ∉ headIndices k := by
          intro hiHead
          exact not_le_of_gt ((mem_headIndices_iff k i).mp hiHead) hiTail
        have hneg : -t ≤ b := by linarith
        simpa [Finset.sum_ite_irrel, Pi.single_apply, hiTailMem, hiNotHead] using hneg
    · intro j
      by_cases hji : j = i
      · subst hji
        simpa using ht_le_ai
      · simp [Pi.single_eq_of_ne hji, ha j]
  refine (mem_stageSet_iff k b a S _).mpr ⟨hpMixed, ?_⟩
  intro j hjTail hjNotS
  have hji : j ≠ i := by
    intro hEq
    subst hEq
    rcases hiAllowed with hiHead | hiS
    · exact not_le_of_gt hiHead hjTail
    · exact hjNotS hiS
  -- Only the allowed coordinate `i` carries flow, so every unreleased tail remains frozen.
  simp [Pi.single_eq_of_ne hji]

/-- If an unreleased tail coordinate is projected to `x_i = 0`, a
staged mixed-integer generator remains in the same staged set. -/
theorem zeroSelector_mem_stageSet
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n))
    {i : Fin n}
    (hiS : i ∉ S)
    (hiTail : k ≤ i.1)
    {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ stageSet k b a S) :
    zeroSelector i p ∈ stageSet k b a S := by
  rcases (mem_stageSet_iff k b a S p).mp hp with ⟨hpMixed, hfreeze⟩
  rcases (mem_flowSet_iff k b a p).mp hpMixed with
    ⟨hxBinary, hyNonneg, hbalance, hcapacity⟩
  have hyiZero : p.2 i = 0 := hfreeze i hiTail hiS
  refine (mem_stageSet_iff k b a S _).mpr ⟨?_, ?_⟩
  · refine (mem_flowSet_iff k b a _).mpr ⟨?_, ?_, ?_, ?_⟩
    · intro j
      rw [zeroSelector_fst_apply]
      by_cases hji : j = i
      · simp [hji]
      · simpa [hji] using hxBinary j
    · intro j
      rw [zeroSelector_snd_apply]
      exact hyNonneg j
    · simpa [zeroSelector_snd_apply] using hbalance
    · intro j
      rw [zeroSelector_snd_apply,
        zeroSelector_fst_apply]
      by_cases hji : j = i
      · subst hji
        simp [hyiZero]
      · simpa [hji] using hcapacity j
  · intro j hjTail hjNotS
    rw [zeroSelector_snd_apply]
    exact hfreeze j hjTail hjNotS

/-- Projecting an unreleased tail selector to zero maps the staged
convex hull into itself. -/
theorem zeroSelector_mem_convexHull
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n))
    {i : Fin n}
    (hiS : i ∉ S)
    (hiTail : k ≤ i.1)
    {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ convexHull ℝ (stageSet k b a S)) :
    zeroSelector i p ∈
      convexHull ℝ (stageSet k b a S) := by
  let R := zeroSelector (n := n) i
  let P : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    convexHull ℝ (stageSet k b a S)
  have hpreimageConvex : Convex ℝ (R ⁻¹' P) := by
    exact (convex_convexHull ℝ (stageSet k b a S)).linear_preimage R
  have hgenerators : stageSet k b a S ⊆ R ⁻¹' P := by
    intro q hq
    exact subset_convexHull ℝ _
      (zeroSelector_mem_stageSet k b a S hiS hiTail hq)
  exact convexHull_min hgenerators hpreimageConvex hp

/-- Before an index is released, zeroing its selector leaves the staged
value unchanged. -/
theorem stageValue_zeroSelector
    (k : ℕ) (a : Fin n → ℝ) (C S L : Finset (Fin n)) (lam : ℝ)
    {i : Fin n}
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hLsub : L ⊆ S)
    (hiS : i ∉ S)
    (hiTail : k ≤ i.1)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    stageValue a C S L lam (zeroSelector i p) =
      stageValue a C S L lam p := by
  have hiC : i ∉ C := by
    intro hiC
    exact not_le_of_gt (hCsub hiC) hiTail
  have hiL : i ∉ L := fun hiL ↦ hiS (hLsub hiL)
  have hcoverPenalty :
      ∑ j ∈ C,
          max (a j - lam) 0 * (1 - (zeroSelector i p).1 j) =
        ∑ j ∈ C, max (a j - lam) 0 * (1 - p.1 j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [zeroSelector_fst_apply]
    have hji : j ≠ i := fun hEq ↦ hiC (hEq ▸ hj)
    simp [hji]
  have hlifted :
      ∑ j ∈ L, lam * (zeroSelector i p).1 j =
        ∑ j ∈ L, lam * p.1 j := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [zeroSelector_fst_apply]
    have hji : j ≠ i := fun hEq ↦ hiL (hEq ▸ hj)
    simp [hji]
  -- The flow block is fixed, and neither selector sum is supported at the unreleased index.
  rw [stageValue, stageValue,
    zeroSelector_snd_apply, hcoverPenalty, hlifted]

/-- Zeroing an unreleased tail selector sends every old staged-face
point into its `x_i = 0` slice. -/
theorem zeroSelector_mem_stageFace_slice
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S L : Finset (Fin n)) (lam : ℝ)
    (hCsub : ∀ ⦃j : Fin n⦄, j ∈ C → j.1 < k)
    (hLsub : L ⊆ S)
    {i : Fin n}
    (hiS : i ∉ S)
    (hiTail : k ≤ i.1)
    {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ stageFace k b a C S L lam) :
    zeroSelector i p ∈ stageFace k b a C S L lam ∩
      {q | q.1 i = 0} := by
  rcases (mem_stageFace_iff k b a C S L lam p).mp hp with ⟨hpP, hpEq⟩
  refine ⟨(mem_stageFace_iff k b a C S L lam _ |>.2 ⟨?_, ?_⟩), ?_⟩
  · exact zeroSelector_mem_convexHull k b a S hiS hiTail hpP
  · rw [stageValue_zeroSelector k a C S L lam hCsub hLsub hiS hiTail p]
    exact hpEq
  · simp [zeroSelector_fst_apply]

/-- For nonnegative budget and capacities, the all-one selector with zero flow is feasible at
every stage. -/
theorem allSelectorsOne_zeroFlow_mem_stageSet
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n))
    (hb_nonneg : 0 ≤ b)
    (ha_nonneg : ∀ j, 0 ≤ a j) :
    ((fun _ ↦ (1 : ℝ)), fun _ ↦ (0 : ℝ)) ∈ stageSet k b a S := by
  rw [mem_stageSet_iff, mem_flowSet_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    exact Or.inr rfl
  · simp
  · simpa using hb_nonneg
  · intro j
    simpa using ha_nonneg j
  · intro j hjTail hjS
    rfl

/-- Before releasing a new tail coordinate `i`, the stage hull equals the `y_i = 0`
slice of the stage hull after release. -/
theorem stageHull_eq_insert_released_inter_zero
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) (S : Finset (Fin n))
    {i : Fin n}
    (hiS : i ∉ S)
    (htail : k ≤ i.1) :
    convexHull ℝ (stageSet k b a S) =
      convexHull ℝ (stageSet k b a (insert i S)) ∩ {p | p.2 i = 0} := by
  let yi : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℝ := -flowCoordinate i
  have hslice_eq :
      yi ⁻¹' ({0} : Set ℝ) = {p | p.2 i = 0} := by
    ext p
    -- The zero hyperplane for `-y_i` is exactly the slice `y_i = 0`.
    simp [yi, flowCoordinate]
  have hsubset_half :
      stageSet k b a (insert i S) ⊆ yi ⁻¹' Set.Iic (0 : ℝ) := by
    intro p hp
    rcases (mem_stageSet_iff k b a (insert i S) p).mp hp with ⟨hpT, _⟩
    rcases (mem_flowSet_iff k b a p).mp hpT with
      ⟨_, hy_nonneg, _, _⟩
    -- New-stage points still satisfy the ambient nonnegativity `0 ≤ y_i`.
    change -p.2 i ≤ 0
    linarith [hy_nonneg i]
  have hstage_eq :
      stageSet k b a S =
        stageSet k b a (insert i S) ∩ {p | p.2 i = 0} := by
    ext p
    constructor
    · intro hp
      rcases (mem_stageSet_iff k b a S p).mp hp with ⟨hpT, hfreeze⟩
      refine ⟨(mem_stageSet_iff k b a (insert i S) p).mpr ⟨hpT, ?_⟩, ?_⟩
      · intro j hjtail hjNotInsert
        -- Any coordinate frozen before release stays frozen after release unless it is `i`,
        -- which cannot happen under `j ∉ insert i S`.
        have hjInfo : j ≠ i ∧ j ∉ S := by
          simpa using hjNotInsert
        exact hfreeze j hjtail hjInfo.2
      · -- The old stage also freezes the newly released tail coordinate.
        exact hfreeze i htail hiS
    · rintro ⟨hpInsert, hzero⟩
      rcases (mem_stageSet_iff k b a (insert i S) p).mp hpInsert with
        ⟨hpT, hfreezeInsert⟩
      refine (mem_stageSet_iff k b a S p).mpr ⟨hpT, ?_⟩
      intro j hjtail hjNotS
      by_cases hji : j = i
      · -- The zero-slice condition restores the old freeze at the newly released coordinate.
        subst hji
        exact hzero
      · -- All other unreleased tails are still frozen by the larger stage owner.
        exact hfreezeInsert j hjtail (by simp [hji, hjNotS])
  calc
    convexHull ℝ (stageSet k b a S) =
        convexHull ℝ
          (stageSet k b a (insert i S) ∩ yi ⁻¹' ({0} : Set ℝ)) := by
            rw [hstage_eq, hslice_eq]
    _ = convexHull ℝ (stageSet k b a (insert i S)) ∩ yi ⁻¹' ({0} : Set ℝ) := by
          exact (convexHull_inter_hyperplane_eq
            (stageSet k b a (insert i S))
            yi
            0
            hsubset_half).symm
    _ = convexHull ℝ (stageSet k b a (insert i S)) ∩ {p | p.2 i = 0} := by
          rw [hslice_eq]

/-- With no lifted coordinates, the old stage face is the zero-flow slice at the newly
released tail coordinate of the next stage face. -/
theorem stageFace_eq_insert_released_inter_zero
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C S : Finset (Fin n)) (lam : ℝ)
    {i : Fin n}
    (hiS : i ∉ S)
    (htail : k ≤ i.1) :
    stageFace k b a C S ∅ lam =
      stageFace k b a C (insert i S) ∅ lam ∩ {p | p.2 i = 0} := by
  ext p
  constructor
  · intro hp
    rcases (mem_stageFace_iff k b a C S ∅ lam p).mp hp with ⟨hpConv, hpEq⟩
    have hpSlice :
        p ∈ convexHull ℝ (stageSet k b a (insert i S)) ∩ {p | p.2 i = 0} := by
      simpa [stageHull_eq_insert_released_inter_zero k b a S hiS htail] using hpConv
    have hpZeroEq : p.2 i = 0 := by
      simpa using hpSlice.2
    refine ⟨(mem_stageFace_iff k b a C (insert i S) ∅ lam p).mpr ⟨hpSlice.1, ?_⟩,
      hpSlice.2⟩
    -- On the zero slice, releasing `i` does not change the staged value.
    have hsame :
        stageValue a C (insert i S) ∅ lam p =
          stageValue a C S ∅ lam p := by
      calc
        stageValue a C (insert i S) ∅ lam p =
            stageValue a C S ∅ lam p - p.2 i := by
              exact stageValue_insert_released a C S ∅ lam p hiS (by simp)
        _ = stageValue a C S ∅ lam p := by simp [hpZeroEq]
    rw [hsame, hpEq]
  · rintro ⟨hp, hpZero⟩
    rcases (mem_stageFace_iff k b a C (insert i S) ∅ lam p).mp hp with
      ⟨hpConvInsert, hpEqInsert⟩
    have hpZeroEq : p.2 i = 0 := by
      simpa using hpZero
    have hpConv :
        p ∈ convexHull ℝ (stageSet k b a S) := by
      have hpSlice :
          p ∈ convexHull ℝ (stageSet k b a (insert i S)) ∩ {p | p.2 i = 0} :=
        ⟨hpConvInsert, hpZero⟩
      simpa [stageHull_eq_insert_released_inter_zero k b a S hiS htail] using hpSlice
    have hpEq :
        stageValue a C S ∅ lam p = b := by
      -- The same zero-slice rewrite now transports the equality back to the old stage.
      have hrewrite :=
        stageValue_insert_released a C S ∅ lam p hiS (by simp)
      have hsame :
          stageValue a C (insert i S) ∅ lam p =
            stageValue a C S ∅ lam p := by
        calc
          stageValue a C (insert i S) ∅ lam p =
              stageValue a C S ∅ lam p - p.2 i := hrewrite
          _ = stageValue a C S ∅ lam p := by simp [hpZeroEq]
      rw [hsame] at hpEqInsert
      exact hpEqInsert
    exact (mem_stageFace_iff k b a C S ∅ lam p).mpr ⟨hpConv, hpEq⟩

/-- The equality locus at `b` of the lifted flow-cover inequality in the convex hull of the
signed mixed-integer flow set. -/
@[expose] def liftedFace
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) (C L : Finset (Fin n)) (lam : ℝ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p |
    p ∈ convexHull ℝ (flowSet k b a) ∧
      liftedValue k a C L lam p = b}

/-- Membership in the lifted face means belonging to the signed feasible set's convex hull
and attaining equality in the lifted inequality. -/
theorem mem_liftedFace_iff
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ) (C L : Finset (Fin n)) (lam : ℝ)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    p ∈ liftedFace k b a C L lam ↔
      p ∈ convexHull ℝ (flowSet k b a) ∧
        liftedValue k a C L lam p = b := by
  -- The face owner is defined as this equality slice inside `conv(T)`.
  rfl

/-- When all tail coordinates are released, the stage equality locus is the full signed
lifted flow-cover face. -/
theorem stageFace_tail_eq_liftedFace
    (k : ℕ) (b : ℝ) (a : Fin n → ℝ)
    (C L : Finset (Fin n)) (lam : ℝ) :
    stageFace k b a C (tailIndices k) L lam =
      liftedFace k b a C L lam := by
  ext p
  -- Rewrite both face owners through the fully released ambient set and staged value.
  rw [mem_stageFace_iff, mem_liftedFace_iff,
    stageSet_tail_eq_flowSet, stageValue_tail_eq_liftedValue]

end SignedFlowCover
