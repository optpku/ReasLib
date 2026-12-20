/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import ReasLib.Data.ENNReal.RatioProduct
import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted Pólya urns

The next color is drawn with probability proportional to the weight assigned
to its count in the draw history. The module expresses the draw rule through
finite prefix events and computes the probabilities of monochromatic runs
following a prefix. If the weights are strictly positive and the sum of their
reciprocals diverges, each color is drawn infinitely often almost surely.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

noncomputable section

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

namespace WeightedPolyaUrn

/-- The cylinder event that the first `n` weighted-urn draws match the prescribed Boolean prefix
`x`, with `true` encoding black and `false` encoding red. -/
@[expose] def prefixEvent (X : ℕ → Ω → Bool) {n : ℕ} (x : Fin n → Bool) : Set Ω :=
  {ω | ∀ i : Fin n, X i ω = x i}

/-- The number of black draws in the Boolean prefix `x`. -/
@[expose] def blackCount {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = true).card

/-- A prefix cylinder is measurable once each coordinate of the
underlying Boolean process is measurable. -/
theorem measurableSet_prefixEvent
    {X : ℕ → Ω → Bool} (hX : ∀ n : ℕ, Measurable (X n)) {n : ℕ} (x : Fin n → Bool) :
    MeasurableSet (prefixEvent X x) := by
  -- Proof comment: rewrite the prefix cylinder as the intersection of the measurable coordinate
  -- fibers `{ω | X i ω = x i}`.
  have hset :
      {ω | ∀ i : Fin n, X i ω = x i} = ⋂ i : Fin n, {ω | X i ω = x i} := by
    ext ω
    simp
  rw [prefixEvent, hset]
  exact MeasurableSet.iInter fun i : Fin n ↦
    (hX i) (measurableSet_singleton (x i))

omit [MeasurableSpace Ω] in
/-- Adjoining one last Boolean value to a prefix cylinder means
intersecting with the corresponding next-coordinate event. -/
theorem prefixEvent_snoc
    {X : ℕ → Ω → Bool} {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    prefixEvent X (Fin.snoc x b) =
      prefixEvent X x ∩ {ω | X n ω = b} := by
  -- Proof comment: split the `Fin (n + 1)` quantifier into the old prefix coordinates and the
  -- last coordinate.
  ext ω
  simp [prefixEvent, Fin.forall_iff_castSucc, and_comm]

/-- The black-prefix count is the sum of the `0/1` indicators of the
black entries in the prefix. -/
theorem blackCount_eq_sum_indicator
    {n : ℕ} (x : Fin n → Bool) :
    blackCount x = ∑ i : Fin n, if x i = true then 1 else 0 := by
  classical
  -- Proof comment: filtering `Finset.univ` by the black coordinates is equivalent to summing the
  -- associated indicator function.
  simp [blackCount]

/-- Appending a black draw increments the black-prefix count by `1`. -/
theorem blackCount_snoc_true
    {n : ℕ} (x : Fin n → Bool) :
    blackCount (Fin.snoc x true) = blackCount x + 1 := by
  -- Proof comment: split the successor-index sum into the old coordinates and the last one.
  rw [blackCount_eq_sum_indicator, blackCount_eq_sum_indicator, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last, add_comm]

/-- Appending a red draw leaves the black-prefix count unchanged. -/
theorem blackCount_snoc_false
    {n : ℕ} (x : Fin n → Bool) :
    blackCount (Fin.snoc x false) = blackCount x := by
  -- Proof comment: the last Boolean indicator vanishes when the appended color is red.
  rw [blackCount_eq_sum_indicator, blackCount_eq_sum_indicator, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last, add_comm]

/-- A Boolean prefix can contain at most `n` black entries. -/
theorem blackCount_le
    {n : ℕ} (x : Fin n → Bool) :
    blackCount x ≤ n := by
  classical
  -- Proof comment: the filtered set of black indices is a subset of the full `Fin n`.
  simpa [blackCount] using
    (Finset.card_filter_le (s := Finset.univ) (p := fun i : Fin n ↦ x i = true))

end WeightedPolyaUrn

/-- A measurable two-color Pólya urn with weights `w` has a one-step black-cylinder mass
given by the prefix mass times the weight of the black count divided by the sum of the
weights of the two color counts. -/
@[expose] def IsWeightedPolyaUrn
    (μ : Measure Ω) (w : ℕ → NNReal) (X : ℕ → Ω → Bool) : Prop :=
  (∀ n : ℕ, Measurable (X n)) ∧
    ∀ ⦃n : ℕ⦄ (x : Fin n → Bool),
      let ℓ := WeightedPolyaUrn.blackCount x
      μ (WeightedPolyaUrn.prefixEvent X x ∩ {ω | X n ω = true}) =
        (((w ℓ) / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) * μ (WeightedPolyaUrn.prefixEvent X x)

namespace IsWeightedPolyaUrn

open WeightedPolyaUrn

variable {μ : Measure Ω} {w : ℕ → NNReal} {X : ℕ → Ω → Bool}

/-- Every coordinate of a generalized weighted Pólya-urn draw sequence is measurable. -/
theorem measurable
    (hX : IsWeightedPolyaUrn μ w X) (n : ℕ) :
    Measurable (X n) :=
  hX.1 n

/-- The defining one-step black-cylinder formula of a generalized weighted Pólya urn. -/
theorem prefixEvent_inter_true_eq
    (hX : IsWeightedPolyaUrn μ w X) {n : ℕ} (x : Fin n → Bool) :
    let ℓ := blackCount x
    μ (prefixEvent X x ∩ {ω | X n ω = true}) =
      (((w ℓ) / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) * μ (prefixEvent X x) :=
  hX.2 x

/-- For a weighted Pólya urn with finite measure and positive weights, the one-step
red-cylinder mass is the prefix mass times the weight of the red count divided by the sum
of the weights of the two color counts. -/
theorem prefixEvent_inter_false_eq
    [IsFiniteMeasure μ] (hX : IsWeightedPolyaUrn μ w X) (hw_pos : ∀ n : ℕ, 0 < w n)
    {n : ℕ} (x : Fin n → Bool) :
    μ (prefixEvent X x ∩ {ω | X n ω = false}) =
      (((w (n - blackCount x)) /
          (w (blackCount x) + w (n - blackCount x)) : NNReal) : ℝ≥0∞) *
        μ (prefixEvent X x) := by
  set ℓ : ℕ := blackCount x
  set prefixCylinder : Set Ω := prefixEvent X x
  set truePart : Set Ω := prefixCylinder ∩ {ω | X n ω = true}
  set falsePart : Set Ω := prefixCylinder ∩ {ω | X n ω = false}
  have hprefix_meas : MeasurableSet prefixCylinder :=
    measurableSet_prefixEvent hX.measurable x
  have hfalse_meas : MeasurableSet falsePart := by
    -- Proof comment: the red branch is the prefix cylinder intersected with the measurable
    -- one-step fiber `{ω | X n ω = false}`.
    exact hprefix_meas.inter ((hX.measurable n) (measurableSet_singleton false))
  have hUnion : truePart ∪ falsePart = prefixCylinder := by
    -- Proof comment: on the next draw, the Boolean-valued process must choose either `true`
    -- or `false`.
    ext ω
    by_cases hω : X n ω = true
    · simp [truePart, falsePart, prefixCylinder, hω]
    · have hω' : X n ω = false := by
        cases hXn : X n ω <;> simp_all
      simp [truePart, falsePart, prefixCylinder, hω']
  have hDisj : Disjoint truePart falsePart := by
    -- Proof comment: the next draw cannot simultaneously be `true` and `false`.
    refine Set.disjoint_left.2 ?_
    intro ω hω_true hω_false
    have htf : true = false := hω_true.2.symm.trans hω_false.2
    cases htf
  have hsum :
      μ prefixCylinder = μ truePart + μ falsePart := by
    -- Proof comment: the prefix mass splits as the sum of the two disjoint next-step branches.
    rw [← hUnion]
    exact measure_union hDisj hfalse_meas
  have htrue :
      μ truePart =
        (((w ℓ) / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) * μ prefixCylinder := by
    -- Proof comment: the `true` branch is the defining owner formula.
    simpa [truePart, prefixCylinder, ℓ] using hX.prefixEvent_inter_true_eq x
  have hden_pos : 0 < w ℓ + w (n - ℓ) := by
    exact add_pos (hw_pos ℓ) (hw_pos (n - ℓ))
  have hden_ne : w ℓ + w (n - ℓ) ≠ 0 := ne_of_gt hden_pos
  have hratio_nn :
      w ℓ / (w ℓ + w (n - ℓ)) + w (n - ℓ) / (w ℓ + w (n - ℓ)) = 1 := by
    -- Proof comment: the two complementary branch ratios add up to `1`.
    rw [← add_div]
    simp [hden_ne]
  have hratio :
      (((w ℓ / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) +
          ((w (n - ℓ) / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞)) = 1 := by
    exact_mod_cast hratio_nn
  have hfactor :
      μ prefixCylinder =
        (((w ℓ / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) * μ prefixCylinder +
          ((w (n - ℓ) / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) * μ prefixCylinder) := by
    -- Proof comment: multiplying the ratio identity by the common prefix mass reconstructs the
    -- total cylinder measure.
    calc
      μ prefixCylinder = (1 : ℝ≥0∞) * μ prefixCylinder := by simp
      _ =
          ((((w ℓ / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) +
              ((w (n - ℓ) / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞)) * μ prefixCylinder) := by
            rw [hratio]
      _ =
          (((w ℓ / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) * μ prefixCylinder +
            ((w (n - ℓ) / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) * μ prefixCylinder) := by
            rw [add_mul]
  have hcancel :
      μ falsePart =
        ((w (n - ℓ) / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) * μ prefixCylinder := by
    have hsum' :
        ((w ℓ / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) * μ prefixCylinder + μ falsePart =
          ((w ℓ / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) * μ prefixCylinder +
            ((w (n - ℓ) / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) * μ prefixCylinder := by
      -- Proof comment: rewrite the branch decomposition using the defining `true`-branch
      -- formula, then compare it with the factorized ratio decomposition.
      calc
        ((w ℓ / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) * μ prefixCylinder + μ falsePart =
            μ prefixCylinder := by
          simpa [htrue] using hsum.symm
        _ =
            ((w ℓ / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) * μ prefixCylinder +
              ((w (n - ℓ) / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) * μ prefixCylinder := hfactor
    have hcoeff_ne_top :
        (((w ℓ / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞)) ≠ ∞ := by
      simp
    have hprefix_ne_top : μ prefixCylinder ≠ ∞ := measure_ne_top μ prefixCylinder
    have hleft_ne_top :
        ((w ℓ / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) * μ prefixCylinder ≠ ∞ :=
      ENNReal.mul_ne_top hcoeff_ne_top hprefix_ne_top
    exact (ENNReal.add_right_inj hleft_ne_top).1 hsum'
  simpa [falsePart, prefixCylinder, ℓ] using hcancel

end IsWeightedPolyaUrn

namespace WeightedPolyaUrn

/-- From time `N` onward, drawing only the fixed color `b`. -/
@[expose] def eventualColorFrom (X : ℕ → Ω → Bool) (N : ℕ) (b : Bool) : Set Ω :=
  {ω | ∀ m : ℕ, X (N + m) ω = b}

/-- The event that eventually only the fixed color `b` is drawn. -/
@[expose] def eventualColorEvent (X : ℕ → Ω → Bool) (b : Bool) : Set Ω :=
  ⋃ N : ℕ, eventualColorFrom X N b

omit [MeasurableSpace Ω] in
/-- A monochromatic run of length `m + 1` splits into its first draw
and the shifted tail run. -/
private lemma monochromaticRunEvent_succ
    {X : ℕ → Ω → Bool} {n m : ℕ} (b : Bool) :
    {ω | ∀ j : Fin (m + 1), X (n + j) ω = b} =
      {ω | X n ω = b} ∩ {ω | ∀ j : Fin m, X (n + 1 + j) ω = b} := by
  -- Proof comment: split the `Fin (m + 1)` quantifier into the first coordinate and the shifted
  -- tail coordinates.
  ext ω
  simp [Fin.forall_iff_succ, Nat.add_left_comm, Nat.add_comm]

end WeightedPolyaUrn

namespace IsWeightedPolyaUrn

open WeightedPolyaUrn

/-- A fixed prefix followed by `m` consecutive black draws has mass equal to the prefix mass
times the product of the successive black weight ratios. -/
theorem prefixEvent_inter_true_run_eq
    {μ : Measure Ω} {w : ℕ → NNReal} {X : ℕ → Ω → Bool}
    (hX : IsWeightedPolyaUrn μ w X) {n m : ℕ} (x : Fin n → Bool) :
    μ (prefixEvent X x ∩ {ω | ∀ j : Fin m, X (n + j) ω = true}) =
      (Finset.prod (Finset.range m) fun j ↦
        (((w (blackCount x + j)) /
            (w (blackCount x + j) + w (n - blackCount x)) : NNReal) : ℝ≥0∞)) *
        μ (prefixEvent X x) := by
  induction m generalizing n with
  | zero =>
      -- Proof comment: the empty monochromatic run imposes no extra condition beyond the prefix.
      simp
  | succ m ih =>
      set ℓ : ℕ := blackCount x
      have hden_nat : n + 1 - (ℓ + 1) = n - ℓ := by
        dsimp [ℓ]
        omega
      -- Route correction: split off the first black draw, rewrite it as an appended prefix, and
      -- then apply the induction hypothesis to the shifted tail.
      calc
        μ (prefixEvent X x ∩ {ω | ∀ j : Fin (m + 1), X (n + j) ω = true}) =
            μ (prefixEvent X (Fin.snoc x true) ∩
              {ω | ∀ j : Fin m, X (n + 1 + j) ω = true}) := by
              -- Proof comment: the first black draw extends the prefix by one `true` entry.
              rw [monochromaticRunEvent_succ (X := X) (n := n) (m := m) true,
                ← Set.inter_assoc, ← prefixEvent_snoc]
        _ =
            (Finset.prod (Finset.range m) fun j ↦
              (((w (ℓ + 1 + j)) / (w (ℓ + 1 + j) + w (n - ℓ)) : NNReal) : ℝ≥0∞)) *
              μ (prefixEvent X (Fin.snoc x true)) := by
              -- Proof comment: the tail run is the same theorem applied to the longer prefix.
              simpa [ℓ, blackCount_snoc_true, hden_nat, Nat.add_assoc] using
                ih (n := n + 1) (x := Fin.snoc x true)
        _ =
            (Finset.prod (Finset.range m) fun j ↦
              (((w (ℓ + 1 + j)) / (w (ℓ + 1 + j) + w (n - ℓ)) : NNReal) : ℝ≥0∞)) *
              ((((w ℓ) / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) *
                μ (prefixEvent X x)) := by
              -- Proof comment: rewrite the extended prefix mass by the one-step black-branch
              -- urn formula.
              rw [prefixEvent_snoc]
              exact congrArg
                (fun t ↦
                  (Finset.prod (Finset.range m) fun j ↦
                    (((w (ℓ + 1 + j)) / (w (ℓ + 1 + j) + w (n - ℓ)) : NNReal) : ℝ≥0∞)) * t)
                (by simpa [ℓ] using hX.prefixEvent_inter_true_eq x)
        _ =
            ((Finset.prod (Finset.range m) fun j ↦
              (((w (ℓ + 1 + j)) / (w (ℓ + 1 + j) + w (n - ℓ)) : NNReal) : ℝ≥0∞)) *
              (((w ℓ) / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞)) *
              μ (prefixEvent X x) := by
              rw [mul_assoc]
        _ =
            (Finset.prod (Finset.range (m + 1)) fun j ↦
              (((w (ℓ + j)) / (w (ℓ + j) + w (n - ℓ)) : NNReal) : ℝ≥0∞)) *
              μ (prefixEvent X x) := by
              -- Proof comment: the peeled first factor is exactly the `j = 0` term of the full
              -- product.
              rw [Finset.prod_range_succ']
              simp [Nat.add_assoc, Nat.add_comm, ℓ]

/-- For a weighted Pólya urn with finite measure and positive weights, a fixed prefix followed
by `m` consecutive red draws has mass equal to the prefix mass times the product of the successive
red weight ratios. -/
theorem prefixEvent_inter_false_run_eq
    {μ : Measure Ω} {w : ℕ → NNReal} {X : ℕ → Ω → Bool}
    [IsFiniteMeasure μ] (hX : IsWeightedPolyaUrn μ w X) (hw_pos : ∀ n : ℕ, 0 < w n)
    {n m : ℕ} (x : Fin n → Bool) :
    μ (prefixEvent X x ∩ {ω | ∀ j : Fin m, X (n + j) ω = false}) =
      (Finset.prod (Finset.range m) fun j ↦
        (((w (n - blackCount x + j)) /
            (w (blackCount x) + w (n - blackCount x + j)) : NNReal) : ℝ≥0∞)) *
        μ (prefixEvent X x) := by
  induction m generalizing n with
  | zero =>
      -- Proof comment: the empty red run is again the unchanged prefix cylinder.
      simp
  | succ m ih =>
      set ℓ : ℕ := blackCount x
      have hcount_le : ℓ ≤ n := by
        simpa [ℓ] using blackCount_le x
      have hshift_nat : n + 1 - ℓ = n - ℓ + 1 := by
        omega
      -- Route correction: split off the first red draw, rewrite it as an appended prefix, and
      -- then invoke the induction hypothesis for the shifted tail.
      calc
        μ (prefixEvent X x ∩ {ω | ∀ j : Fin (m + 1), X (n + j) ω = false}) =
            μ (prefixEvent X (Fin.snoc x false) ∩
              {ω | ∀ j : Fin m, X (n + 1 + j) ω = false}) := by
              -- Proof comment: the first red draw extends the prefix by one `false` entry.
              rw [monochromaticRunEvent_succ (X := X) (n := n) (m := m) false,
                ← Set.inter_assoc, ← prefixEvent_snoc]
        _ =
            (Finset.prod (Finset.range m) fun j ↦
              (((w (n - ℓ + 1 + j)) / (w ℓ + w (n - ℓ + 1 + j)) : NNReal) : ℝ≥0∞)) *
              μ (prefixEvent X (Fin.snoc x false)) := by
              -- Proof comment: after one red draw, the black count is unchanged and the red count
              -- is shifted by one.
              simpa [ℓ, blackCount_snoc_false, hshift_nat, Nat.add_assoc, Nat.add_left_comm,
                Nat.add_comm] using ih (n := n + 1) (x := Fin.snoc x false)
        _ =
            (Finset.prod (Finset.range m) fun j ↦
              (((w (n - ℓ + 1 + j)) / (w ℓ + w (n - ℓ + 1 + j)) : NNReal) : ℝ≥0∞)) *
              ((((w (n - ℓ)) / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞) *
                μ (prefixEvent X x)) := by
              -- Proof comment: rewrite the extended prefix mass by the one-step red-branch
              -- urn formula.
              rw [prefixEvent_snoc]
              exact congrArg
                (fun t ↦
                  (Finset.prod (Finset.range m) fun j ↦
                    (((w (n - ℓ + 1 + j)) / (w ℓ + w (n - ℓ + 1 + j)) : NNReal) : ℝ≥0∞)) * t)
                (by simpa [ℓ] using hX.prefixEvent_inter_false_eq hw_pos x)
        _ =
            ((Finset.prod (Finset.range m) fun j ↦
              (((w (n - ℓ + 1 + j)) / (w ℓ + w (n - ℓ + 1 + j)) : NNReal) : ℝ≥0∞)) *
              (((w (n - ℓ)) / (w ℓ + w (n - ℓ)) : NNReal) : ℝ≥0∞)) *
              μ (prefixEvent X x) := by
              rw [mul_assoc]
        _ =
            (Finset.prod (Finset.range (m + 1)) fun j ↦
              (((w (n - ℓ + j)) / (w ℓ + w (n - ℓ + j)) : NNReal) : ℝ≥0∞)) *
              μ (prefixEvent X x) := by
              -- Proof comment: the peeled first red factor is exactly the `j = 0` term of the
              -- full product.
              rw [Finset.prod_range_succ']
              simp [Nat.add_assoc, Nat.add_comm, ℓ]

end IsWeightedPolyaUrn

namespace WeightedPolyaUrn

/-- Shifting the divergent reciprocal series by a finite amount keeps
the `ℝ≥0∞` sum equal to `∞`. -/
private lemma tsum_inv_weights_tail_eq_top
    {w : ℕ → NNReal} (hw_pos : ∀ n : ℕ, 0 < w n)
    (hw_div : (∑' n, ((w n : ℝ≥0∞)⁻¹)) = ∞) (k : ℕ) :
    (∑' n, ((w (n + k) : ℝ≥0∞)⁻¹)) = ∞ := by
  set f : ℕ → ℝ≥0∞ := fun n ↦ (w n : ℝ≥0∞)⁻¹
  set prefixSum : ℝ≥0∞ := Finset.sum (Finset.range k) fun i ↦ f i
  have hfull :
      Tendsto (fun n : ℕ ↦ Finset.sum (Finset.range (n + k)) fun i ↦ f i) atTop (𝓝 ∞) := by
    simpa [Function.comp_def, f, hw_div] using
      (ENNReal.tendsto_nat_tsum f).comp (tendsto_add_atTop_nat k)
  by_contra htail
  have hprefix_ne_top : prefixSum ≠ ∞ := by
    -- Proof comment: a finite prefix sum of `ℝ≥0∞` reciprocals is still finite.
    dsimp [prefixSum]
    exact ENNReal.sum_ne_top.2 fun i hi ↦ by
      have hwi : w i ≠ 0 := ne_of_gt (hw_pos i)
      simpa [f] using hwi
  have htail_tendsto :
      Tendsto
        (fun n : ℕ ↦ Finset.sum (Finset.range n) fun i ↦ f (i + k))
        atTop
        (𝓝 ((∑' i : ℕ, f (i + k)))) := by
    simpa using ENNReal.tendsto_nat_tsum (fun i ↦ f (i + k))
  have hshift :
      Tendsto
        (fun n : ℕ ↦ prefixSum + Finset.sum (Finset.range n) (fun i ↦ f (i + k)))
        atTop
        (𝓝 (prefixSum + (∑' i : ℕ, f (i + k)))) := by
    exact tendsto_const_nhds.add htail_tendsto
  have hshift' :
      Tendsto
        (fun n : ℕ ↦ Finset.sum (Finset.range (n + k)) fun i ↦ f i)
        atTop
        (𝓝 (prefixSum + (∑' i : ℕ, f (i + k)))) := by
    convert hshift using 1
    funext n
    dsimp [prefixSum]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_add_left k n), Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  have hsum_eq : prefixSum + (∑' i : ℕ, f (i + k)) = ∞ :=
    tendsto_nhds_unique hshift' hfull
  have hsum_ne_top : prefixSum + (∑' i : ℕ, f (i + k)) ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨hprefix_ne_top, htail⟩
  exact hsum_ne_top hsum_eq

omit [MeasurableSpace Ω] in
/-- An eventual monochromatic tail is contained in every finite
monochromatic run cylinder starting at the same cutoff. -/
private lemma prefixEvent_inter_eventualColorFrom_subset_run
    {X : ℕ → Ω → Bool} {n m : ℕ} (x : Fin n → Bool) (b : Bool) :
    prefixEvent X x ∩ eventualColorFrom X n b ⊆
      prefixEvent X x ∩ {ω | ∀ j : Fin m, X (n + j) ω = b} := by
  -- Proof comment: an eventually constant tail is, in particular, constant on every finite
  -- initial segment of that tail.
  intro ω hω
  refine ⟨hω.1, ?_⟩
  intro j
  exact hω.2 j

/-- Multiplying divergent `ℝ≥0∞` partial sums by a positive finite
constant and then adding `1` still tends to `∞`. -/
private lemma one_add_mul_partialSum_tendsto_top
    {f : ℕ → ℝ≥0∞} {c : NNReal} (hc : c ≠ 0) (hf : (∑' n, f n) = ∞) :
      Tendsto
      (fun m : ℕ ↦ 1 + (c : ℝ≥0∞) * (Finset.sum (Finset.range m) f))
      atTop
      (𝓝 ∞) := by
  have hpartial :
      Tendsto (fun m : ℕ ↦ Finset.sum (Finset.range m) f) atTop (𝓝 ∞) := by
    simpa [hf] using (ENNReal.tendsto_nat_tsum f)
  have hscaled :
      Tendsto
        (fun m : ℕ ↦ (c : ℝ≥0∞) * (Finset.sum (Finset.range m) f))
        atTop
        (𝓝 ∞) := by
    -- Proof comment: finite nonzero scaling preserves divergence to `∞`.
    simpa [hc] using
      (ENNReal.Tendsto.const_mul (a := (c : ℝ≥0∞)) hpartial (Or.inr ENNReal.coe_ne_top))
  -- Proof comment: adding a fixed constant does not change a limit of `∞`.
  simpa [add_comm] using hscaled.const_add (1 : ℝ≥0∞)

/-- The reciprocal of the shifted divergent partial-sum bound tends to
`0` in `ℝ≥0∞`. -/
private lemma inv_one_add_mul_partialSum_tendsto_zero
    {f : ℕ → ℝ≥0∞} {c : NNReal} (hc : c ≠ 0) (hf : (∑' n, f n) = ∞) :
    Tendsto
      (fun m : ℕ ↦ (1 + (c : ℝ≥0∞) * (Finset.sum (Finset.range m) f))⁻¹)
      atTop
      (𝓝 0) := by
  have htop := one_add_mul_partialSum_tendsto_top (f := f) hc hf
  -- Proof comment: `1 / t` converges to `0` once the denominator tends to `∞`.
  simpa [one_div] using
    (ENNReal.Tendsto.const_div (a := (1 : ℝ≥0∞)) htop (Or.inr ENNReal.one_ne_top))

end WeightedPolyaUrn

namespace IsWeightedPolyaUrn

open WeightedPolyaUrn

/-- For a weighted Pólya urn with positive weights whose reciprocal sum is infinite, the event
that a prescribed prefix occurs and all later draws have a fixed color has probability zero. -/
lemma measure_prefixEvent_inter_color_tail_eq_zero
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : ℕ → NNReal} {X : ℕ → Ω → Bool}
    (hX : IsWeightedPolyaUrn μ w X) (hw_pos : ∀ n : ℕ, 0 < w n)
    (hw_div : (∑' n, ((w n : ℝ≥0∞)⁻¹)) = ∞)
    {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    μ (prefixEvent X x ∩ {ω | ∀ m : ℕ, X (n + m) ω = b}) = 0 := by
  set prefixCylinder : Set Ω := prefixEvent X x
  have hprefix_le_one : μ prefixCylinder ≤ 1 := by
    -- Proof comment: every prefix cylinder is contained in the whole sample space.
    calc
      μ prefixCylinder ≤ μ Set.univ := measure_mono (by intro ω _; simp)
      _ = 1 := by simp
  -- Route correction: separate the set-theoretic containment from the ENNReal limit argument, and
  -- then compare the constant tail measure to an inverse-bound sequence that tends to `0`.
  cases b with
  | false =>
      change μ (prefixCylinder ∩ eventualColorFrom X n false) = 0
      set ℓ : ℕ := blackCount x
      set tail : Set Ω := prefixCylinder ∩ eventualColorFrom X n false
      set c : NNReal := w ℓ
      set f : ℕ → ℝ≥0∞ := fun j ↦ ((w (n - ℓ + j) : ℝ≥0∞)⁻¹)
      set invBound : ℕ → ℝ≥0∞ := fun m ↦
        (1 + (c : ℝ≥0∞) * (Finset.sum (Finset.range m) f))⁻¹
      have hc : c ≠ 0 := by
        exact ne_of_gt (hw_pos ℓ)
      have hf : (∑' j, f j) = ∞ := by
        -- Proof comment: shifting the divergent reciprocal series by the red count keeps its sum
        -- equal to `∞`.
        simpa [f, ℓ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          (tsum_inv_weights_tail_eq_top (w := w) hw_pos hw_div (n - ℓ))
      have hInvBound :
          Tendsto invBound atTop (𝓝 0) := by
        -- Proof comment: the inverse bound vanishes because its denominator diverges to `∞`.
        simpa [invBound] using
          (inv_one_add_mul_partialSum_tendsto_zero (f := f) (c := c) hc hf)
      have hbound : ∀ m : ℕ, μ tail ≤ invBound m := by
        intro m
        have hsubset :
            tail ⊆ prefixCylinder ∩ {ω | ∀ j : Fin m, X (n + j) ω = false} := by
          simpa [tail] using
            (prefixEvent_inter_eventualColorFrom_subset_run (X := X) (n := n) (m := m) x false)
        have hprod :
            (Finset.prod (Finset.range m) fun j ↦
              (((w (n - ℓ + j)) / (w ℓ + w (n - ℓ + j)) : NNReal) : ℝ≥0∞)) ≤
              invBound m := by
          -- Proof comment: the finite red-run product is controlled by the reciprocal-sum bound.
          simpa [invBound, f, c, ℓ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, add_comm] using
            (ENNReal.prod_weight_ratio_le_inv_one_add_mul_sum_inv
              (a := fun j ↦ w (n - ℓ + j)) (c := w ℓ) m)
        calc
          μ tail ≤ μ (prefixCylinder ∩ {ω | ∀ j : Fin m, X (n + j) ω = false}) := measure_mono hsubset
          _ =
              (Finset.prod (Finset.range m) fun j ↦
                (((w (n - ℓ + j)) / (w ℓ + w (n - ℓ + j)) : NNReal) : ℝ≥0∞)) * μ prefixCylinder := by
                -- Proof comment: use the already established finite red-cylinder formula.
                simpa [prefixCylinder, ℓ] using
                  (prefixEvent_inter_false_run_eq
                    (hX := hX) (hw_pos := hw_pos) (n := n) (m := m) x)
          _ ≤ invBound m * μ prefixCylinder := by
                simpa [mul_comm, mul_left_comm, mul_assoc] using
                  mul_le_mul_right hprod (μ prefixCylinder)
          _ ≤ invBound m * 1 := by
                simpa [mul_comm, mul_left_comm, mul_assoc] using
                  mul_le_mul_left hprefix_le_one (invBound m)
          _ = invBound m := by simp
      have htail_le_zero : μ tail ≤ 0 :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds hInvBound hbound
      exact le_antisymm htail_le_zero bot_le
  | true =>
      change μ (prefixCylinder ∩ eventualColorFrom X n true) = 0
      set ℓ : ℕ := blackCount x
      set tail : Set Ω := prefixCylinder ∩ eventualColorFrom X n true
      set c : NNReal := w (n - ℓ)
      set f : ℕ → ℝ≥0∞ := fun j ↦ ((w (ℓ + j) : ℝ≥0∞)⁻¹)
      set invBound : ℕ → ℝ≥0∞ := fun m ↦
        (1 + (c : ℝ≥0∞) * (Finset.sum (Finset.range m) f))⁻¹
      have hc : c ≠ 0 := by
        exact ne_of_gt (hw_pos (n - ℓ))
      have hf : (∑' j, f j) = ∞ := by
        -- Proof comment: shifting the divergent reciprocal series by the black count preserves
        -- divergence.
        simpa [f, ℓ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          (tsum_inv_weights_tail_eq_top (w := w) hw_pos hw_div ℓ)
      have hInvBound :
          Tendsto invBound atTop (𝓝 0) := by
        -- Proof comment: the inverse black-tail bound also tends to `0`.
        simpa [invBound] using
          (inv_one_add_mul_partialSum_tendsto_zero (f := f) (c := c) hc hf)
      have hbound : ∀ m : ℕ, μ tail ≤ invBound m := by
        intro m
        have hsubset :
            tail ⊆ prefixCylinder ∩ {ω | ∀ j : Fin m, X (n + j) ω = true} := by
          simpa [tail] using
            (prefixEvent_inter_eventualColorFrom_subset_run (X := X) (n := n) (m := m) x true)
        have hprod :
            (Finset.prod (Finset.range m) fun j ↦
              (((w (ℓ + j)) / (w (ℓ + j) + w (n - ℓ)) : NNReal) : ℝ≥0∞)) ≤
              invBound m := by
          -- Proof comment: the finite black-run product satisfies the same inverse bound.
          simpa [invBound, f, c, ℓ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            (ENNReal.prod_weight_ratio_le_inv_one_add_mul_sum_inv
              (a := fun j ↦ w (ℓ + j)) (c := w (n - ℓ)) m)
        calc
          μ tail ≤ μ (prefixCylinder ∩ {ω | ∀ j : Fin m, X (n + j) ω = true}) := measure_mono hsubset
          _ =
              (Finset.prod (Finset.range m) fun j ↦
                (((w (ℓ + j)) / (w (ℓ + j) + w (n - ℓ)) : NNReal) : ℝ≥0∞)) * μ prefixCylinder := by
                -- Proof comment: use the finite black-cylinder formula from the earlier helper.
                simpa [prefixCylinder, ℓ] using
                  (prefixEvent_inter_true_run_eq
                    (hX := hX) (n := n) (m := m) x)
          _ ≤ invBound m * μ prefixCylinder := by
                simpa [mul_comm, mul_left_comm, mul_assoc] using
                  mul_le_mul_right hprod (μ prefixCylinder)
          _ ≤ invBound m * 1 := by
                simpa [mul_comm, mul_left_comm, mul_assoc] using
                  mul_le_mul_left hprefix_le_one (invBound m)
          _ = invBound m := by simp
      have htail_le_zero : μ tail ≤ 0 :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds hInvBound hbound
      exact le_antisymm htail_le_zero bot_le

/-- For a weighted Pólya urn with positive weights whose reciprocal sum is infinite, the event
that all draws from a fixed cutoff have a prescribed color has probability zero. -/
lemma measure_eventualColorFrom_eq_zero
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : ℕ → NNReal} {X : ℕ → Ω → Bool}
    (hX : IsWeightedPolyaUrn μ w X) (hw_pos : ∀ n : ℕ, 0 < w n)
    (hw_div : (∑' n, ((w n : ℝ≥0∞)⁻¹)) = ∞)
    (N : ℕ) (b : Bool) :
    μ (eventualColorFrom X N b) = 0 := by
  classical
  have hUnion :
      eventualColorFrom X N b =
        ⋃ x : Fin N → Bool, prefixEvent X x ∩ {ω | ∀ m : ℕ, X (N + m) ω = b} := by
    -- Proof comment: every sample in the cutoff event has a unique Boolean prefix of length `N`,
    -- namely the realized first `N` draws.
    ext ω
    constructor
    · intro hω
      refine Set.mem_iUnion.2 ⟨fun i : Fin N ↦ X i ω, ?_⟩
      constructor
      · intro i
        rfl
      · exact hω
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨x, hx⟩
      exact hx.2
  rw [hUnion]
  refine le_antisymm ?_ bot_le
  calc
    μ (⋃ x : Fin N → Bool, prefixEvent X x ∩ {ω | ∀ m : ℕ, X (N + m) ω = b})
      ≤ ∑ x : Fin N → Bool, μ (prefixEvent X x ∩ {ω | ∀ m : ℕ, X (N + m) ω = b}) :=
        MeasureTheory.measure_iUnion_fintype_le μ
          (fun x : Fin N → Bool ↦
            prefixEvent X x ∩ {ω | ∀ m : ℕ, X (N + m) ω = b})
    _ = 0 := by
      -- Proof comment: each fixed-prefix tail event is null by the prefix-level estimate.
      refine Finset.sum_eq_zero ?_
      intro x hx
      simpa using measure_prefixEvent_inter_color_tail_eq_zero hX hw_pos hw_div (x := x) b

/-- For a weighted Pólya urn with positive weights whose reciprocal sum is infinite, the event
that the draws eventually stay at a prescribed color has probability zero. -/
lemma measure_eventualColorEvent_eq_zero
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : ℕ → NNReal} {X : ℕ → Ω → Bool}
    (hX : IsWeightedPolyaUrn μ w X) (hw_pos : ∀ n : ℕ, 0 < w n)
    (hw_div : (∑' n, ((w n : ℝ≥0∞)⁻¹)) = ∞)
    (b : Bool) :
    μ (eventualColorEvent X b) = 0 := by
  -- Proof comment: the full eventual-color event is the countable union over all cutoff times.
  rw [eventualColorEvent]
  refine measure_iUnion_null fun N ↦ ?_
  exact measure_eventualColorFrom_eq_zero hX hw_pos hw_div N b

/-- In a weighted Pólya urn with positive weights whose reciprocal sum is infinite,
almost surely each color is drawn infinitely often. -/
theorem ae_infinite_each_color
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → Bool} {w : ℕ → NNReal}
    (hX : IsWeightedPolyaUrn μ w X) (hw_pos : ∀ n : ℕ, 0 < w n)
    (hw_div : (∑' n, ((w n : ℝ≥0∞)⁻¹)) = ∞) :
    ∀ᵐ ω ∂μ, {n : ℕ | X n ω = true}.Infinite ∧ {n : ℕ | X n ω = false}.Infinite := by
  have htrue_zero : μ (eventualColorEvent X true) = 0 :=
    measure_eventualColorEvent_eq_zero hX hw_pos hw_div true
  have hfalse_zero : μ (eventualColorEvent X false) = 0 :=
    measure_eventualColorEvent_eq_zero hX hw_pos hw_div false
  rw [ae_iff]
  refine measure_mono_null ?_ (measure_union_null htrue_zero hfalse_zero)
  intro ω hω
  by_cases htrueInf : {n : ℕ | X n ω = true}.Infinite
  · have hfalseNotInf : ¬ {n : ℕ | X n ω = false}.Infinite := by
      exact fun hfalseInf ↦ hω ⟨htrueInf, hfalseInf⟩
    have hfalseFinite : ({n : ℕ | X n ω = false} : Set ℕ).Finite :=
      Set.not_infinite.mp hfalseNotInf
    have hcofinite :
        ({n : ℕ | X n ω = false} : Set ℕ)ᶜ ∈ (Filter.cofinite : Filter ℕ) :=
      hfalseFinite.compl_mem_cofinite
    have hatTop :
        ({n : ℕ | X n ω = false} : Set ℕ)ᶜ ∈ (atTop : Filter ℕ) := by
      simpa [Nat.cofinite_eq_atTop] using hcofinite
    rcases Filter.mem_atTop_sets.mp hatTop with ⟨N, hN⟩
    left
    refine Set.mem_iUnion.2 ⟨N, ?_⟩
    show ω ∈ eventualColorFrom X N true
    change ∀ m : ℕ, X (N + m) ω = true
    intro m
    have hmem :
        N + m ∈ ({n : ℕ | X n ω = false} : Set ℕ)ᶜ :=
      hN (N + m) (Nat.le_add_right N m)
    have hnotFalse : X (N + m) ω ≠ false := by
      simpa using hmem
    cases hdraw : X (N + m) ω <;> simp_all
  · have htrueFinite : ({n : ℕ | X n ω = true} : Set ℕ).Finite :=
      Set.not_infinite.mp htrueInf
    have hcofinite :
        ({n : ℕ | X n ω = true} : Set ℕ)ᶜ ∈ (Filter.cofinite : Filter ℕ) :=
      htrueFinite.compl_mem_cofinite
    have hatTop :
        ({n : ℕ | X n ω = true} : Set ℕ)ᶜ ∈ (atTop : Filter ℕ) := by
      simpa [Nat.cofinite_eq_atTop] using hcofinite
    rcases Filter.mem_atTop_sets.mp hatTop with ⟨N, hN⟩
    right
    refine Set.mem_iUnion.2 ⟨N, ?_⟩
    show ω ∈ eventualColorFrom X N false
    change ∀ m : ℕ, X (N + m) ω = false
    intro m
    have hmem :
        N + m ∈ ({n : ℕ | X n ω = true} : Set ℕ)ᶜ :=
      hN (N + m) (Nat.le_add_right N m)
    have hnotTrue : X (N + m) ω ≠ true := by
      simpa using hmem
    cases hdraw : X (N + m) ω <;> simp_all

end IsWeightedPolyaUrn

end ProbabilityTheory
