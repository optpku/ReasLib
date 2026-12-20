/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ZeroOneCube
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear optimization over even-parity binary vectors

For minimization, start with the coordinates of negative cost. If their number
is odd, toggling any coordinate of minimum absolute cost restores parity with
the smallest possible objective increase. Applying the construction to the
negated cost vector gives a formula for the corresponding maximization value.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 3.18 and 4.12.
-/

open scoped BigOperators

@[expose] public section
namespace ReasLib.Optimization.IntegerProgramming

/-- Starting from the negative-cost coordinates, toggle `j` exactly when needed to obtain even
parity. -/
noncomputable def evenParitySupport {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    Finset (Fin n) :=
  let I := Finset.univ.filter fun i ↦ c i < 0
  if Even I.card then I else if j ∈ I then I.erase j else insert j I

/-- The explicit `0,1` vector obtained from the even-parity index set. -/
noncomputable def evenParityOptimizer {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    Fin n → ℝ :=
  fun i ↦ if i ∈ evenParitySupport c j then 1 else 0

/-- The coordinates of the even-parity optimizer equal to `1` form exactly its chosen support. -/
lemma evenParityOptimizer_one_coordinates
    {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    Finset.univ.filter (fun i : Fin n ↦ evenParityOptimizer c j i = 1) =
      evenParitySupport c j := by
  classical
  -- The optimizer is the indicator function of the chosen index set.
  ext i
  by_cases hi : i ∈ evenParitySupport c j
  · simp [evenParityOptimizer, hi]
  · simp [evenParityOptimizer, hi]

/-- For every cost vector and toggle coordinate, the even-parity optimizer is a `0,1` vector. -/
lemma evenParityOptimizer_mem_zero_one_cube
    {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    evenParityOptimizer c j ∈ zero_one_cube n := by
  classical
  rw [mem_zero_one_cube_iff]
  -- Each coordinate is defined by an indicator, so it is automatically `0` or `1`.
  intro i
  by_cases hi : i ∈ evenParitySupport c j
  · right
    simp [evenParityOptimizer, hi]
  · left
    simp [evenParityOptimizer, hi]

/-- For every cost vector and toggle coordinate, the chosen support has even cardinality. -/
lemma evenParitySupport_even_card
    {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    Even (evenParitySupport c j).card := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0
  by_cases hEvenI : Even I.card
  · -- If the negative-cost support already has even size, nothing is toggled.
    simpa [evenParitySupport, I, hEvenI]
  · have hOddI : Odd I.card := Nat.not_even_iff_odd.mp hEvenI
    by_cases hjI : j ∈ I
    · -- Removing one negative-cost coordinate flips odd cardinality to even.
      have hEraseEven : Even (I.erase j).card := by
        rw [Finset.card_erase_of_mem hjI]
        simpa using hOddI.tsub_odd odd_one
      simpa [evenParitySupport, I, hEvenI, hjI] using hEraseEven
    · -- Inserting one new coordinate also flips odd cardinality to even.
      have hInsertEven : Even (insert j I).card := by
        rw [Finset.card_insert_of_notMem hjI]
        simpa using hOddI.add_one
      simpa [evenParitySupport, I, hEvenI, hjI] using hInsertEven

/-- The negative-cost support minimizes the objective among all supports
without the parity constraint. -/
lemma negativeCostSupport_sum_le
    {n : ℕ} (c : Fin n → ℝ) (T : Finset (Fin n)) :
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0;
    Finset.sum I c ≤ Finset.sum T c := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0
  have hIdecomp : Finset.sum I c = Finset.sum (I \ T) c + Finset.sum (I ∩ T) c := by
    -- Split the negative-cost support into the part kept by `T` and the part omitted by `T`.
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I T), Finset.sdiff_union_inter]
  have hTdecomp : Finset.sum T c = Finset.sum (T \ I) c + Finset.sum (T ∩ I) c := by
    -- Split `T` into the negative coordinates and the nonnegative coordinates it adds.
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T I), Finset.sdiff_union_inter]
  have hISdiffNonpos : Finset.sum (I \ T) c ≤ 0 := by
    -- Every coordinate removed from `I` still has negative cost.
    refine Finset.sum_nonpos fun i hi ↦ ?_
    exact le_of_lt ((Finset.mem_filter.mp (show i ∈ I from (Finset.mem_sdiff.mp hi).1)).2)
  have hTSdiffNonneg : 0 ≤ Finset.sum (T \ I) c := by
    -- Every coordinate added outside `I` has nonnegative cost.
    refine Finset.sum_nonneg fun i hi ↦ ?_
    exact not_lt.mp fun hlt ↦ (Finset.mem_sdiff.mp hi).2 (by simp [I, hlt])
  calc
    Finset.sum I c = Finset.sum (I \ T) c + Finset.sum (I ∩ T) c := hIdecomp
    _ ≤ 0 + Finset.sum (I ∩ T) c := by gcongr
    _ = Finset.sum (I ∩ T) c := by ring
    _ = Finset.sum (T ∩ I) c := by rw [Finset.inter_comm]
    _ ≤ Finset.sum (T \ I) c + Finset.sum (T ∩ I) c := by linarith
    _ = Finset.sum T c := hTdecomp.symm

/-- The chosen even-parity support has the same objective as the
negative-cost support in the even case, and incurs exactly one `|c j|` penalty in the odd case. -/
lemma evenParitySupport_sum_eq
    {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0;
    Finset.sum (evenParitySupport c j) c =
      if Even I.card then Finset.sum I c else Finset.sum I c + |c j| := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0
  by_cases hEvenI : Even I.card
  · -- No toggle is needed when the negative-cost support already has even size.
    simp [evenParitySupport, I, hEvenI]
  · by_cases hjI : j ∈ I
    · -- Removing `j` deletes the negative term `c j`, so the objective increases by `|c j|`.
      have hjNeg : c j < 0 := (Finset.mem_filter.mp hjI).2
      have hErase :
          Finset.sum (I.erase j) c = Finset.sum I c + |c j| := by
        have hsum := Finset.sum_erase_add I c hjI
        have hAbs : |c j| = -c j := abs_of_neg hjNeg
        linarith
      simpa [evenParitySupport, I, hEvenI, hjI] using hErase
    · -- Inserting `j` adds the nonnegative term `c j`, which equals `|c j|`.
      have hjNonneg : 0 ≤ c j := not_lt.mp fun hjNeg ↦
        hjI (by simp [I, hjNeg])
      have hInsert :
          Finset.sum (insert j I) c = Finset.sum I c + |c j| := by
        rw [Finset.sum_insert hjI]
        have hAbs : |c j| = c j := abs_of_nonneg hjNonneg
        linarith
      simpa [evenParitySupport, I, hEvenI, hjI, add_comm] using hInsert

/-- If the negative-cost support has odd size and `j` minimizes absolute cost, any
even-cardinality support costs at least the negative-cost sum plus `|c j|`. -/
lemma negativeCostSupport_sum_add_minAbs_le_of_even
    {n : ℕ} (c : Fin n → ℝ) (j : Fin n)
    (hj : ∀ i, |c j| ≤ |c i|) (T : Finset (Fin n))
    (hIodd :
      ¬ Even ((Finset.univ.filter fun i : Fin n ↦ c i < 0).card))
    (hTeven : Even T.card) :
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0;
    Finset.sum I c + |c j| ≤ Finset.sum T c := by
  classical
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0
  have hTneI : T ≠ I := by
    -- Different parities force `T` to differ from the odd negative-cost support.
    intro hTI
    subst hTI
    exact hIodd hTeven
  have hIinter_le : Finset.sum I c ≤ Finset.sum (T ∩ I) c := by
    have hIdecomp : Finset.sum I c = Finset.sum (I \ T) c + Finset.sum (I ∩ T) c := by
      -- Split `I` into the coordinates kept by `T` and the negative ones omitted by `T`.
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter I T), Finset.sdiff_union_inter]
    have hISdiffNonpos : Finset.sum (I \ T) c ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      exact le_of_lt ((Finset.mem_filter.mp (show i ∈ I from (Finset.mem_sdiff.mp hi).1)).2)
    calc
      Finset.sum I c = Finset.sum (I \ T) c + Finset.sum (I ∩ T) c := hIdecomp
      _ ≤ 0 + Finset.sum (I ∩ T) c := by gcongr
      _ = Finset.sum (I ∩ T) c := by ring
      _ = Finset.sum (T ∩ I) c := by rw [Finset.inter_comm]
  by_cases hTI : (T \ I).Nonempty
  · rcases hTI with ⟨k, hk⟩
    have hkNonneg : 0 ≤ c k := by
      exact not_lt.mp fun hlt ↦ (Finset.mem_sdiff.mp hk).2 (by simp [I, hlt])
    have hTailNonneg : 0 ≤ Finset.sum ((T \ I).erase k) c := by
      -- All remaining terms in `T \ I` are still nonnegative.
      refine Finset.sum_nonneg fun i hi ↦ ?_
      exact not_lt.mp fun hlt ↦ (Finset.mem_sdiff.mp ((Finset.mem_erase.mp hi).2)).2
        (by simp [I, hlt])
    have hkLe : c k ≤ Finset.sum (T \ I) c := by
      have hsum := Finset.sum_erase_add (T \ I) c hk
      linarith
    have hMinLe : |c j| ≤ c k := by
      calc
        |c j| ≤ |c k| := hj k
        _ = c k := abs_of_nonneg hkNonneg
    have hTdecomp : Finset.sum T c = Finset.sum (T \ I) c + Finset.sum (T ∩ I) c := by
      -- Split `T` into the nonnegative extra coordinates and the negative coordinates.
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T I), Finset.sdiff_union_inter]
    calc
      Finset.sum I c + |c j| ≤ Finset.sum (T ∩ I) c + Finset.sum (T \ I) c := by
        linarith
      _ = Finset.sum T c := by
        rw [add_comm, hTdecomp]
  · have hTIEmpty : T \ I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTI
    have hTsubI : T ⊆ I := by
      -- If `T \ I` is empty, every element of `T` already belongs to `I`.
      intro i hiT
      by_contra hiI
      have : i ∈ T \ I := by simp [hiT, hiI]
      rw [hTIEmpty] at this
      simpa using this
    have hITNonempty : (I \ T).Nonempty := by
      by_contra hIT
      apply hTneI
      have hITEmpty : I \ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hIT
      ext i
      by_cases hiT : i ∈ T
      · have hiI : i ∈ I := hTsubI hiT
        simp [hiT, hiI]
      · have hiI : i ∉ I := by
          intro hiI
          have : i ∈ I \ T := by simp [hiI, hiT]
          rw [hITEmpty] at this
          simpa using this
        simp [hiT, hiI]
    rcases hITNonempty with ⟨k, hk⟩
    have hkNeg : c k < 0 := (Finset.mem_filter.mp (show k ∈ I from (Finset.mem_sdiff.mp hk).1)).2
    have hTailNonpos : Finset.sum ((I \ T).erase k) c ≤ 0 := by
      -- All remaining omitted coordinates are still negative.
      refine Finset.sum_nonpos fun i hi ↦ ?_
      exact le_of_lt ((Finset.mem_filter.mp (show i ∈ I from (Finset.mem_sdiff.mp ((Finset.mem_erase.mp hi).2)).1)).2)
    have hSumLe : Finset.sum (I \ T) c ≤ c k := by
      have hsum := Finset.sum_erase_add (I \ T) c hk
      linarith
    have hMinLe : |c j| ≤ -c k := by
      calc
        |c j| ≤ |c k| := hj k
        _ = -c k := abs_of_neg hkNeg
    have hIdecomp : Finset.sum I c = Finset.sum (I \ T) c + Finset.sum T c := by
      -- Because `T ⊆ I`, the intersection term in the standard decomposition is exactly `T`.
      rw [← Finset.sum_union (Finset.sdiff_disjoint), Finset.sdiff_union_of_subset hTsubI]
    have hPenalty : Finset.sum (I \ T) c ≤ -|c j| := by
      linarith
    calc
      Finset.sum I c + |c j| = (Finset.sum (I \ T) c + Finset.sum T c) + |c j| := by
        rw [hIdecomp]
      _ ≤ Finset.sum T c := by
        linarith

/-- Choosing all negative-cost coordinates and, when their number is odd,
toggling a coordinate `j` of minimum absolute cost yields an optimal `0,1` vector with an even
number of `1`s. -/
theorem evenParityOptimizer_spec
    {n : ℕ}
    (c : Fin n → ℝ)
    (j : Fin n)
    (hj : ∀ i, |c j| ≤ |c i|) :
    let S : Set (Fin n → ℝ) :=
      {x ∈ zero_one_cube n | Even ((Finset.univ.filter fun i : Fin n ↦ x i = 1).card)};
    evenParityOptimizer c j ∈ S ∧
      ∀ x ∈ S, c ⬝ᵥ evenParityOptimizer c j ≤ c ⬝ᵥ x := by
  classical
  let S : Set (Fin n → ℝ) :=
    {x ∈ zero_one_cube n | Even ((Finset.univ.filter fun i : Fin n ↦ x i = 1).card)}
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ c i < 0
  have hOptCube : evenParityOptimizer c j ∈ zero_one_cube n :=
    evenParityOptimizer_mem_zero_one_cube c j
  have hOptSupport :
      Finset.univ.filter (fun i : Fin n ↦ evenParityOptimizer c j i = 1) =
        evenParitySupport c j :=
    evenParityOptimizer_one_coordinates c j
  have hOptEven :
      Even ((Finset.univ.filter fun i : Fin n ↦ evenParityOptimizer c j i = 1).card) := by
    -- The support description reduces parity to the chosen index set.
    rw [hOptSupport]
    exact evenParitySupport_even_card c j
  have hOptSum :
      c ⬝ᵥ evenParityOptimizer c j =
        Finset.sum (evenParitySupport c j) c := by
    -- Rewrite the optimizer objective as the sum over its chosen support.
    rw [dotProduct_eq_sum_one_coordinates c hOptCube, hOptSupport]
  refine ⟨?_, ?_⟩
  · -- The optimizer is feasible: it is a `0,1` vector with even support size.
    exact ⟨hOptCube, hOptEven⟩
  · intro x hxS
    rcases hxS with ⟨hxCube, hxEven⟩
    have hxSum :
        c ⬝ᵥ x = Finset.sum (Finset.univ.filter (fun i : Fin n ↦ x i = 1)) c :=
      dotProduct_eq_sum_one_coordinates c hxCube
    by_cases hEvenI : Even I.card
    · -- If the negative-cost support already has even size, it is feasible and optimal.
      have hChosen :
          Finset.sum (evenParitySupport c j) c = Finset.sum I c := by
        rw [evenParitySupport_sum_eq (c := c) (j := j)]
        simp [I, hEvenI]
      have hMin :
          Finset.sum I c ≤ Finset.sum (Finset.univ.filter (fun i : Fin n ↦ x i = 1)) c := by
        simpa [I] using
          negativeCostSupport_sum_le c
            (Finset.univ.filter fun i : Fin n ↦ x i = 1)
      rw [hOptSum, hChosen, hxSum]
      exact hMin
    · -- If the negative-cost support has odd size, every feasible support pays one minimum toggle.
      have hChosen :
          Finset.sum (evenParitySupport c j) c =
            Finset.sum I c + |c j| := by
        rw [evenParitySupport_sum_eq (c := c) (j := j)]
        simp [I, hEvenI]
      have hMin :
          Finset.sum I c + |c j| ≤
            Finset.sum (Finset.univ.filter (fun i : Fin n ↦ x i = 1)) c := by
        simpa [I] using
          negativeCostSupport_sum_add_minAbs_le_of_even c j hj
            (Finset.univ.filter fun i : Fin n ↦ x i = 1) hEvenI hxEven
      rw [hOptSum, hChosen, hxSum]
      exact hMin

/-- The objective with coefficients `c` evaluated at `evenParityOptimizer (-c) j`
equals the sum of the positive coefficients of `c` when their support has even
cardinality. For odd cardinality, the value is that sum minus `|c j|` for the
supplied coordinate `j`. -/
lemma evenParityOptimizer_neg_value {n : ℕ} (c : Fin n → ℝ) (j : Fin n) :
    let P : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < c i
    c ⬝ᵥ evenParityOptimizer (-c) j =
      if Even P.card then P.sum c else P.sum c - |c j| := by
  classical
  let P : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < c i
  let xopt := evenParityOptimizer (-c) j
  have hDotNeg :
      (-c) ⬝ᵥ xopt = Finset.sum (evenParitySupport (-c) j) (-c) := by
    rw [dotProduct_eq_sum_one_coordinates (-c)
        (evenParityOptimizer_mem_zero_one_cube (-c) j),
      evenParityOptimizer_one_coordinates (-c) j]
  have hIndexSum :
      Finset.sum (evenParitySupport (-c) j) (-c) =
        if Even P.card then -(P.sum c) else -(P.sum c) + |c j| := by
    simpa [P, Finset.sum_neg_distrib, abs_neg] using
      evenParitySupport_sum_eq (-c) j
  have hNegDot : (-c) ⬝ᵥ xopt = -(c ⬝ᵥ xopt) :=
    _root_.neg_dotProduct c xopt
  have hOptNeg :
      (-c) ⬝ᵥ xopt = if Even P.card then -(P.sum c) else -(P.sum c) + |c j| := by
    rw [hDotNeg]
    exact hIndexSum
  by_cases hEvenP : Even P.card
  · have hneg : (-c) ⬝ᵥ xopt = -(P.sum c) := by simpa [hEvenP] using hOptNeg
    have hneg' : -(c ⬝ᵥ xopt) = -(P.sum c) := by simpa [hNegDot] using hneg
    have hEq : c ⬝ᵥ xopt = P.sum c := by linarith
    simpa [P, xopt, hEvenP] using hEq
  · have hneg : (-c) ⬝ᵥ xopt = -(P.sum c) + |c j| := by simpa [hEvenP] using hOptNeg
    have hneg' : -(c ⬝ᵥ xopt) = -(P.sum c) + |c j| := by simpa [hNegDot] using hneg
    have hEq : c ⬝ᵥ xopt = P.sum c - |c j| := by linarith
    simpa [P, xopt, hEvenP] using hEq

end ReasLib.Optimization.IntegerProgramming
