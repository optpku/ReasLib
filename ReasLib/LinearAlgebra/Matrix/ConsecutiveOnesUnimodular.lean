/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.BigOperators.Binary
public import ReasLib.Data.Finset.IntervalParity
public import ReasLib.LinearAlgebra.Matrix.ConsecutiveOnes
public import ReasLib.LinearAlgebra.Matrix.RowSupport
public import ReasLib.LinearAlgebra.Matrix.TotalUnimodularBicoloring

/-!
# Total unimodularity from consecutive ones

A zero-one matrix with consecutive ones in every row is totally unimodular.
For any selection of columns, order them by their original positions and
color them alternately. Each row's ones still form an interval, so the two
color counts differ by at most one. The Ghouila–Houri criterion then gives
total unimodularity.

In particular, every square submatrix has determinant in `{-1, 0, 1}`,
including when row or column selections repeat indices.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 4.12.
-/

public section

namespace Matrix

variable {m n : ℕ}

/-- Coloring the even and odd column positions separately gives an equitable bicoloring of a
zero-one matrix with consecutive ones in every row. -/
lemma parity_is_equitable_bicoloring
    {k : ℕ}
    (B : Matrix (Fin m) (Fin k) ℤ)
    (hB : Matrix.IsZeroOne B)
    (hconsecutive : B.HasConsecutiveOnesProperty) :
    is_equitable_bicoloring B (Fin.evenPositions k) (Fin.oddPositions k) := by
  rw [is_equitable_bicoloring_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- No column position can be both even and odd.
    rw [Finset.disjoint_left]
    intro j hjRed hjBlue
    rcases Finset.mem_filter.mp hjRed with ⟨_, hjRed'⟩
    rcases Finset.mem_filter.mp hjBlue with ⟨_, hjBlue'⟩
    omega
  · -- Every column position has parity `0` or `1` modulo `2`.
    ext j
    simp [Fin.evenPositions, Fin.oddPositions]
    omega
  · intro i
    let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ B i j = 1
    by_cases hS : S.Nonempty
    · let a := S.min' hS
      let b := S.max' hS
      have hS_eq : S = Finset.Icc a b :=
        rowOnes_eq_Icc_of_consecutiveOnes B hconsecutive i S rfl hS
      have hsupport :
          ∀ j : Fin k, B i j = 1 ↔ j ∈ Finset.Icc a b := by
        intro j
        constructor
        · intro hj
          have hjMem : j ∈ S := by
            simp [S, hj]
          rw [hS_eq] at hjMem
          exact hjMem
        · intro hj
          have hjMem : j ∈ S := by
            rw [hS_eq]
            exact hj
          exact (Finset.mem_filter.mp hjMem).2
      have hredFilter :
          (Fin.evenPositions k).filter (fun j : Fin k ↦ B i j = 1) =
            (Finset.Icc a b).filter (fun j : Fin k ↦ j.1 % 2 = 0) := by
        -- On the red columns, the `1`-support is exactly the even part of the support interval.
        ext j
        constructor
        · intro hj
          rcases Finset.mem_filter.mp hj with ⟨hjRed, hjOne⟩
          rcases Finset.mem_filter.mp hjRed with ⟨_, hjEven⟩
          exact Finset.mem_filter.mpr ⟨(hsupport j).1 hjOne, hjEven⟩
        · intro hj
          rcases Finset.mem_filter.mp hj with ⟨hjIcc, hjEven⟩
          refine Finset.mem_filter.mpr ⟨?_, (hsupport j).2 hjIcc⟩
          exact Finset.mem_filter.mpr ⟨by simp, hjEven⟩
      have hblueFilter :
          (Fin.oddPositions k).filter (fun j : Fin k ↦ B i j = 1) =
            (Finset.Icc a b).filter (fun j : Fin k ↦ j.1 % 2 = 1) := by
        -- On the blue columns, the `1`-support is exactly the odd part of the support interval.
        ext j
        constructor
        · intro hj
          rcases Finset.mem_filter.mp hj with ⟨hjBlue, hjOne⟩
          rcases Finset.mem_filter.mp hjBlue with ⟨_, hjOdd⟩
          exact Finset.mem_filter.mpr ⟨(hsupport j).1 hjOne, hjOdd⟩
        · intro hj
          rcases Finset.mem_filter.mp hj with ⟨hjIcc, hjOdd⟩
          refine Finset.mem_filter.mpr ⟨?_, (hsupport j).2 hjIcc⟩
          exact Finset.mem_filter.mpr ⟨by simp, hjOdd⟩
      have hredSum :
          (Fin.evenPositions k).sum (fun j ↦ B i j) =
            (((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 0).card : ℤ) := by
        -- The red sum counts exactly the red support columns because the matrix is `0,1`-valued.
        rw [Finset.sum_eq_card_filter_eq_one_of_binary (Fin.evenPositions k) (fun j ↦ B i j)]
        · rw [hredFilter]
        · intro j hj
          exact hB i j
      have hblueSum :
          (Fin.oddPositions k).sum (fun j ↦ B i j) =
            (((Finset.Icc a b).filter fun j : Fin k ↦ j.1 % 2 = 1).card : ℤ) := by
        -- The blue sum is the corresponding odd support count.
        rw [Finset.sum_eq_card_filter_eq_one_of_binary (Fin.oddPositions k) (fun j ↦ B i j)]
        · rw [hblueFilter]
        · intro j hj
          exact hB i j
      have hab : a ≤ b := by
        simpa [a, b] using Finset.min'_le_max' S hS
      have hsign :=
        Fin.parityBalance_Icc_mem_signTypeRange (a := a) (b := b) hab
      rcases hsign with ⟨s, hs⟩
      have hvalue :
          column_bicoloring_difference B (Fin.evenPositions k) (Fin.oddPositions k) i = (s : ℤ) := by
        rw [column_bicoloring_difference_apply, hredSum, hblueSum]
        exact hs.symm
      rcases SignType.trichotomy s with hsNeg | hsZero | hsPos
      · right
        right
        simpa [column_bicoloring_difference_apply, hsNeg] using hvalue
      · left
        simpa [column_bicoloring_difference_apply, hsZero] using hvalue
      · right
        left
        simpa [column_bicoloring_difference_apply, hsPos] using hvalue
    · have hrowZero : ∀ j : Fin k, B i j = 0 := by
        -- If the support is empty, every entry in the row must be `0`.
        intro j
        rcases hB i j with hjZero | hjOne
        · exact hjZero
        · exfalso
          exact hS ⟨j, by simp [S, hjOne]⟩
      left
      -- With no `1`s in the row, both color sums vanish.
      rw [column_bicoloring_difference_apply]
      simp [hrowZero]

/-- Every submatrix selected by a finite column embedding admits an equitable bicoloring when the
original matrix is zero-one with consecutive ones in every row. The colors come from alternating
positions in the increasing ambient order of the selected columns. -/
lemma exists_equitable_bicoloring_submatrix
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : Matrix.IsZeroOne A)
    (hconsecutive : A.HasConsecutiveOnesProperty)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (col : ι ↪ Fin n) :
    ∃ red blue : Finset ι,
      is_equitable_bicoloring (A.submatrix id col) red blue := by
  classical
  let s : Finset (Fin n) := Finset.univ.map col
  have hs : s.card = Fintype.card ι := by
    simp [s]
  let f : ι → Fin (Fintype.card ι) := fun x ↦
    (s.orderIsoOfFin hs).symm ⟨col x, by
      exact Finset.mem_map.mpr ⟨x, by simp, rfl⟩⟩
  have hfInj : Function.Injective f := by
    intro x y hxy
    have hsub :
        (⟨col x, by exact Finset.mem_map.mpr ⟨x, by simp, rfl⟩⟩ : s) =
          ⟨col y, by exact Finset.mem_map.mpr ⟨y, by simp, rfl⟩⟩ := by
      have := congrArg (s.orderIsoOfFin hs) hxy
      simpa [f] using this
    exact col.injective (Subtype.ext_iff.mp hsub)
  have hfBij : Function.Bijective f := by
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfInj, by simp⟩
  let e : ι ≃ Fin (Fintype.card ι) := Equiv.ofBijective f hfBij
  have he : ∀ x : ι, s.orderEmbOfFin hs (e x) = col x := by
    intro x
    change ↑((s.orderIsoOfFin hs) (f x)) = col x
    simp [f]
  let sorted : Matrix (Fin m) (Fin (Fintype.card ι)) ℤ :=
    A.submatrix id (s.orderEmbOfFin hs)
  have hsortedZeroOne : Matrix.IsZeroOne sorted := by
    exact hA.submatrix id (s.orderEmbOfFin hs)
  have hsortedConsecutive : sorted.HasConsecutiveOnesProperty := by
    exact HasConsecutiveOnesProperty.submatrix_orderEmbOfFin A hconsecutive s hs
  have hsortedColor :
      is_equitable_bicoloring sorted (Fin.evenPositions (Fintype.card ι)) (Fin.oddPositions (Fintype.card ι)) := by
    exact
      parity_is_equitable_bicoloring
        sorted hsortedZeroOne hsortedConsecutive
  have htransport :
      is_equitable_bicoloring
          (sorted.reindex (Equiv.refl _) e.symm)
          ((Fin.evenPositions (Fintype.card ι)).map e.symm.toEmbedding)
          ((Fin.oddPositions (Fintype.card ι)).map e.symm.toEmbedding) := by
    exact
      is_equitable_bicoloring.reindexColumns
        sorted e (Fin.evenPositions (Fintype.card ι)) (Fin.oddPositions (Fintype.card ι)) hsortedColor
  have hmatrix :
      A.submatrix id col = sorted.reindex (Equiv.refl _) e.symm := by
    ext i j
    simp [sorted, Matrix.reindex_apply, he]
  refine ⟨(Fin.evenPositions (Fintype.card ι)).map e.symm.toEmbedding,
    (Fin.oddPositions (Fintype.card ι)).map e.symm.toEmbedding, ?_⟩
  simpa [hmatrix] using htransport

/-- A zero-one integer matrix with consecutive ones in every row is totally unimodular. -/
theorem isTotallyUnimodular_of_consecutiveOnes
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : Matrix.IsZeroOne A)
    (hconsecutive : A.HasConsecutiveOnesProperty) :
    A.IsTotallyUnimodular := by
  -- Apply the Ghouila–Houri criterion once every column embedding has an equitable bicoloring.
  refine
    (Matrix.isTotallyUnimodular_iff_equitableColumnBicoloring.{0, 0, 0} A).2 ?_
  intro ι _ _ col
  exact
    exists_equitable_bicoloring_submatrix
      A hA hconsecutive col

/-- Every square submatrix of a zero-one matrix with consecutive ones in every row has
determinant in the image of the integer sign cast. Row and column selections may have repetitions. -/
theorem det_mem_signType_of_consecutiveOnes
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hA : Matrix.IsZeroOne A)
    (hconsecutive : A.HasConsecutiveOnesProperty) :
    ∀ k (row : Fin k → Fin m) (col : Fin k → Fin n),
      (A.submatrix row col).det ∈ Set.range SignType.cast := by
  intro k row col
  -- Specialize total unimodularity to the chosen square submatrix.
  have hTU :
      A.IsTotallyUnimodular :=
    isTotallyUnimodular_of_consecutiveOnes A hA hconsecutive
  rw [Matrix.isTotallyUnimodular_iff] at hTU
  exact hTU k row col

end Matrix
