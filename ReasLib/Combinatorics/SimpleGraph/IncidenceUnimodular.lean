/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.Incidence
public import ReasLib.LinearAlgebra.Matrix.SparseColumnBicoloring
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Tactic.NormNum

public section

open scoped BigOperators

universe u

namespace SimpleGraph

variable {V : Type u} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## Column sparsity -/

/-- Every entry of the edge-indexed incidence matrix is `0` or `1`. -/
lemma edgeIncMatrix_hasZeroOneNegOneEntries :
    HasZeroOneNegOneEntries (G.edgeIncMatrix ℤ) := by
  -- The edge-indexed incidence matrix is a row/column restriction of the `0/1` incidence matrix.
  rw [hasZeroOneNegOneEntries_iff]
  intro v e
  rw [SimpleGraph.edgeIncMatrix, Matrix.submatrix_apply]
  by_cases h : (e : Sym2 V) ∈ G.incidenceSet v
  · right
    left
    exact G.incMatrix_of_mem_incidenceSet (R := ℤ) h
  · left
    exact G.incMatrix_of_notMem_incidenceSet (R := ℤ) h

/-- Each column of a row-restricted edge-incidence matrix has support of
size at most two. -/
lemma edgeIncMatrix_submatrix_colSupport_le_two
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (row : ι ↪ V) :
    Matrix.HasAtMostTwoNonzeroEntriesPerColumn ((G.edgeIncMatrix ℤ).submatrix row id) := by
  classical
  intro e
  let s : Finset ι :=
    Finset.univ.filter fun i ↦ ((G.edgeIncMatrix ℤ).submatrix row id) i e ≠ 0
  have hs : s.image row ⊆ (e : Sym2 V).toFinset := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    simpa using
      edgeIncMatrix_submatrix_mem_edge_of_ne_zero (G := G) row (i := i) (e := e)
        ((Finset.mem_filter.mp hi).2)
  -- The restricted column support injects into the two endpoints of the underlying edge.
  calc
    (Finset.univ.filter fun i ↦ ((G.edgeIncMatrix ℤ).submatrix row id) i e ≠ 0).card = s.card := by
      simp [s]
    _ = (s.image row).card := by
      symm
      exact Finset.card_image_of_injective s row.injective
    _ ≤ ((e : Sym2 V).toFinset).card := Finset.card_le_card hs
    _ = 2 := by
      exact Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet e.prop)
    _ ≤ 2 := le_rfl

/-! ## Equitable row bicolorings -/

/-- A Boolean coloring of the vertices induces an equitable row-bicoloring
on every finite row restriction of the edge-incidence matrix. -/
lemma edgeIncMatrix_submatrix_equitable_of_coloring
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (row : ι ↪ V) (c : G.Coloring Bool) :
    ∃ red blue : Finset ι,
      is_equitable_row_bicoloring ((G.edgeIncMatrix ℤ).submatrix row id) red blue := by
  classical
  let B : Matrix ι G.edgeSet ℤ := (G.edgeIncMatrix ℤ).submatrix row id
  let red : Finset ι := Finset.univ.filter fun i ↦ c (row i) = true
  let blue : Finset ι := Finset.univ.filter fun i ↦ c (row i) = false
  refine ⟨red, blue, ?_⟩
  rw [is_equitable_row_bicoloring_iff]
  refine ⟨?_, ?_, ?_⟩
  · -- The red and blue rows are disjoint because a Boolean color cannot be both values.
    rw [Finset.disjoint_left]
    intro i hiRed hiBlue
    have hRed : c (row i) = true := (Finset.mem_filter.mp hiRed).2
    have hBlue : c (row i) = false := (Finset.mem_filter.mp hiBlue).2
    simp [hRed] at hBlue
  · -- Every selected row gets one of the two Boolean colors.
    ext i
    by_cases hi : c (row i) = true
    · simp [red, blue, hi]
    · have hi' : c (row i) = false := by
        cases hci : c (row i) <;> simp_all
      simp [red, blue, hi, hi']
  · intro e
    let support : Finset ι := Finset.univ.filter fun i ↦ B i e ≠ 0
    have hsupportCard : support.card ≤ 2 := by
      exact edgeIncMatrix_submatrix_colSupport_le_two (G := G) row e
    have hcases : support.card = 0 ∨ support.card = 1 ∨ support.card = 2 := by
      omega
    rcases hcases with hzero | hone | htwo
    · have hsupport : support = ∅ := Finset.card_eq_zero.mp hzero
      have hsZero : ∀ i : ι, B i e = 0 := by
        intro i
        by_contra hne
        have hi : i ∈ support := by
          simp [support, hne]
        simp [hsupport] at hi
      -- No selected row is incident to this edge, so the column difference is `0`.
      have hredSum : red.sum (fun i ↦ B i e) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        exact hsZero i
      have hblueSum : blue.sum (fun i ↦ B i e) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro i hi
        exact hsZero i
      left
      rw [row_bicoloring_difference_apply, hredSum, hblueSum]
      norm_num
    · obtain ⟨i, hsupport⟩ := Finset.card_eq_one.mp hone
      have hiSupport : i ∈ support := by
        simp [hsupport]
      have hnonzero : B i e ≠ 0 := (Finset.mem_filter.mp hiSupport).2
      have hentry : B i e = 1 := by
        exact edgeIncMatrix_submatrix_eq_one_of_ne_zero (G := G) row hnonzero
      have hsZero : ∀ i' : ι, i' ≠ i → B i' e = 0 := by
        intro i' hi'
        by_contra hne
        have hi'Support : i' ∈ support := by
          simp [support, hne]
        have : i' = i := by
          simpa [hsupport] using hi'Support
        exact hi' this
      by_cases hci : c (row i) = true
      · have hiRed : i ∈ red := by simp [red, hci]
        have hnotBlue : i ∉ blue := by simp [blue, hci]
        have hredSum : red.sum (fun i' ↦ B i' e) = 1 := by
          -- With a unique nonzero row colored red, the red sum is exactly that entry.
          calc
            red.sum (fun i' ↦ B i' e) = B i e := by
              simpa [B, red, hci] using
                Finset.sum_eq_ite (s := red) (f := fun i' ↦ B i' e) i
                  (fun i' _ hi' ↦ hsZero i' hi')
            _ = 1 := hentry
        have hblueSum : blue.sum (fun i' ↦ B i' e) = 0 := by
          -- No blue row contributes at the unique nonzero position.
          calc
            blue.sum (fun i' ↦ B i' e) = if i ∈ blue then B i e else 0 := by
              exact
                Finset.sum_eq_ite (s := blue) (f := fun i' ↦ B i' e) i
                  (fun i' _ hi' ↦ hsZero i' hi')
            _ = 0 := by simp [hnotBlue]
        right
        left
        rw [row_bicoloring_difference_apply, hredSum, hblueSum]
        norm_num
      · have hci' : c (row i) = false := by
          cases hcol : c (row i) <;> simp_all
        have hiBlue : i ∈ blue := by simp [blue, hci']
        have hnotRed : i ∉ red := by simp [red, hci]
        have hredSum : red.sum (fun i' ↦ B i' e) = 0 := by
          -- No red row contributes at the unique nonzero position.
          calc
            red.sum (fun i' ↦ B i' e) = if i ∈ red then B i e else 0 := by
              exact
                Finset.sum_eq_ite (s := red) (f := fun i' ↦ B i' e) i
                  (fun i' _ hi' ↦ hsZero i' hi')
            _ = 0 := by simp [hnotRed]
        have hblueSum : blue.sum (fun i' ↦ B i' e) = 1 := by
          -- The unique nonzero row now lies in the blue class.
          calc
            blue.sum (fun i' ↦ B i' e) = B i e := by
              simpa [B, blue, hci'] using
                Finset.sum_eq_ite (s := blue) (f := fun i' ↦ B i' e) i
                  (fun i' _ hi' ↦ hsZero i' hi')
            _ = 1 := hentry
        right
        right
        rw [row_bicoloring_difference_apply, hredSum, hblueSum]
        norm_num
    · obtain ⟨i, j, hij, hsupport⟩ := Finset.card_eq_two.mp htwo
      have hiSupport : i ∈ support := by simp [hsupport]
      have hjSupport : j ∈ support := by simp [hsupport, hij]
      have hnonzeroI : B i e ≠ 0 := (Finset.mem_filter.mp hiSupport).2
      have hnonzeroJ : B j e ≠ 0 := (Finset.mem_filter.mp hjSupport).2
      have hentryI : B i e = 1 := by
        exact edgeIncMatrix_submatrix_eq_one_of_ne_zero (G := G) row hnonzeroI
      have hentryJ : B j e = 1 := by
        exact edgeIncMatrix_submatrix_eq_one_of_ne_zero (G := G) row hnonzeroJ
      have hsZero : ∀ k : ι, k ≠ i → k ≠ j → B k e = 0 := by
        intro k hki hkj
        by_contra hne
        have hkSupport : k ∈ support := by
          simp [support, hne]
        have : k = i ∨ k = j := by
          simpa [hsupport] using hkSupport
        cases this with
        | inl hk => exact hki hk
        | inr hk => exact hkj hk
      have hIncI : (e : Sym2 V) ∈ G.incidenceSet (row i) := by
        exact (edgeIncMatrix_submatrix_ne_zero_iff (G := G) row).1 hnonzeroI
      have hIncJ : (e : Sym2 V) ∈ G.incidenceSet (row j) := by
        exact (edgeIncMatrix_submatrix_ne_zero_iff (G := G) row).1 hnonzeroJ
      have hAdj : G.Adj (row i) (row j) := by
        exact G.adj_of_mem_incidenceSet (row.injective.ne hij) hIncI hIncJ
      have hColorNe : c (row i) ≠ c (row j) := c.valid hAdj
      by_cases hci : c (row i) = true
      · have hcj : c (row j) = false := by
          cases hcj' : c (row j) with
          | false => simp [hcj']
          | true =>
              exfalso
              exact hColorNe (by simp [hci, hcj'])
        have hiRed : i ∈ red := by simp [red, hci]
        have hjBlue : j ∈ blue := by simp [blue, hcj]
        have hnotBlueI : i ∉ blue := by simp [blue, hci]
        have hnotRedJ : j ∉ red := by simp [red, hcj]
        have hredZero :
            ∀ k ∈ red, k ≠ i → B k e = 0 := by
          intro k hk hki
          by_cases hkj : k = j
          · exact False.elim (hnotRedJ (hkj ▸ hk))
          · exact hsZero k hki hkj
        have hblueZero :
            ∀ k ∈ blue, k ≠ j → B k e = 0 := by
          intro k hk hkj
          by_cases hki : k = i
          · exact False.elim (hnotBlueI (hki ▸ hk))
          · exact hsZero k hki hkj
        have hredSum : red.sum (fun k ↦ B k e) = 1 := by
          -- Exactly one red endpoint survives in this column.
          calc
            red.sum (fun k ↦ B k e) = B i e := by
              simpa [B, red, hci] using
                Finset.sum_eq_ite (s := red) (f := fun k ↦ B k e) i
                  (fun k hk hki ↦ hredZero k hk hki)
            _ = 1 := hentryI
        have hblueSum : blue.sum (fun k ↦ B k e) = 1 := by
          -- Exactly one blue endpoint survives in this column.
          calc
            blue.sum (fun k ↦ B k e) = B j e := by
              simpa [B, blue, hcj] using
                Finset.sum_eq_ite (s := blue) (f := fun k ↦ B k e) j
                  (fun k hk hkj ↦ hblueZero k hk hkj)
            _ = 1 := hentryJ
        left
        rw [row_bicoloring_difference_apply, hredSum, hblueSum]
        norm_num
      · have hci' : c (row i) = false := by
          cases hcol : c (row i) <;> simp_all
        have hcj : c (row j) = true := by
          cases hcj' : c (row j) with
          | false =>
              exfalso
              exact hColorNe (by simp [hci', hcj'])
          | true => simp [hcj']
        have hiBlue : i ∈ blue := by simp [blue, hci']
        have hjRed : j ∈ red := by simp [red, hcj]
        have hnotRedI : i ∉ red := by simp [red, hci']
        have hnotBlueJ : j ∉ blue := by simp [blue, hcj]
        have hredZero :
            ∀ k ∈ red, k ≠ j → B k e = 0 := by
          intro k hk hkj
          by_cases hki : k = i
          · exact False.elim (hnotRedI (hki ▸ hk))
          · exact hsZero k hki hkj
        have hblueZero :
            ∀ k ∈ blue, k ≠ i → B k e = 0 := by
          intro k hk hki
          by_cases hkj : k = j
          · exact False.elim (hnotBlueJ (hkj ▸ hk))
          · exact hsZero k hki hkj
        have hredSum : red.sum (fun k ↦ B k e) = 1 := by
          -- The red endpoint is `j`, so the red sum is still `1`.
          calc
            red.sum (fun k ↦ B k e) = B j e := by
              simpa [B, red, hcj] using
                Finset.sum_eq_ite (s := red) (f := fun k ↦ B k e) j
                  (fun k hk hkj ↦ hredZero k hk hkj)
            _ = 1 := hentryJ
        have hblueSum : blue.sum (fun k ↦ B k e) = 1 := by
          -- The blue endpoint is `i`, so the blue sum is also `1`.
          calc
            blue.sum (fun k ↦ B k e) = B i e := by
              simpa [B, blue, hci'] using
                Finset.sum_eq_ite (s := blue) (f := fun k ↦ B k e) i
                  (fun k hk hki ↦ hblueZero k hk hki)
            _ = 1 := hentryI
        left
        rw [row_bicoloring_difference_apply, hredSum, hblueSum]
        norm_num

/-- A bipartition yields equitable row-bicolorings on every finite row
restriction of the edge-incidence matrix. -/
lemma edgeIncMatrix_submatrix_equitable_of_isBipartiteWith
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (row : ι ↪ V) {U W : Set V} (hUW : G.IsBipartiteWith U W) :
    ∃ red blue : Finset ι,
      is_equitable_row_bicoloring ((G.edgeIncMatrix ℤ).submatrix row id) red blue := by
  -- Convert the bipartition witness into a Boolean coloring, then use the coloring helper.
  obtain ⟨cFin⟩ := hUW.isBipartite
  let c : G.Coloring Bool := recolorOfEquiv G finTwoEquiv cFin
  exact edgeIncMatrix_submatrix_equitable_of_coloring (G := G) row c

/-- In an equitable row-bicoloring of a row-restricted edge-incidence
matrix, the two endpoints of any represented edge lie in opposite color classes. -/
lemma edgeIncMatrix_submatrix_adj_opposite_of_equitable
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (row : ι ↪ V) {red blue : Finset ι}
    (hColor : is_equitable_row_bicoloring ((G.edgeIncMatrix ℤ).submatrix row id) red blue) :
    ∀ {i j : ι}, G.Adj (row i) (row j) → (i ∈ red ∧ j ∈ blue) ∨ (i ∈ blue ∧ j ∈ red) := by
  classical
  rcases (is_equitable_row_bicoloring_iff.1 hColor) with ⟨hDisj, _hCover, hBalance⟩
  intro i j hij
  have hij' : i ≠ j := by
    intro hEq
    exact G.ne_of_adj hij (congrArg row hEq)
  have hiColor := is_equitable_row_bicoloring.mem_red_or_mem_blue hColor i
  have hjColor := is_equitable_row_bicoloring.mem_red_or_mem_blue hColor j
  rcases hiColor with hiRed | hiBlue
  · rcases hjColor with hjRed | hjBlue
    · exfalso
      let B : Matrix ι G.edgeSet ℤ := (G.edgeIncMatrix ℤ).submatrix row id
      let e : G.edgeSet := ⟨s(row i, row j), hij⟩
      let f : ι → ℤ := fun k ↦ B k e
      have hBi : B i e = 1 := by
        unfold B e
        simpa using edgeIncMatrix_submatrix_apply_left (G := G) row hij
      have hBj : B j e = 1 := by
        unfold B e
        simpa using edgeIncMatrix_submatrix_apply_right (G := G) row hij
      have hPairSubset : ({i, j} : Finset ι) ⊆ red := by
        simp [Finset.insert_subset_iff, hiRed, hjRed]
      have hredSum : red.sum f = 2 := by
        -- If both endpoints are red, the red rows contribute exactly the two endpoint ones.
        rw [← Finset.sum_subset (s₁ := ({i, j} : Finset ι)) (s₂ := red) hPairSubset]
        · rw [Finset.sum_pair hij', hBi, hBj]
          norm_num
        · intro k hkRed hkPair
          have hki : k ≠ i := by
            intro hki
            exact hkPair (by simp [hki])
          have hkj : k ≠ j := by
            intro hkj
            exact hkPair (by simp [hkj])
          exact edgeIncMatrix_submatrix_apply_of_ne_endpoints (G := G) row hij hki hkj
      have hnotBlueI : i ∉ blue := by
        exact Finset.disjoint_left.mp hDisj hiRed
      have hnotBlueJ : j ∉ blue := by
        exact Finset.disjoint_left.mp hDisj hjRed
      have hblueSum : blue.sum f = 0 := by
        -- No blue row can contribute, since the only nonzero rows are the two red endpoints.
        rw [← Finset.sum_subset (s₁ := (∅ : Finset ι)) (s₂ := blue) (by simp)]
        · simp
        · intro k hkBlue _hk
          by_cases hki : k = i
          · exact False.elim (hnotBlueI (hki ▸ hkBlue))
          · by_cases hkj : k = j
            · exact False.elim (hnotBlueJ (hkj ▸ hkBlue))
            · exact edgeIncMatrix_submatrix_apply_of_ne_endpoints (G := G) row hij hki hkj
      have hDiff :
          row_bicoloring_difference ((G.edgeIncMatrix ℤ).submatrix row id) red blue e = 2 := by
        rw [row_bicoloring_difference_apply, hredSum, hblueSum]
        norm_num
      have hBad := hBalance e
      rw [hDiff] at hBad
      norm_num at hBad
    · exact Or.inl ⟨hiRed, hjBlue⟩
  · rcases hjColor with hjRed | hjBlue
    · exact Or.inr ⟨hiBlue, hjRed⟩
    · exfalso
      let B : Matrix ι G.edgeSet ℤ := (G.edgeIncMatrix ℤ).submatrix row id
      let e : G.edgeSet := ⟨s(row i, row j), hij⟩
      let f : ι → ℤ := fun k ↦ B k e
      have hBi : B i e = 1 := by
        unfold B e
        simpa using edgeIncMatrix_submatrix_apply_left (G := G) row hij
      have hBj : B j e = 1 := by
        unfold B e
        simpa using edgeIncMatrix_submatrix_apply_right (G := G) row hij
      have hnotRedI : i ∉ red := by
        exact fun hiRed ↦ Finset.disjoint_left.mp hDisj hiRed hiBlue
      have hnotRedJ : j ∉ red := by
        exact fun hjRed ↦ Finset.disjoint_left.mp hDisj hjRed hjBlue
      have hPairSubset : ({i, j} : Finset ι) ⊆ blue := by
        simp [Finset.insert_subset_iff, hiBlue, hjBlue]
      have hredSum : red.sum f = 0 := by
        -- No red row can contribute when both endpoints are blue.
        rw [← Finset.sum_subset (s₁ := (∅ : Finset ι)) (s₂ := red) (by simp)]
        · simp
        · intro k hkRed _hk
          by_cases hki : k = i
          · exact False.elim (hnotRedI (hki ▸ hkRed))
          · by_cases hkj : k = j
            · exact False.elim (hnotRedJ (hkj ▸ hkRed))
            · exact edgeIncMatrix_submatrix_apply_of_ne_endpoints (G := G) row hij hki hkj
      have hblueSum : blue.sum f = 2 := by
        -- Both endpoint ones now appear in the blue sum.
        rw [← Finset.sum_subset (s₁ := ({i, j} : Finset ι)) (s₂ := blue) hPairSubset]
        · rw [Finset.sum_pair hij', hBi, hBj]
          norm_num
        · intro k hkBlue hkPair
          have hki : k ≠ i := by
            intro hki
            exact hkPair (by simp [hki])
          have hkj : k ≠ j := by
            intro hkj
            exact hkPair (by simp [hkj])
          exact edgeIncMatrix_submatrix_apply_of_ne_endpoints (G := G) row hij hki hkj
      have hDiff :
          row_bicoloring_difference ((G.edgeIncMatrix ℤ).submatrix row id) red blue e = -2 := by
        rw [row_bicoloring_difference_apply, hredSum, hblueSum]
        norm_num
      have hBad := hBalance e
      rw [hDiff] at hBad
      norm_num at hBad

/-! ## Closed walks and total unimodularity -/

/-- Total unimodularity of the edge-incidence matrix forces every closed
walk to have even length. -/
lemma even_length_of_edgeIncMatrix_isTotallyUnimodular
    (hTU : (G.edgeIncMatrix ℤ).IsTotallyUnimodular) :
    ∀ {u : V} (p : G.Walk u u), Even p.length := by
  intro u p
  classical
  let row : (↑p.support.toFinset) ↪ V := Function.Embedding.subtype fun v : V ↦ v ∈ p.support.toFinset
  let B : Matrix (↑p.support.toFinset) G.edgeSet ℤ := (G.edgeIncMatrix ℤ).submatrix row id
  have hBTU : B.IsTotallyUnimodular := by
    exact hTU.submatrix row id
  have hB01 : HasZeroOneNegOneEntries B := by
    exact (edgeIncMatrix_hasZeroOneNegOneEntries (G := G)).submatrix row id
  have hBcol : Matrix.HasAtMostTwoNonzeroEntriesPerColumn B := by
    simpa [B] using edgeIncMatrix_submatrix_colSupport_le_two (G := G) row
  obtain ⟨red, blue, hColor⟩ :=
    (Matrix.isTotallyUnimodular_iff_equitableRowBicoloring_of_colSupport_le_two
      B hB01 hBcol).1 hBTU
  let s : Set V := (↑p.support.toFinset : Set V)
  let c : (G.induce s).Coloring Bool :=
    Coloring.mk (fun v ↦ decide (v ∈ red)) <| by
      have hDisj : Disjoint red blue := (is_equitable_row_bicoloring_iff.1 hColor).1
      intro v w hvw
      rcases
          edgeIncMatrix_submatrix_adj_opposite_of_equitable
            (G := G) row hColor (i := v) (j := w) (by simpa using! (SimpleGraph.induce_adj.1 hvw))
        with h | h
      · have hwNotRed : w ∉ red := Finset.disjoint_right.mp hDisj h.2
        simp [h.1, hwNotRed]
      · have hvNotRed : v ∉ red := Finset.disjoint_right.mp hDisj h.1
        simp [h.2, hvNotRed]
  have hs : ∀ x ∈ p.support, x ∈ s := by
    intro x hx
    simpa [s] using hx
  -- Induce the walk onto its finite support and read parity from the induced two-coloring.
  have hEvenInduced : Even ((p.induce s hs).length) := by
    exact (c.even_length_iff_congr (p.induce s hs)).2 (by simp)
  have hLength : (p.induce s hs).length = p.length := by
    rw [← SimpleGraph.Walk.length_map (f := (Embedding.induce s).toHom) (p := p.induce s hs)]
    simpa [s] using
      congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.map_induce (w := p) (s := s) hs)
  rwa [hLength] at hEvenInduced

/-- The unsigned integer vertex-by-edge incidence matrix of a simple graph is totally
unimodular if and only if the graph is bipartite. -/
theorem edgeIncMatrix_isTotallyUnimodular_iff_isBipartite :
    (G.edgeIncMatrix ℤ).IsTotallyUnimodular ↔ G.IsBipartite := by
  constructor
  · intro hTU
    -- Localize TU to the support of each closed walk and deduce even cycle parity.
    exact
      (SimpleGraph.two_colorable_iff_forall_loop_even (G := G)).2
        (fun u p ↦
          even_length_of_edgeIncMatrix_isTotallyUnimodular
            (G := G) hTU p)
  · intro hBip
    rcases hBip.exists_isBipartiteWith with ⟨U, W, hUW⟩
    -- The bipartition gives an equitable bicoloring of each finite row restriction.
    exact
      (Matrix.isTotallyUnimodular_iff_equitableRowBicoloring.{u, u, u}
        (G.edgeIncMatrix ℤ)).2 <| by
          intro ι _ _ row
          exact
            edgeIncMatrix_submatrix_equitable_of_isBipartiteWith
              (G := G) row hUW

end SimpleGraph
