/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic
public import ReasLib.Optimization.Lasserre

/-!
# Lasserre relaxations of fractional stable sets

The Lasserre relaxation of `FRAC(G)` imposes positive semidefiniteness on
the localizing matrices for the vertex bounds and edge inequalities. At
level `t ≥ 1`, these conditions on normalized order-`t + 1` moment vectors
are equivalent to vanishing of every moment indexed by a non-independent
vertex set of size at most `2 * t + 2`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 10.4.2.
-/

public section

namespace ReasLib.Optimization.IntegerProgramming.LasserreFRAC

universe u

variable {V : Type u} [DecidableEq V]
variable (G : SimpleGraph V)

/-- The localizing matrix for the nonnegativity constraint `x_a ≥ 0` in `FRAC(G)`. -/
def fracVertexNonnegLocalizingMatrix
    (t : ℕ) (y : Finset V → ℝ) (a : V) :
    Matrix {I : Finset V // I.card ≤ t} {J : Finset V // J.card ≤ t} ℝ :=
  fun I J ↦ y (insert a (I ∪ J))

/-- The localizing matrix for the upper-bound constraint `1 - x_a ≥ 0` in `FRAC(G)`. -/
def fracVertexSlackLocalizingMatrix
    (t : ℕ) (y : Finset V → ℝ) (a : V) :
    Matrix {I : Finset V // I.card ≤ t} {J : Finset V // J.card ≤ t} ℝ :=
  fun I J ↦ y (I ∪ J) - y (insert a (I ∪ J))

/-- The localizing matrix for the edge inequality `1 - x_a - x_b ≥ 0` in `FRAC(G)`. -/
def fracEdgeSlackLocalizingMatrix
    (t : ℕ) (y : Finset V → ℝ) (a b : V) :
    Matrix {I : Finset V // I.card ≤ t} {J : Finset V // J.card ≤ t} ℝ :=
  fun I J ↦ y (I ∪ J) - y (insert a (I ∪ J)) - y (insert b (I ∪ J))

/-- The graph-specific Lasserre step `K_t(FRAC(G))`: a normalized order-`t + 1`
subset-moment vector in `K_t t` whose order-`t` localizing matrices for the defining
inequalities of `FRAC(G)` are positive semidefinite. -/
def fracLasserreRelaxation
    (t : ℕ) : Set (Finset V → ℝ) :=
  {y | y ∈ K_t t ∧
      (∀ a : V, (fracVertexNonnegLocalizingMatrix t y a).PosSemidef) ∧
      (∀ a : V, (fracVertexSlackLocalizingMatrix t y a).PosSemidef) ∧
      ∀ ⦃a b : V⦄, G.Adj a b → (fracEdgeSlackLocalizingMatrix t y a b).PosSemidef}

/-- Membership in `fracLasserreRelaxation G t` means belonging to the canonical order-`t + 1`
moment relaxation `K_t t` together with the order-`t` positive-semidefinite localizing-matrix
constraints for `FRAC(G)`. -/
theorem memFracLasserreRelaxationIff
    (t : ℕ) (y : Finset V → ℝ) :
    y ∈ fracLasserreRelaxation G t ↔
      y ∈ K_t t ∧
        (∀ a : V, (fracVertexNonnegLocalizingMatrix t y a).PosSemidef) ∧
        (∀ a : V, (fracVertexSlackLocalizingMatrix t y a).PosSemidef) ∧
        ∀ ⦃a b : V⦄, G.Adj a b → (fracEdgeSlackLocalizingMatrix t y a b).PosSemidef :=
  Iff.rfl

omit [DecidableEq V] in
/-- Every finite set that is not independent contains two adjacent vertices. -/
lemma exists_adj_of_not_isIndepSet
    {I : Finset V} (hI : ¬ G.IsIndepSet I) :
    ∃ a ∈ I, ∃ b ∈ I, G.Adj a b := by
  -- Rewrite non-independence into the existence of two adjacent vertices inside `I`.
  rw [SimpleGraph.isIndepSet_iff] at hI
  simp only [Set.Pairwise, Finset.mem_coe] at hI
  push Not at hI
  rcases hI with ⟨a, ha, b, hb, _, hab⟩
  exact ⟨a, ha, b, hb, hab⟩

/-- Positive-semidefinite localizing constraints force moments of non-independent sets of size at most `t + 1` to vanish. -/
lemma smallNonstableMoment_eq_zero_of_memFracLasserre
    {t : ℕ} {y : Finset V → ℝ}
    (hy : y ∈ fracLasserreRelaxation G t)
    {I : Finset V}
    (hIcard : I.card ≤ t + 1)
    (hI : ¬ G.IsIndepSet I) :
    y I = 0 := by
  obtain ⟨hyK, hVertexNonneg, _, hEdgeSlack⟩ := (memFracLasserreRelaxationIff (G := G) t y).1 hy
  obtain ⟨a, haI, b, hbI, hab⟩ := exists_adj_of_not_isIndepSet (G := G) hI
  have habne : a ≠ b := hab.ne
  have hbne : b ≠ a := by simpa [eq_comm] using habne
  have hbErase : b ∈ I.erase a := by
    simp [hbI, hbne]
  have hEraseCard : (I.erase a).card ≤ t := by
    have hCardEq : (I.erase a).card + 1 = I.card := Finset.card_erase_add_one haI
    omega
  let K : {J : Finset V // J.card ≤ t} := ⟨I.erase a, hEraseCard⟩
  have hNonnegDiag :
      0 ≤ (fracVertexNonnegLocalizingMatrix t y a) K K :=
    (hVertexNonneg a).diag_nonneg (i := K)
  have hEdgeDiag :
      0 ≤ (fracEdgeSlackLocalizingMatrix t y a b) K K :=
    (hEdgeSlack hab).diag_nonneg (i := K)
  have hyNonneg : 0 ≤ y I := by
    -- The vertex nonnegativity localizing matrix reads off the `I`-coordinate on this diagonal.
    simpa [fracVertexNonnegLocalizingMatrix, K, haI] using hNonnegDiag
  have hyNonpos : 0 ≤ -y I := by
    -- The edge-slack diagonal collapses to `-y I` because `b` is already in `I.erase a`.
    simpa [fracEdgeSlackLocalizingMatrix, K, haI, hbErase] using hEdgeDiag
  linarith

/-- A non-independent finite set of size at most `2 * t + 2` is the union of two sets of size at most `t + 1`, one of which is non-independent. -/
lemma existsSmallNonstableUnion
    {t : ℕ} (ht : 1 ≤ t)
    {I : Finset V}
    (hIcard : I.card ≤ 2 * t + 2)
    (hI : ¬ G.IsIndepSet I) :
    ∃ I₁ I₂ : Finset V,
      I = I₁ ∪ I₂ ∧
      I₁.card ≤ t + 1 ∧
      I₂.card ≤ t + 1 ∧
      ¬ G.IsIndepSet I₁ := by
  classical
  obtain ⟨a, haI, b, hbI, hab⟩ := exists_adj_of_not_isIndepSet (G := G) hI
  have habne : a ≠ b := hab.ne
  have hbne : b ≠ a := by simpa [eq_comm] using habne
  have hbErase : b ∈ I.erase a := by
    simp [hbI, hbne]
  let R : Finset V := (I.erase a).erase b
  have hRcard :
      R.card + 2 = I.card := by
    -- Removing the adjacent witnesses leaves the remaining vertices of `I`.
    have hEraseA : (I.erase a).card + 1 = I.card := Finset.card_erase_add_one haI
    have hEraseB : R.card + 1 = (I.erase a).card := by
      simpa [R] using Finset.card_erase_add_one hbErase
    omega
  by_cases hRsmall : R.card ≤ t - 1
  · -- If the remainder is already short, keep all of `I` in the non-stable part.
    refine ⟨I, ∅, by simp, ?_, by simp, hI⟩
    omega
  · -- Otherwise choose exactly `t - 1` remaining vertices to join the adjacent pair.
    have hLower : t - 1 ≤ R.card := Nat.le_of_not_ge hRsmall
    obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hLower
    let I₁ : Finset V := insert a (insert b J)
    let I₂ : Finset V := I \ I₁
    have hJInI : J ⊆ I :=
      hJsub.trans <| (Finset.erase_subset b (I.erase a)).trans (Finset.erase_subset a I)
    have haNotJ : a ∉ J := by
      intro haJ
      have : a ∈ R := hJsub haJ
      simp [R] at this
    have hbNotJ : b ∉ J := by
      intro hbJ
      have : b ∈ R := hJsub hbJ
      simp [R] at this
    have haNotInsertBJ : a ∉ insert b J := by
      simp [haNotJ, habne]
    have hI₁sub : I₁ ⊆ I := by
      intro x hx
      simp only [I₁, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact haI
      rcases hx with rfl | hx
      · exact hbI
      · exact hJInI hx
    have hI₁card : I₁.card ≤ t + 1 := by
      -- `I₁` consists of the chosen `t - 1` vertices together with the adjacent pair `a,b`.
      dsimp [I₁]
      rw [Finset.card_insert_of_notMem haNotInsertBJ, Finset.card_insert_of_notMem hbNotJ, hJcard]
      omega
    have hI₂card : I₂.card ≤ t + 1 := by
      -- The complement carries the remaining vertices inside the `2 * t + 2` bound.
      have hCardEq : I₂.card = I.card - I₁.card := by
        simp [I₂, Finset.card_sdiff_of_subset hI₁sub]
      have hI₁cardEq : I₁.card = t + 1 := by
        dsimp [I₁]
        rw [Finset.card_insert_of_notMem haNotInsertBJ, Finset.card_insert_of_notMem hbNotJ, hJcard]
        omega
      rw [hCardEq, hI₁cardEq]
      omega
    have hNonstable : ¬ G.IsIndepSet I₁ := by
      -- The adjacent pair `a,b` remains inside `I₁`.
      intro hI₁
      rw [SimpleGraph.isIndepSet_iff] at hI₁
      have haI₁ : a ∈ I₁ := by simp [I₁]
      have hbI₁ : b ∈ I₁ := by simp [I₁]
      exact (hI₁ haI₁ hbI₁ habne) hab
    refine ⟨I₁, I₂, ?_, hI₁card, hI₂card, hNonstable⟩
    -- Reassemble `I` from the chosen non-stable part and its complement.
    symm
    exact Finset.union_sdiff_of_subset hI₁sub

/-- The vertex nonnegativity localizing matrix is a principal submatrix of the moment matrix. -/
lemma fracVertexNonnegPosSemidef_of_mem_K_t
    {t : ℕ} {y : Finset V → ℝ}
    (hyK : y ∈ K_t t) (a : V) :
    (fracVertexNonnegLocalizingMatrix t y a).PosSemidef := by
  let e :
      {I : Finset V // I.card ≤ t} →
        {J : Finset V // J.card ≤ t + 1} :=
    fun I ↦ ⟨insert a I.1, (Finset.card_insert_le a I.1).trans (Nat.succ_le_succ I.2)⟩
  have hSub :
      (lasserre_moment_matrix t y).submatrix e e =
        fracVertexNonnegLocalizingMatrix t y a := by
    -- The chosen principal submatrix records exactly the coordinates `y (insert a (I ∪ J))`.
    ext I J
    simp [e, fracVertexNonnegLocalizingMatrix, lasserre_moment_matrix,
      Finset.insert_union]
  -- Restrict the moment matrix along the map `I ↦ insert a I`.
  rw [← hSub]
  exact (K_t.posSemidef hyK).submatrix e

/-- Adjoining zero rows and columns to a positive-semidefinite matrix preserves positive semidefiniteness. -/
lemma fromBlocksZeroPosSemidef
    {α β : Type*}
    {L : Matrix α α ℝ} (hL : L.PosSemidef) :
    (Matrix.fromBlocks L 0 0 (0 : Matrix β β ℝ)).PosSemidef := by
  refine ⟨?_, ?_⟩
  · -- The zero-extension keeps the Hermitian block structure of `L`.
    have hZeroCross : Matrix.conjTranspose (0 : Matrix α β ℝ) = (0 : Matrix β α ℝ) := by
      simp
    exact Matrix.IsHermitian.fromBlocks hL.1 hZeroCross Matrix.isHermitian_zero
  · intro x
    let xL : α →₀ ℝ := Finsupp.comapDomain Sum.inl x Sum.inl_injective.injOn
    let xR : β →₀ ℝ := Finsupp.comapDomain Sum.inr x Sum.inr_injective.injOn
    have hx : xL.sumElim xR = x := by
      -- Split the test vector into its left and right components once and for all.
      simp [xL, xR]
    -- The zero blocks discard every term involving the right component.
    rw [← hx]
    simpa [Finsupp.sum, Finsupp.sumElim, Finset.sum_disjSum,
      Matrix.fromBlocks] using hL.2 xL

/-- If the block matrix with blocks `A, B, B, B` is positive semidefinite, then `A - B` is positive semidefinite. -/
lemma twoBlockDifferencePosSemidef
    {α : Type*} {A B : Matrix α α ℝ}
    (hBlock : (Matrix.fromBlocks A B B B).PosSemidef) :
    (A - B).PosSemidef := by
  refine ⟨?_, ?_⟩
  · -- The diagonal principal blocks show that both `A` and `B` are Hermitian.
    have hA : A.IsHermitian := by
      convert hBlock.1.submatrix Sum.inl using 1 <;> ext i j <;> rfl
    have hB : B.IsHermitian := by
      convert hBlock.1.submatrix Sum.inr using 1 <;> ext i j <;> rfl
    exact hA.sub hB
  · intro x
    have hDifference :
        x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * (A - B) i j * xj) =
          x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) -
            x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * B i j * xj) := by
      -- Distribute the finite quadratic-form sum over matrix subtraction.
      simp [Finsupp.sum, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hDifference, sub_nonneg]
    -- Testing the block matrix on `(-x, x)` leaves precisely the quadratic form of `A - B`.
    simpa [Finsupp.sum, Finsupp.sumElim, Finset.sum_disjSum,
      Matrix.fromBlocks, Finset.sum_add_distrib, Finset.sum_neg_distrib] using
      hBlock.2 ((-x).sumElim x)

/-- The union of two finite sets of cardinality at most `t` has cardinality at most `2 * t`. -/
lemma card_union_le_two_mul
    {t : ℕ} {I J : Finset V}
    (hI : I.card ≤ t) (hJ : J.card ≤ t) :
    (I ∪ J).card ≤ 2 * t := by
  -- The union cannot be larger than the sum of the two cardinalities.
  have hUnion : (I ∪ J).card ≤ I.card + J.card := Finset.card_union_le I J
  omega

/-- If `a` belongs to `U`, then `y U - y (insert a U) = 0`. -/
lemma vertexSlackValue_eq_zero_of_mem
    {y : Finset V → ℝ} {a : V} {U : Finset V}
    (haU : a ∈ U) :
    y U - y (insert a U) = 0 := by
  -- Once `a` is already present, the two coordinates coincide.
  simp [haU]

omit [DecidableEq V] in
/-- A set of cardinality at most `2 * t + 2` containing adjacent vertices has zero moment under the stated vanishing hypothesis. -/
lemma momentValue_eq_zero_of_containsAdj
    {t : ℕ} {y : Finset V → ℝ}
    (hzero : ∀ I : Finset V, I.card ≤ 2 * t + 2 → ¬ G.IsIndepSet I → y I = 0)
    {a b : V} (hab : G.Adj a b)
    {U : Finset V}
    (haU : a ∈ U) (hbU : b ∈ U)
    (hU : U.card ≤ 2 * t + 2) :
    y U = 0 := by
  -- Any set containing an edge is automatically non-stable.
  apply hzero U hU
  intro hInd
  rw [SimpleGraph.isIndepSet_iff] at hInd
  exact (hInd haU hbU hab.ne) hab

/-- The subtype of finite sets of cardinality at most `t` indexes order-`t` localizing matrices. -/
abbrev localizingIdx (t : ℕ) :=
  {I : Finset V // I.card ≤ t}

/-- The subtype of order-`t` localizing indices whose sets avoid `a`. -/
abbrev vertexAvoidIdx (t : ℕ) (a : V) :=
  {I : localizingIdx (V := V) t // a ∉ I.1}

/-- The subtype of order-`t` localizing indices whose sets contain `a`. -/
abbrev vertexHitIdx (t : ℕ) (a : V) :=
  {I : localizingIdx (V := V) t // ¬ a ∉ I.1}

/-- The subtype of order-`t` localizing indices whose sets avoid both endpoints. -/
abbrev edgeAvoidIdx (t : ℕ) (a b : V) :=
  {I : localizingIdx (V := V) t // a ∉ I.1 ∧ b ∉ I.1}

/-- The subtype of order-`t` localizing indices whose sets meet at least one endpoint. -/
abbrev edgeHitIdx (t : ℕ) (a b : V) :=
  {I : localizingIdx (V := V) t // ¬ (a ∉ I.1 ∧ b ∉ I.1)}

/-- The vertex-slack matrix restricted to indices whose sets avoid `a`. -/
def vertexSlackReducedMatrix
    (t : ℕ) (y : Finset V → ℝ) (a : V) :
    Matrix (vertexAvoidIdx (V := V) t a) (vertexAvoidIdx (V := V) t a) ℝ :=
  fun I J ↦ y (I.1.1 ∪ J.1.1) - y (insert a (I.1.1 ∪ J.1.1))

/-- The edge-slack matrix restricted to indices whose sets avoid both endpoints. -/
def edgeSlackReducedMatrix
    (t : ℕ) (y : Finset V → ℝ) (a b : V) :
    Matrix (edgeAvoidIdx (V := V) t a b) (edgeAvoidIdx (V := V) t a b) ℝ :=
  fun I J ↦ y (I.1.1 ∪ J.1.1) - y (insert a (I.1.1 ∪ J.1.1)) -
    y (insert b (I.1.1 ∪ J.1.1))

/-- The three-block matrix has diagonal blocks `A`, `B`, `C` and off-diagonal blocks determined by `B` and `C`. -/
def edgeThreeBlockMatrix
    {α : Type*} (A B C : Matrix α α ℝ) :
    Matrix (α ⊕ (α ⊕ α)) (α ⊕ (α ⊕ α)) ℝ
  | Sum.inl i, Sum.inl j => A i j
  | Sum.inl i, Sum.inr (Sum.inl j) => B i j
  | Sum.inl i, Sum.inr (Sum.inr j) => C i j
  | Sum.inr (Sum.inl i), Sum.inl j => B i j
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => B i j
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
  | Sum.inr (Sum.inr i), Sum.inl j => C i j
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => C i j

/-- Positive semidefiniteness of the three-block matrix implies positive semidefiniteness of `A - B - C`. -/
lemma threeBlockDifferencePosSemidef
    {α : Type*} {A B C : Matrix α α ℝ}
    (hBlock : (edgeThreeBlockMatrix A B C).PosSemidef) :
    (A - B - C).PosSemidef := by
  refine ⟨?_, ?_⟩
  · -- Each diagonal block is Hermitian because it is a principal submatrix.
    have hA : A.IsHermitian := by
      convert hBlock.1.submatrix Sum.inl using 1 <;> ext i j <;> rfl
    have hB : B.IsHermitian := by
      convert hBlock.1.submatrix (fun i ↦ Sum.inr (Sum.inl i)) using 1 <;> ext i j <;> rfl
    have hC : C.IsHermitian := by
      convert hBlock.1.submatrix (fun i ↦ Sum.inr (Sum.inr i)) using 1 <;> ext i j <;> rfl
    exact (hA.sub hB).sub hC
  · intro x
    have hDifference :
        x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * (A - B - C) i j * xj) =
          x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) -
            x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * B i j * xj) -
              x.sum (fun i xi ↦ x.sum fun j xj ↦ star xi * C i j * xj) := by
      -- Distribute the finite quadratic-form sum over the two matrix subtractions.
      simp [Finsupp.sum, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    have hTest := hBlock.2 ((-x).sumElim (x.sumElim x))
    -- The test vector `(-x, x, x)` cancels both duplicated diagonal blocks.
    simp [Finsupp.sum, Finsupp.sumElim, Finset.sum_disjSum,
      edgeThreeBlockMatrix, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hTest
    rw [hDifference]
    simp only [star_trivial, Finsupp.sum]
    linarith

/-- For endpoint-avoiding localizing indices, adjoining both adjacent endpoints gives a zero moment under the stated vanishing hypothesis. -/
lemma edgeAvoidInsertedPair_eq_zero
    {t : ℕ} {y : Finset V → ℝ}
    (hzero : ∀ I : Finset V, I.card ≤ 2 * t + 2 → ¬ G.IsIndepSet I → y I = 0)
    {a b : V} (hab : G.Adj a b)
    (I J : edgeAvoidIdx (V := V) t a b) :
    y (insert a (insert b (I.1.1 ∪ J.1.1))) = 0 := by
  have hUnion : (I.1.1 ∪ J.1.1).card ≤ 2 * t := card_union_le_two_mul I.1.2 J.1.2
  have hCard :
      (insert a (insert b (I.1.1 ∪ J.1.1))).card ≤ 2 * t + 2 := by
    have hInsertB :
        (insert b (I.1.1 ∪ J.1.1)).card ≤ (I.1.1 ∪ J.1.1).card + 1 :=
      Finset.card_insert_le b (I.1.1 ∪ J.1.1)
    have hInsertA :
        (insert a (insert b (I.1.1 ∪ J.1.1))).card ≤ (insert b (I.1.1 ∪ J.1.1)).card + 1 :=
      Finset.card_insert_le a (insert b (I.1.1 ∪ J.1.1))
    omega
  -- The enlarged set contains the edge `{a,b}`, so the vanishing hypothesis applies.
  exact momentValue_eq_zero_of_containsAdj (G := G) hzero hab (by simp) (by simp) hCard

/-- Splitting localizing indices according to membership of `a` identifies the vertex-slack matrix with a zero-extension of its avoiding block. -/
lemma vertexSlackReindex_eq_fromBlocksZero
    {t : ℕ} {y : Finset V → ℝ} (a : V) :
    (Matrix.reindex
        (Equiv.sumCompl fun I : localizingIdx (V := V) t ↦ a ∉ I.1).symm
        (Equiv.sumCompl fun I : localizingIdx (V := V) t ↦ a ∉ I.1).symm
        (fracVertexSlackLocalizingMatrix t y a)) =
      Matrix.fromBlocks (vertexSlackReducedMatrix (V := V) t y a) 0 0
        (0 : Matrix (vertexHitIdx (V := V) t a) (vertexHitIdx (V := V) t a) ℝ) := by
  classical
  ext i j
  rcases i with I | I <;> rcases j with J | J
  · -- The endpoint-avoiding block is exactly the reduced matrix.
    simp [Matrix.reindex_apply, fracVertexSlackLocalizingMatrix, vertexSlackReducedMatrix,
      Equiv.sumCompl_apply_inl]
  · -- Any column index containing `a` forces the slack entry to vanish.
    have haJ : a ∈ J.1.1 := by simpa using J.2
    have haU : a ∈ I.1.1 ∪ J.1.1 := Finset.mem_union.mpr (Or.inr haJ)
    simpa [Matrix.reindex_apply, Matrix.fromBlocks, fracVertexSlackLocalizingMatrix,
      Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr] using
      vertexSlackValue_eq_zero_of_mem (y := y) (a := a) haU
  · -- Any row index containing `a` forces the slack entry to vanish.
    have haI : a ∈ I.1.1 := by simpa using I.2
    have haU : a ∈ I.1.1 ∪ J.1.1 := Finset.mem_union.mpr (Or.inl haI)
    simpa [Matrix.reindex_apply, Matrix.fromBlocks, fracVertexSlackLocalizingMatrix,
      Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr] using
      vertexSlackValue_eq_zero_of_mem (y := y) (a := a) haU
  · -- If both indices hit `a`, the same vanishing argument still applies.
    have haI : a ∈ I.1.1 := by simpa using I.2
    have haU : a ∈ I.1.1 ∪ J.1.1 := Finset.mem_union.mpr (Or.inl haI)
    simpa [Matrix.reindex_apply, Matrix.fromBlocks, fracVertexSlackLocalizingMatrix,
      Equiv.sumCompl_apply_inr] using
      vertexSlackValue_eq_zero_of_mem (y := y) (a := a) haU

/-- The vertex-slack block on endpoint-avoiding indices is positive semidefinite. -/
lemma vertexSlackReducedPosSemidef
    {t : ℕ} {y : Finset V → ℝ}
    (hyK : y ∈ K_t t) (a : V) :
    (vertexSlackReducedMatrix (V := V) t y a).PosSemidef := by
  let A : Matrix (vertexAvoidIdx (V := V) t a) (vertexAvoidIdx (V := V) t a) ℝ :=
    fun I J ↦ y (I.1.1 ∪ J.1.1)
  let B : Matrix (vertexAvoidIdx (V := V) t a) (vertexAvoidIdx (V := V) t a) ℝ :=
    fun I J ↦ y (insert a (I.1.1 ∪ J.1.1))
  have hBaseCard (I : vertexAvoidIdx (V := V) t a) : I.1.1.card ≤ t + 1 :=
    I.1.2.trans (Nat.le_succ t)
  have hInsertCard (I : vertexAvoidIdx (V := V) t a) : (insert a I.1.1).card ≤ t + 1 :=
    (Finset.card_insert_le a I.1.1).trans (Nat.succ_le_succ I.1.2)
  let e :
      vertexAvoidIdx (V := V) t a ⊕ vertexAvoidIdx (V := V) t a →
        {I : Finset V // I.card ≤ t + 1}
    | Sum.inl I => ⟨I.1.1, hBaseCard I⟩
    | Sum.inr I => ⟨insert a I.1.1, hInsertCard I⟩
  have hBlockEq :
      (lasserre_moment_matrix t y).submatrix e e = Matrix.fromBlocks A B B B := by
    -- The two embeddings expose the moment blocks `A, B, B, B`.
    ext i j
    rcases i with I | I <;> rcases j with J | J <;>
      simp [e, A, B, lasserre_moment_matrix, Matrix.fromBlocks, Finset.union_insert,
        Finset.union_comm]
  have hBlockPsd : (Matrix.fromBlocks A B B B).PosSemidef := by
    rw [← hBlockEq]
    exact (K_t.posSemidef hyK).submatrix e
  -- The generic two-block test gives `A - B`, which is the reduced vertex-slack matrix.
  change (A - B).PosSemidef
  exact twoBlockDifferencePosSemidef hBlockPsd

/-- If a localizing union contains `a` or `b`, the edge-slack scalar vanishes under the stated small-set hypothesis. -/
lemma edgeSlackValue_eq_zero_of_containsEndpoint
    {t : ℕ} {y : Finset V → ℝ}
    (hzero : ∀ I : Finset V, I.card ≤ 2 * t + 2 → ¬ G.IsIndepSet I → y I = 0)
    {a b : V} (hab : G.Adj a b)
    {U : Finset V}
    (hU : U.card ≤ 2 * t)
    (hhit : a ∈ U ∨ b ∈ U) :
    y U - y (insert a U) - y (insert b U) = 0 := by
  -- Split on which endpoint is already present and apply the vanishing hypothesis to the set
  -- that visibly contains the edge.
  by_cases haU : a ∈ U
  · by_cases hbU : b ∈ U
    · have hyU : y U = 0 := by
        exact momentValue_eq_zero_of_containsAdj (G := G) hzero hab haU hbU (by omega)
      simp [haU, hbU, hyU]
    · have hyInsertB : y (insert b U) = 0 := by
        have haInsert : a ∈ insert b U := by simp [haU]
        have hbInsert : b ∈ insert b U := by simp
        have hCardInsert : (insert b U).card ≤ 2 * t + 2 := by
          have hInsert : (insert b U).card ≤ U.card + 1 := Finset.card_insert_le b U
          omega
        exact momentValue_eq_zero_of_containsAdj (G := G) hzero hab haInsert hbInsert
          hCardInsert
      simp [haU, hyInsertB]
  · have hbU : b ∈ U := by
      rcases hhit with hhit | hhit
      · exact (haU hhit).elim
      · exact hhit
    have hyInsertA : y (insert a U) = 0 := by
      have haInsert : a ∈ insert a U := by simp
      have hbInsert : b ∈ insert a U := by simp [hbU]
      have hCardInsert : (insert a U).card ≤ 2 * t + 2 := by
        have hInsert : (insert a U).card ≤ U.card + 1 := Finset.card_insert_le a U
        omega
      exact momentValue_eq_zero_of_containsAdj (G := G) hzero hab haInsert hbInsert hCardInsert
    simp [hbU, hyInsertA]

/-- Splitting localizing indices according to membership of `a` or `b` identifies the edge-slack matrix with a zero-extension of its avoiding block. -/
lemma edgeSlackReindex_eq_fromBlocksZero
    {t : ℕ} {y : Finset V → ℝ}
    (hzero : ∀ I : Finset V, I.card ≤ 2 * t + 2 → ¬ G.IsIndepSet I → y I = 0)
    {a b : V} (hab : G.Adj a b) :
    (Matrix.reindex
        (Equiv.sumCompl fun I : localizingIdx (V := V) t ↦ a ∉ I.1 ∧ b ∉ I.1).symm
        (Equiv.sumCompl fun I : localizingIdx (V := V) t ↦ a ∉ I.1 ∧ b ∉ I.1).symm
        (fracEdgeSlackLocalizingMatrix t y a b)) =
      Matrix.fromBlocks (edgeSlackReducedMatrix (V := V) t y a b) 0 0
        (0 : Matrix (edgeHitIdx (V := V) t a b) (edgeHitIdx (V := V) t a b) ℝ) := by
  classical
  ext i j
  rcases i with I | I <;> rcases j with J | J
  · -- The endpoint-avoiding block is exactly the reduced edge-slack matrix.
    simp [Matrix.reindex_apply, fracEdgeSlackLocalizingMatrix, edgeSlackReducedMatrix,
      Equiv.sumCompl_apply_inl]
  · -- A hit column already contains one endpoint, so the edge-slack entry vanishes.
    have hU : (I.1.1 ∪ J.1.1).card ≤ 2 * t := card_union_le_two_mul I.1.2 J.1.2
    have hhitJ : a ∈ J.1.1 ∨ b ∈ J.1.1 := by
      by_cases haJ : a ∈ J.1.1
      · exact Or.inl haJ
      · have hbJ : b ∈ J.1.1 := by
          by_contra hbJ
          exact J.2 ⟨haJ, hbJ⟩
        exact Or.inr hbJ
    have hhitU : a ∈ I.1.1 ∪ J.1.1 ∨ b ∈ I.1.1 ∪ J.1.1 := by
      rcases hhitJ with haJ | hbJ
      · exact Or.inl (Finset.mem_union.mpr (Or.inr haJ))
      · exact Or.inr (Finset.mem_union.mpr (Or.inr hbJ))
    simpa [Matrix.reindex_apply, Matrix.fromBlocks, fracEdgeSlackLocalizingMatrix,
      Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr] using
      edgeSlackValue_eq_zero_of_containsEndpoint (G := G) (t := t) (y := y) hzero hab hU hhitU
  · -- A hit row already contains one endpoint, so the same vanishing applies.
    have hU : (I.1.1 ∪ J.1.1).card ≤ 2 * t := card_union_le_two_mul I.1.2 J.1.2
    have hhitI : a ∈ I.1.1 ∨ b ∈ I.1.1 := by
      by_cases haI : a ∈ I.1.1
      · exact Or.inl haI
      · have hbI : b ∈ I.1.1 := by
          by_contra hbI
          exact I.2 ⟨haI, hbI⟩
        exact Or.inr hbI
    have hhitU : a ∈ I.1.1 ∪ J.1.1 ∨ b ∈ I.1.1 ∪ J.1.1 := by
      rcases hhitI with haI | hbI
      · exact Or.inl (Finset.mem_union.mpr (Or.inl haI))
      · exact Or.inr (Finset.mem_union.mpr (Or.inl hbI))
    simpa [Matrix.reindex_apply, Matrix.fromBlocks, fracEdgeSlackLocalizingMatrix,
      Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr] using
      edgeSlackValue_eq_zero_of_containsEndpoint (G := G) (t := t) (y := y) hzero hab hU hhitU
  · -- When both indices hit, one endpoint is already present in the row block.
    have hU : (I.1.1 ∪ J.1.1).card ≤ 2 * t := card_union_le_two_mul I.1.2 J.1.2
    have hhitI : a ∈ I.1.1 ∨ b ∈ I.1.1 := by
      by_cases haI : a ∈ I.1.1
      · exact Or.inl haI
      · have hbI : b ∈ I.1.1 := by
          by_contra hbI
          exact I.2 ⟨haI, hbI⟩
        exact Or.inr hbI
    have hhitU : a ∈ I.1.1 ∪ J.1.1 ∨ b ∈ I.1.1 ∪ J.1.1 := by
      rcases hhitI with haI | hbI
      · exact Or.inl (Finset.mem_union.mpr (Or.inl haI))
      · exact Or.inr (Finset.mem_union.mpr (Or.inl hbI))
    simpa [Matrix.reindex_apply, Matrix.fromBlocks, fracEdgeSlackLocalizingMatrix,
      Equiv.sumCompl_apply_inr] using
      edgeSlackValue_eq_zero_of_containsEndpoint (G := G) (t := t) (y := y) hzero hab hU hhitU

/-- The edge-slack block on sets avoiding both endpoints is positive semidefinite. -/
lemma edgeSlackReducedPosSemidef
    {t : ℕ} {y : Finset V → ℝ}
    (hyK : y ∈ K_t t)
    (hzero : ∀ I : Finset V, I.card ≤ 2 * t + 2 → ¬ G.IsIndepSet I → y I = 0)
    {a b : V} (hab : G.Adj a b) :
    (edgeSlackReducedMatrix (V := V) t y a b).PosSemidef := by
  let A : Matrix (edgeAvoidIdx (V := V) t a b) (edgeAvoidIdx (V := V) t a b) ℝ :=
    fun I J ↦ y (I.1.1 ∪ J.1.1)
  let B : Matrix (edgeAvoidIdx (V := V) t a b) (edgeAvoidIdx (V := V) t a b) ℝ :=
    fun I J ↦ y (insert a (I.1.1 ∪ J.1.1))
  let C : Matrix (edgeAvoidIdx (V := V) t a b) (edgeAvoidIdx (V := V) t a b) ℝ :=
    fun I J ↦ y (insert b (I.1.1 ∪ J.1.1))
  have hBaseCard (I : edgeAvoidIdx (V := V) t a b) : I.1.1.card ≤ t + 1 :=
    I.1.2.trans (Nat.le_succ t)
  have hInsertACard (I : edgeAvoidIdx (V := V) t a b) :
      (insert a I.1.1).card ≤ t + 1 :=
    (Finset.card_insert_le a I.1.1).trans (Nat.succ_le_succ I.1.2)
  have hInsertBCard (I : edgeAvoidIdx (V := V) t a b) :
      (insert b I.1.1).card ≤ t + 1 :=
    (Finset.card_insert_le b I.1.1).trans (Nat.succ_le_succ I.1.2)
  let e :
      edgeAvoidIdx (V := V) t a b ⊕
          (edgeAvoidIdx (V := V) t a b ⊕ edgeAvoidIdx (V := V) t a b) →
        {I : Finset V // I.card ≤ t + 1}
    | Sum.inl I => ⟨I.1.1, hBaseCard I⟩
    | Sum.inr (Sum.inl I) => ⟨insert a I.1.1, hInsertACard I⟩
    | Sum.inr (Sum.inr I) => ⟨insert b I.1.1, hInsertBCard I⟩
  have hBlockEq :
      (lasserre_moment_matrix t y).submatrix e e = edgeThreeBlockMatrix A B C := by
    -- The three embeddings expose the `A`, `B`, and `C` moment blocks; adjacency kills the
    -- two mixed endpoint blocks.
    ext i j
    rcases i with I | (I | I)
    · rcases j with J | (J | J)
      · simp [e, A, edgeThreeBlockMatrix, lasserre_moment_matrix]
      · simp [e, B, edgeThreeBlockMatrix, lasserre_moment_matrix, Finset.union_insert]
      · simp [e, C, edgeThreeBlockMatrix, lasserre_moment_matrix, Finset.union_insert]
    · rcases j with J | (J | J)
      · simp [e, B, edgeThreeBlockMatrix, lasserre_moment_matrix, Finset.union_insert,
          Finset.union_comm]
      · simp [e, B, edgeThreeBlockMatrix, lasserre_moment_matrix, Finset.union_insert,
          Finset.union_comm]
      · have hMixed := edgeAvoidInsertedPair_eq_zero (G := G) hzero hab I J
        simpa [e, edgeThreeBlockMatrix, lasserre_moment_matrix, Finset.union_insert,
          Finset.insert_union, Finset.insert_comm, Finset.union_assoc, Finset.union_left_comm,
          Finset.union_comm] using hMixed
    · rcases j with J | (J | J)
      · simp [e, C, edgeThreeBlockMatrix, lasserre_moment_matrix, Finset.union_insert,
          Finset.union_comm]
      · have hMixed := edgeAvoidInsertedPair_eq_zero (G := G) hzero hab J I
        simpa [e, edgeThreeBlockMatrix, lasserre_moment_matrix, Finset.union_insert,
          Finset.insert_union, Finset.insert_comm, Finset.union_assoc, Finset.union_left_comm,
          Finset.union_comm] using hMixed
      · simp [e, C, edgeThreeBlockMatrix, lasserre_moment_matrix, Finset.union_insert,
          Finset.union_comm]
  have hBlockPsd : (edgeThreeBlockMatrix A B C).PosSemidef := by
    rw [← hBlockEq]
    exact (K_t.posSemidef hyK).submatrix e
  -- The generic three-block test yields the reduced edge-slack matrix `A - B - C`.
  change (A - B - C).PosSemidef
  exact threeBlockDifferencePosSemidef hBlockPsd

/-- Membership in `K_t` yields positive semidefiniteness of the vertex-slack localizing matrix. -/
lemma fracVertexSlackPosSemidef_of_zeroOnSmallNonstable
    {t : ℕ} {y : Finset V → ℝ}
    (hyK : y ∈ K_t t)
    (a : V) :
    (fracVertexSlackLocalizingMatrix t y a).PosSemidef := by
  classical
  -- Route correction: reduce to the block `A - B` cut from the moment matrix on sets avoiding
  -- `a`; rows indexed by sets containing `a` vanish, so the full matrix is a zero-extension.
  let Idx := {I : Finset V // I.card ≤ t}
  let p : Idx → Prop := fun I => a ∉ I.1
  have hLpsd : (vertexSlackReducedMatrix (V := V) t y a).PosSemidef := by
    simpa using vertexSlackReducedPosSemidef (V := V) hyK a
  have hReindex :
      (Matrix.reindex (Equiv.sumCompl p).symm (Equiv.sumCompl p).symm
          (fracVertexSlackLocalizingMatrix t y a)) =
        Matrix.fromBlocks (vertexSlackReducedMatrix (V := V) t y a) 0 0
          (0 : Matrix (vertexHitIdx (V := V) t a) (vertexHitIdx (V := V) t a) ℝ) := by
    simpa [Idx, p] using vertexSlackReindex_eq_fromBlocksZero (V := V) (y := y) (t := t) a
  have hReindexedPsd :
      (Matrix.reindex (Equiv.sumCompl p).symm (Equiv.sumCompl p).symm
        (fracVertexSlackLocalizingMatrix t y a)).PosSemidef := by
    rw [hReindex]
    exact fromBlocksZeroPosSemidef hLpsd
  have hSub :
      ((fracVertexSlackLocalizingMatrix t y a).submatrix
        (Equiv.sumCompl p) (Equiv.sumCompl p)).PosSemidef := by
    simpa [Matrix.reindex_apply] using hReindexedPsd
  exact (Matrix.posSemidef_submatrix_equiv (Equiv.sumCompl p)).mp hSub

/-- Vanishing on small non-independent sets yields positive semidefiniteness of the edge-slack localizing matrix. -/
lemma fracEdgeSlackPosSemidef_of_zeroOnSmallNonstable
    {t : ℕ} {y : Finset V → ℝ}
    (hyK : y ∈ K_t t)
    (hzero : ∀ I : Finset V, I.card ≤ 2 * t + 2 → ¬ G.IsIndepSet I → y I = 0)
    {a b : V} (hab : G.Adj a b) :
    (fracEdgeSlackLocalizingMatrix t y a b).PosSemidef := by
  classical
  -- Route correction: reduce to the block `A - B - C` on sets avoiding both endpoints, then use
  -- `hzero` to show the `ab`-cross block vanishes.
  let Idx := {I : Finset V // I.card ≤ t}
  let p : Idx → Prop := fun I => a ∉ I.1 ∧ b ∉ I.1
  have hLpsd : (edgeSlackReducedMatrix (V := V) t y a b).PosSemidef := by
    simpa using edgeSlackReducedPosSemidef (G := G) (V := V) hyK hzero hab
  have hReindex :
      (Matrix.reindex (Equiv.sumCompl p).symm (Equiv.sumCompl p).symm
          (fracEdgeSlackLocalizingMatrix t y a b)) =
        Matrix.fromBlocks (edgeSlackReducedMatrix (V := V) t y a b) 0 0
          (0 : Matrix (edgeHitIdx (V := V) t a b) (edgeHitIdx (V := V) t a b) ℝ) := by
    simpa [Idx, p] using
      edgeSlackReindex_eq_fromBlocksZero (G := G) (y := y) (t := t) hzero hab
  have hReindexedPsd :
      (Matrix.reindex (Equiv.sumCompl p).symm (Equiv.sumCompl p).symm
        (fracEdgeSlackLocalizingMatrix t y a b)).PosSemidef := by
    rw [hReindex]
    exact fromBlocksZeroPosSemidef hLpsd
  have hSub :
      ((fracEdgeSlackLocalizingMatrix t y a b).submatrix
        (Equiv.sumCompl p) (Equiv.sumCompl p)).PosSemidef := by
    simpa [Matrix.reindex_apply] using hReindexedPsd
  exact (Matrix.posSemidef_submatrix_equiv (Equiv.sumCompl p)).mp hSub

/-- The order-`t` FRAC(G) Lasserre relaxation equals the set of normalized subset-moment vectors
vanishing on every non-independent vertex set of size at most `2 * t + 2`. -/
theorem fracLasserreRelaxationEqKtAndSmallNonstableZeroSet
    {t : ℕ} (ht : 1 ≤ t) :
    fracLasserreRelaxation G t =
      {y | y ∈ K_t t ∧
          ∀ I : Finset V, I.card ≤ 2 * t + 2 → ¬ G.IsIndepSet I → y I = 0} := by
  ext y
  constructor
  · intro hy
    obtain ⟨hyK, -, -, -⟩ := (memFracLasserreRelaxationIff (G := G) t y).1 hy
    refine ⟨hyK, ?_⟩
    intro I hIcard hI
    obtain ⟨I₁, I₂, hUnion, hI₁card, hI₂card, hI₁⟩ :=
      existsSmallNonstableUnion (G := G) ht hIcard hI
    have hI₁zero :
        y I₁ = 0 :=
      smallNonstableMoment_eq_zero_of_memFracLasserre (G := G) hy hI₁card hI₁
    -- Proposition 10.13 propagates the vanishing from the non-stable part to the whole union.
    rw [hUnion]
    exact k_t_union_eq_zero_of_eq_zero hyK hI₁card hI₂card hI₁zero
  · intro hy
    rcases hy with ⟨hyK, hzero⟩
    refine (memFracLasserreRelaxationIff (G := G) t y).2 ?_
    refine ⟨hyK, ?_, ?_, ?_⟩
    · intro a
      exact fracVertexNonnegPosSemidef_of_mem_K_t hyK a
    · intro a
      exact fracVertexSlackPosSemidef_of_zeroOnSmallNonstable hyK a
    · intro a b hab
      exact fracEdgeSlackPosSemidef_of_zeroOnSmallNonstable (G := G) hyK hzero hab

end ReasLib.Optimization.IntegerProgramming.LasserreFRAC
