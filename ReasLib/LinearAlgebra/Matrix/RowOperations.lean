/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Swap
public import ReasLib.Optimization.IntegerProgramming.EuclideanStepSequence
public import ReasLib.LinearAlgebra.Matrix.IntegerUnimodular

/-!
# Elementary unimodular row operations

Over a commutative ring, row swaps, row sign changes, and additions of
multiples of one row to a distinct row are represented by matrices with
unit determinant. Products of these matrices admit inverses that are
again products of elementary row matrices.

Over the integers, a square matrix has unit determinant exactly when
it is obtainable from the identity by such row operations. The proof uses
Euclidean steps to reduce the first column to its greatest common divisor
and then proceeds by induction on the matrix size.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

section RowOperations

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The elementary row-swap matrix exchanging rows `i` and `j` over a commutative ring. -/
abbrev rowSwapMatrix (i j : Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.swap R i j

/-- The elementary row-sign matrix negating row `i` over a commutative ring. -/
def rowNegMatrix (i : Fin n) : Matrix (Fin n) (Fin n) R :=
  fun r c ↦ if r = c then if r = i then (-1 : R) else 1 else 0

/-- The elementary row-addition matrix adding `c` times row `j` to row `i`. -/
def rowAddMatrix (i j : Fin n) (c : R) : Matrix (Fin n) (Fin n) R :=
  fun r k ↦
    if r = i then
      if k = i then 1 else if k = j then c else 0
    else if r = k then 1 else 0

/-- A square matrix is elementary unimodular if it is a row swap, a row sign change,
or a row addition matrix over a commutative ring. -/
def IsElementaryUnimodularRowMatrix (M : Matrix (Fin n) (Fin n) R) : Prop :=
  (∃ i j : Fin n, i ≠ j ∧ M = rowSwapMatrix i j) ∨
    (∃ i : Fin n, M = rowNegMatrix i) ∨
      ∃ i j : Fin n, ∃ c : R, i ≠ j ∧ M = rowAddMatrix i j c

/-- A square matrix is reachable by finitely many left multiplications by elementary row matrices. -/
def reachableByUnimodularRowOps (U : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ ops : List (Matrix (Fin n) (Fin n) R),
    (∀ M ∈ ops, IsElementaryUnimodularRowMatrix M) ∧
      ops.foldl (fun A E ↦ E * A) (1 : Matrix (Fin n) (Fin n) R) = U

/-- The determinant of a row-swap matrix is a unit. -/
theorem isUnit_det_rowSwapMatrix (R : Type*) [CommRing R] (i j : Fin n) :
    IsUnit (rowSwapMatrix (R := R) i j).det := by
  have h : rowSwapMatrix i j * rowSwapMatrix i j = (1 : Matrix (Fin n) (Fin n) R) := by
    simpa [rowSwapMatrix] using (swap_mul_self (R := R) i j)
  exact isUnit_det_of_left_inverse h

/-- The determinant of a row-sign matrix is a unit. -/
theorem isUnit_det_rowNegMatrix (R : Type*) [CommRing R] (i : Fin n) :
    IsUnit (rowNegMatrix (R := R) i).det := by
  have hneg :
      rowNegMatrix i =
        (1 : Matrix (Fin n) (Fin n) R).updateRow i
          ((-1 : R) • (1 : Matrix (Fin n) (Fin n) R) i) := by
    ext r k
    by_cases hri : r = i
    · subst r
      by_cases hik : i = k
      · subst k
        simp [rowNegMatrix]
      · simp [rowNegMatrix, hik]
    · by_cases hrk : r = k
      · subst k
        simp [rowNegMatrix, hri]
      · simp [rowNegMatrix, hri, hrk]
  rw [hneg, det_updateRow_smul, updateRow_eq_self, det_one, mul_one]
  show IsUnit (-1 : R)
  exact isUnit_neg_one

/-- The determinant of a row-addition matrix with distinct rows is a unit. -/
theorem isUnit_det_rowAddMatrix (R : Type*) [CommRing R] (i j : Fin n) (c : R) (hij : i ≠ j) :
    IsUnit (rowAddMatrix (R := R) i j c).det := by
  have hadd :
      rowAddMatrix i j c =
        (1 : Matrix (Fin n) (Fin n) R).updateRow i
          ((1 : Matrix (Fin n) (Fin n) R) i +
            c • (1 : Matrix (Fin n) (Fin n) R) j) := by
    ext r k
    by_cases hri : r = i
    · subst r
      by_cases hki : k = i
      · subst k
        simp [rowAddMatrix, hij.symm]
      · by_cases hkj : k = j
        · subst k
          simp [rowAddMatrix, hij, hki]
        · have hik : i ≠ k := Ne.symm hki
          have hjk : j ≠ k := Ne.symm hkj
          simp [rowAddMatrix, hki, hkj, hik, hjk]
    · by_cases hrk : r = k
      · subst k
        simp [rowAddMatrix, hri]
      · simp [rowAddMatrix, hri, hrk]
  rw [hadd, det_updateRow_add_smul_self _ hij c, det_one]
  exact isUnit_one

/-- An elementary unimodular row-operation matrix has a unit determinant. -/
theorem isUnit_det_of_isElementaryUnimodularRowMatrix
    {U : Matrix (Fin n) (Fin n) R}
    (hU : IsElementaryUnimodularRowMatrix U) :
    IsUnit U.det := by
  rcases hU with ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, c, hij, rfl⟩
  · simpa using isUnit_det_rowSwapMatrix R i j
  · simpa using isUnit_det_rowNegMatrix R i
  · simpa using isUnit_det_rowAddMatrix R i j c hij

/-- The identity matrix is reachable by the empty sequence of row operations. -/
theorem reachableByUnimodularRowOps_one :
    reachableByUnimodularRowOps (1 : Matrix (Fin n) (Fin n) R) := by
  refine ⟨[], ?_, ?_⟩
  · intro M hM
    simp at hM
  · rfl

/-- Reachability by row operations is closed under concatenating operation sequences. -/
theorem reachableByUnimodularRowOps_mul
    {U V : Matrix (Fin n) (Fin n) R}
    (hU : reachableByUnimodularRowOps U)
    (hV : reachableByUnimodularRowOps V) :
    reachableByUnimodularRowOps (V * U) := by
  rcases hU with ⟨opsU, hOpsU, hFoldU⟩
  rcases hV with ⟨opsV, hOpsV, hFoldV⟩
  have foldFromInitial
      (ops : List (Matrix (Fin n) (Fin n) R))
      (A : Matrix (Fin n) (Fin n) R) :
      ops.foldl (fun X E ↦ E * X) A =
        ops.foldl (fun X E ↦ E * X) 1 * A := by
    induction ops generalizing A with
    | nil => simp
    | cons E ops ih =>
        simp only [List.foldl_cons]
        calc
          ops.foldl (fun X F ↦ F * X) (E * A) =
              ops.foldl (fun X F ↦ F * X) 1 * (E * A) := ih (E * A)
          _ = (ops.foldl (fun X F ↦ F * X) 1 * E) * A := by
            rw [mul_assoc]
          _ = ops.foldl (fun X F ↦ F * X) E * A := by
            exact congrArg (fun X ↦ X * A) (ih E).symm
          _ = ops.foldl (fun X F ↦ F * X) (E * 1) * A := by
            exact congrArg
              (fun X ↦ ops.foldl (fun Y F ↦ F * Y) X * A) (mul_one E).symm
  refine ⟨opsU ++ opsV, ?_, ?_⟩
  · intro M hM
    rw [List.mem_append] at hM
    cases hM with
    | inl h => exact hOpsU M h
    | inr h => exact hOpsV M h
  · rw [List.foldl_append, hFoldU, foldFromInitial, hFoldV]



/-- Any elementary unimodular row matrix is reachable in one operation. -/
lemma reachableByUnimodularRowOps_of_elementary
    {E : Matrix (Fin n) (Fin n) ℤ}
    (hE : IsElementaryUnimodularRowMatrix E) :
    reachableByUnimodularRowOps E := by
  -- A singleton operation list folds to the given elementary matrix.
  refine ⟨[E], ?_, ?_⟩
  · intro M hM
    simp only [List.mem_singleton] at hM
    subst M
    exact hE
  · simp

/-- The row-addition matrix agrees with the corresponding transvection. -/
lemma rowAddMatrix_eq_transvection
    (i j : Fin n) (c : ℤ) (hij : i ≠ j) :
    rowAddMatrix i j c = Matrix.transvection i j c := by
  -- Both matrices are the identity with the same off-diagonal entry.
  ext r k
  by_cases hri : r = i
  · subst r
    by_cases hki : k = i
    · subst k
      simp [rowAddMatrix, Matrix.transvection, hij.symm]
    · by_cases hkj : k = j
      · subst k
        simp [rowAddMatrix, Matrix.transvection, hij, hki]
      · simp [rowAddMatrix, Matrix.transvection, hki, hkj,
          Ne.symm hki, Ne.symm hkj]
  · by_cases hrk : r = k
    · subst k
      simp [rowAddMatrix, Matrix.transvection, hri, Ne.symm hri]
    · simp [rowAddMatrix, Matrix.transvection, hri, hrk, Ne.symm hri]

/-- A row sign-change matrix is an involution. -/
lemma rowNegMatrix_mul_self (i : Fin n) :
    rowNegMatrix (R := ℤ) i * rowNegMatrix (R := ℤ) i = (1 : Matrix (Fin n) (Fin n) ℤ) := by
  -- Only the common diagonal coordinate contributes to each matrix entry.
  ext r k
  by_cases hrk : r = k
  · subst k
    by_cases hri : r = i
    · subst r
      simp [rowNegMatrix, Matrix.mul_apply]
    · simp [rowNegMatrix, Matrix.mul_apply, hri]
  · simp [rowNegMatrix, Matrix.mul_apply, hrk]

/-- Every elementary unimodular row matrix has an elementary two-sided inverse. -/
lemma elementaryUnimodularRowMatrix_hasInverse
    {E : Matrix (Fin n) (Fin n) ℤ}
    (hE : IsElementaryUnimodularRowMatrix E) :
    ∃ F : Matrix (Fin n) (Fin n) ℤ,
      IsElementaryUnimodularRowMatrix F ∧ E * F = 1 ∧ F * E = 1 := by
  rcases hE with ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, c, hij, rfl⟩
  · -- A row swap is an involution.
    refine ⟨rowSwapMatrix i j, Or.inl ⟨i, j, hij, rfl⟩, ?_, ?_⟩
    · exact Matrix.swap_mul_self i j
    · exact Matrix.swap_mul_self i j
  · -- A row sign change is also an involution.
    refine ⟨rowNegMatrix i, Or.inr (Or.inl ⟨i, rfl⟩), ?_, ?_⟩
    · exact rowNegMatrix_mul_self i
    · exact rowNegMatrix_mul_self i
  · -- Negating the transvection coefficient gives the inverse row addition.
    refine ⟨rowAddMatrix i j (-c), Or.inr (Or.inr ⟨i, j, -c, hij, rfl⟩), ?_, ?_⟩
    · rw [rowAddMatrix_eq_transvection i j c hij,
        rowAddMatrix_eq_transvection i j (-c) hij,
        Matrix.transvection_mul_transvection_same (i := i) (j := j) hij c (-c)]
      simp
    · rw [rowAddMatrix_eq_transvection i j (-c) hij,
        rowAddMatrix_eq_transvection i j c hij,
        Matrix.transvection_mul_transvection_same (i := i) (j := j) hij (-c) c]
      simp

private lemma foldl_leftMul_eq_foldl_one_mul
    (ops : List (Matrix (Fin n) (Fin n) ℤ))
    (A : Matrix (Fin n) (Fin n) ℤ) :
    ops.foldl (fun X E ↦ E * X) A =
      ops.foldl (fun X E ↦ E * X) 1 * A := by
  induction ops generalizing A with
  | nil => simp
  | cons E ops ih =>
      simp only [List.foldl_cons]
      calc
        ops.foldl (fun X F ↦ F * X) (E * A) =
            ops.foldl (fun X F ↦ F * X) 1 * (E * A) := ih (E * A)
        _ = (ops.foldl (fun X F ↦ F * X) 1 * E) * A := by rw [mul_assoc]
        _ = ops.foldl (fun X F ↦ F * X) E * A := by
          exact congrArg (fun X ↦ X * A) (ih E).symm
        _ = ops.foldl (fun X F ↦ F * X) (E * 1) * A := by rw [mul_one]

/-- Every reachable row-operation product has a reachable two-sided inverse. -/
lemma reachableByUnimodularRowOps_hasInverse
    {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : reachableByUnimodularRowOps U) :
    ∃ V : Matrix (Fin n) (Fin n) ℤ,
      reachableByUnimodularRowOps V ∧ U * V = 1 ∧ V * U = 1 := by
  rcases hU with ⟨ops, hOps, rfl⟩
  induction ops with
  | nil =>
      -- The empty product is its own inverse.
      refine ⟨1, reachableByUnimodularRowOps_one, ?_, ?_⟩
      · simp
      · simp
  | cons E ops ih =>
      have hmemE : E ∈ E :: ops := List.mem_cons_self
      have hE : IsElementaryUnimodularRowMatrix E := hOps E hmemE
      have hTail : ∀ M ∈ ops, IsElementaryUnimodularRowMatrix M := by
        intro M hM
        exact hOps M (List.mem_cons_of_mem E hM)
      rcases ih hTail with ⟨V, hV, hTV, hVT⟩
      rcases elementaryUnimodularRowMatrix_hasInverse hE with ⟨F, hF, hEF, hFE⟩
      have hReachF := reachableByUnimodularRowOps_of_elementary hF
      refine ⟨F * V, reachableByUnimodularRowOps_mul hV hReachF, ?_, ?_⟩
      · -- The fold is the tail product followed by the first operation.
        rw [List.foldl_cons, mul_one, foldl_leftMul_eq_foldl_one_mul]
        calc
          (ops.foldl (fun X G ↦ G * X) 1 * E) * (F * V) =
              ops.foldl (fun X G ↦ G * X) 1 * (E * F) * V := by
                simp only [mul_assoc]
          _ = 1 := by rw [hEF, mul_one, hTV]
      · rw [List.foldl_cons, mul_one, foldl_leftMul_eq_foldl_one_mul]
        calc
          (F * V) * (ops.foldl (fun X G ↦ G * X) 1 * E) =
              F * (V * ops.foldl (fun X G ↦ G * X) 1) * E := by
                simp only [mul_assoc]
          _ = 1 := by rw [hVT, mul_one, hFE]

/-- Reachability by unimodular row operations implies a unit determinant. -/
lemma isUnit_det_of_reachableByUnimodularRowOps
    {U : Matrix (Fin n) (Fin n) ℤ}
    (hU : reachableByUnimodularRowOps U) :
    IsUnit U.det := by
  -- A reachable inverse supplies a right inverse, so no determinant calculation is needed.
  rcases reachableByUnimodularRowOps_hasInverse hU with ⟨V, _, hUV, _⟩
  exact Matrix.isUnit_det_of_right_inverse hUV

private lemma reachableByUnimodularRowOps_euclideanStepMatrix_transpose
    (a b : ℤ) :
    reachableByUnimodularRowOps (Int.euclideanStepMatrix a b)ᵀ := by
  have hzeroOne : (0 : Fin 2) ≠ 1 := by decide
  have honeZero : (1 : Fin 2) ≠ 0 := by decide
  have hswap : reachableByUnimodularRowOps
      (rowSwapMatrix (0 : Fin 2) (1 : Fin 2)) :=
    reachableByUnimodularRowOps_of_elementary
      (Or.inl ⟨0, 1, hzeroOne, rfl⟩)
  have hadd : reachableByUnimodularRowOps
      (rowAddMatrix (1 : Fin 2) (0 : Fin 2) (-Int.fdiv a b)) :=
    reachableByUnimodularRowOps_of_elementary
      (Or.inr (Or.inr ⟨1, 0, -Int.fdiv a b, honeZero, rfl⟩))
  have hfactor :
      (Int.euclideanStepMatrix a b)ᵀ =
        rowAddMatrix (1 : Fin 2) (0 : Fin 2) (-Int.fdiv a b) *
          rowSwapMatrix (0 : Fin 2) (1 : Fin 2) := by
    -- The explicit `2 × 2` product is exactly the symmetric Euclidean-step matrix.
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Int.euclideanStepMatrix, rowAddMatrix, Matrix.swap, Matrix.mul_apply]
      · simp [Int.euclideanStepMatrix, rowAddMatrix, Matrix.swap, Matrix.mul_apply]
    · fin_cases j
      · simp [Int.euclideanStepMatrix, rowAddMatrix, Matrix.swap, Matrix.mul_apply]
      · simp [Int.euclideanStepMatrix, rowAddMatrix, Matrix.swap, Matrix.mul_apply]
  rw [hfactor]
  exact reachableByUnimodularRowOps_mul hswap hadd

private lemma reachableByUnimodularRowOps_listProd_transpose
    (L : List (Matrix (Fin n) (Fin n) ℤ))
    (hL : ∀ M ∈ L, reachableByUnimodularRowOps Mᵀ) :
    reachableByUnimodularRowOps L.prodᵀ := by
  induction L with
  | nil =>
      simpa using (reachableByUnimodularRowOps_one (n := n))
  | cons E L ih =>
      have hmemE : E ∈ E :: L := List.mem_cons_self
      have hE : reachableByUnimodularRowOps Eᵀ := hL E hmemE
      have hTail : ∀ M ∈ L, reachableByUnimodularRowOps Mᵀ := by
        intro M hM
        exact hL M (List.mem_cons_of_mem E hM)
      rw [List.prod_cons, Matrix.transpose_mul]
      exact reachableByUnimodularRowOps_mul hE (ih hTail)

private lemma reachableByUnimodularRowOps_euclideanStepProduct_transpose
    (k : ℕ)
    (ab : Fin (k + 1) → ℤ × ℤ) :
    reachableByUnimodularRowOps (Int.euclideanStepProduct k ab)ᵀ := by
  rw [Int.euclideanStepProduct_def]
  apply reachableByUnimodularRowOps_listProd_transpose
  intro M hM
  simp only [List.mem_ofFn] at hM
  rcases hM with ⟨i, rfl⟩
  exact reachableByUnimodularRowOps_euclideanStepMatrix_transpose
    (ab i.castSucc).1 (ab i.castSucc).2

private lemma exists_reachable_pairReduction_to_gcd (a b : ℤ) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℤ,
      reachableByUnimodularRowOps R ∧
        R *ᵥ (![a, b] : Fin 2 → ℤ) = ![(Int.gcd a b : ℤ), 0] := by
  by_cases hnot : a ≠ 0 ∨ b ≠ 0
  · rcases Int.exists_euclideanStepSequence_vecMul_eq_terminal_zero a b hnot with
      ⟨k, ab, hseq, haction⟩
    let P := Int.euclideanStepProduct k ab
    let t := (ab (Fin.last k)).1
    have hP : reachableByUnimodularRowOps Pᵀ :=
      reachableByUnimodularRowOps_euclideanStepProduct_transpose k ab
    have hcolumn : Pᵀ *ᵥ (![a, b] : Fin 2 → ℤ) = ![t, 0] := by
      -- Transposing converts the source row action into the required column action.
      simpa only [Matrix.mulVec_transpose, P, t] using haction
    have habs : Int.natAbs t = Int.gcd a b :=
      Int.euclideanStepSequence_terminal_natAbs_eq_gcd a b k ab hseq
    by_cases ht : 0 ≤ t
    · refine ⟨Pᵀ, hP, ?_⟩
      have htGcd : t = (Int.gcd a b : ℤ) := by
        calc
          t = (Int.natAbs t : ℤ) := (Int.natAbs_of_nonneg ht).symm
          _ = (Int.gcd a b : ℤ) := by exact_mod_cast habs
      simpa only [htGcd] using hcolumn
    · have htNeg : t < 0 := lt_of_not_ge ht
      let D : Matrix (Fin 2) (Fin 2) ℤ := rowNegMatrix 0
      have hD : reachableByUnimodularRowOps D :=
        reachableByUnimodularRowOps_of_elementary
          (Or.inr (Or.inl ⟨0, rfl⟩))
      refine ⟨D * Pᵀ, reachableByUnimodularRowOps_mul hP hD, ?_⟩
      have hnegAction : D *ᵥ (![t, 0] : Fin 2 → ℤ) = ![-t, 0] := by
        -- The sign operation changes only the first coordinate.
        ext i
        fin_cases i
        · simp [D, rowNegMatrix, Matrix.mulVec, dotProduct]
        · simp [D, rowNegMatrix, Matrix.mulVec, dotProduct]
      have hnegGcd : -t = (Int.gcd a b : ℤ) := by
        calc
          -t = (Int.natAbs t : ℤ) :=
            (Int.ofNat_natAbs_of_nonpos (le_of_lt htNeg)).symm
          _ = (Int.gcd a b : ℤ) := by exact_mod_cast habs
      rw [← Matrix.mulVec_mulVec, hcolumn, hnegAction, hnegGcd]
  · have ha : a = 0 := by
      by_contra ha
      exact hnot (Or.inl ha)
    have hb : b = 0 := by
      by_contra hb
      exact hnot (Or.inr hb)
    subst a
    subst b
    refine ⟨1, reachableByUnimodularRowOps_one, ?_⟩
    simp

private def rowOpsLiftTailMatrix
    (S : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Fin.cons
    (Fin.cons 1 (fun _ : Fin n ↦ 0))
    (fun i ↦ Fin.cons 0 (fun j ↦ S i j))

private lemma rowOpsLiftTailMatrix_mul
    (S V : Matrix (Fin n) (Fin n) ℤ) :
    rowOpsLiftTailMatrix (S * V) = rowOpsLiftTailMatrix S * rowOpsLiftTailMatrix V := by
  -- The head coordinate multiplies as the identity and the tail block multiplies as `S * V`.
  ext i j
  cases i using Fin.cases with
  | zero =>
      cases j using Fin.cases with
      | zero => simp [rowOpsLiftTailMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
      | succ j => simp [rowOpsLiftTailMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
  | succ i =>
      cases j using Fin.cases with
      | zero => simp [rowOpsLiftTailMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
      | succ j => simp [rowOpsLiftTailMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma rowOpsLiftTailMatrix_one :
    rowOpsLiftTailMatrix (1 : Matrix (Fin n) (Fin n) ℤ) = 1 := by
  -- Each of the four head/tail blocks is the corresponding identity block.
  ext i j
  cases i using Fin.cases with
  | zero =>
      cases j using Fin.cases with
      | zero => simp [rowOpsLiftTailMatrix]
      | succ j => simp [rowOpsLiftTailMatrix, Fin.ext_iff]
  | succ i =>
      cases j using Fin.cases with
      | zero => simp [rowOpsLiftTailMatrix, Fin.ext_iff]
      | succ j => simp [rowOpsLiftTailMatrix, Matrix.one_apply, Fin.ext_iff]

private lemma rowOpsLiftTailMatrix_rowSwap (i j : Fin n) :
    rowOpsLiftTailMatrix (rowSwapMatrix i j) = rowSwapMatrix i.succ j.succ := by
  -- Both sides fix the head coordinate and exchange precisely the same two tail coordinates.
  ext r k
  cases r using Fin.cases with
  | zero =>
      cases k using Fin.cases with
      | zero =>
          simp [rowOpsLiftTailMatrix, Matrix.swap,
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm
              (Fin.succ_ne_zero j).symm]
      | succ k =>
          simp [rowOpsLiftTailMatrix, Matrix.swap,
            Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm
              (Fin.succ_ne_zero j).symm, (Fin.succ_ne_zero k).symm]
  | succ r =>
      cases k using Fin.cases with
      | zero =>
          by_cases hri : r = i
          · subst r
            simp [rowOpsLiftTailMatrix, Matrix.swap]
          · by_cases hrj : r = j
            · subst r
              simp [rowOpsLiftTailMatrix, Matrix.swap]
            · simp [rowOpsLiftTailMatrix, Matrix.swap,
                Equiv.swap_apply_of_ne_of_ne hri hrj,
                Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hri)
                  ((Fin.succ_injective _).ne hrj)]
      | succ k =>
          by_cases hri : r = i
          · subst r
            simp [rowOpsLiftTailMatrix, Matrix.swap]
          · by_cases hrj : r = j
            · subst r
              simp [rowOpsLiftTailMatrix, Matrix.swap]
            · simp [rowOpsLiftTailMatrix, Matrix.swap,
                Equiv.swap_apply_of_ne_of_ne hri hrj,
                Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne hri)
                  ((Fin.succ_injective _).ne hrj), Fin.ext_iff]

private lemma rowOpsLiftTailMatrix_rowNeg (i : Fin n) :
    rowOpsLiftTailMatrix (rowNegMatrix i) = rowNegMatrix i.succ := by
  -- The head remains positive and the same tail diagonal entry changes sign.
  ext r k
  cases r using Fin.cases with
  | zero =>
      cases k using Fin.cases with
      | zero => simp [rowOpsLiftTailMatrix, rowNegMatrix, Fin.ext_iff]
      | succ k => simp [rowOpsLiftTailMatrix, rowNegMatrix, Fin.ext_iff]
  | succ r =>
      cases k using Fin.cases with
      | zero => simp [rowOpsLiftTailMatrix, rowNegMatrix, Fin.ext_iff]
      | succ k => simp [rowOpsLiftTailMatrix, rowNegMatrix, Fin.ext_iff]

private lemma rowOpsLiftTailMatrix_rowAdd (i j : Fin n) (c : ℤ) :
    rowOpsLiftTailMatrix (rowAddMatrix i j c) = rowAddMatrix i.succ j.succ c := by
  -- The head remains fixed and the same off-diagonal coefficient appears in the tail block.
  ext r k
  cases r using Fin.cases with
  | zero =>
      cases k using Fin.cases with
      | zero => simp [rowOpsLiftTailMatrix, rowAddMatrix, Fin.ext_iff]
      | succ k => simp [rowOpsLiftTailMatrix, rowAddMatrix, Fin.ext_iff]
  | succ r =>
      cases k using Fin.cases with
      | zero => simp [rowOpsLiftTailMatrix, rowAddMatrix, Fin.ext_iff]
      | succ k => simp [rowOpsLiftTailMatrix, rowAddMatrix, Fin.ext_iff]

private lemma reachableByUnimodularRowOps_liftTail
    {S : Matrix (Fin n) (Fin n) ℤ}
    (hS : reachableByUnimodularRowOps S) :
    reachableByUnimodularRowOps (rowOpsLiftTailMatrix S) := by
  rcases hS with ⟨ops, hOps, hFold⟩
  subst S
  induction ops with
  | nil =>
      simpa only [List.foldl_nil, rowOpsLiftTailMatrix_one] using
        (reachableByUnimodularRowOps_one (n := n + 1))
  | cons E ops ih =>
      have hmemE : E ∈ E :: ops := List.mem_cons_self
      have hE : IsElementaryUnimodularRowMatrix E := hOps E hmemE
      have hTail : ∀ M ∈ ops, IsElementaryUnimodularRowMatrix M := by
        intro M hM
        exact hOps M (List.mem_cons_of_mem E hM)
      have hLiftE : IsElementaryUnimodularRowMatrix (rowOpsLiftTailMatrix E) := by
        rcases hE with ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, c, hij, rfl⟩
        · rw [rowOpsLiftTailMatrix_rowSwap]
          exact Or.inl ⟨i.succ, j.succ, (Fin.succ_injective _).ne hij, rfl⟩
        · rw [rowOpsLiftTailMatrix_rowNeg]
          exact Or.inr (Or.inl ⟨i.succ, rfl⟩)
        · rw [rowOpsLiftTailMatrix_rowAdd]
          exact Or.inr (Or.inr ⟨i.succ, j.succ, c, (Fin.succ_injective _).ne hij, rfl⟩)
      rw [List.foldl_cons, mul_one, foldl_leftMul_eq_foldl_one_mul,
        rowOpsLiftTailMatrix_mul]
      exact reachableByUnimodularRowOps_mul
        (reachableByUnimodularRowOps_of_elementary hLiftE) (ih hTail)

private def rowOpsLiftHeadMatrix
    (U : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ :=
  Fin.cons
    (Fin.cons (U 0 0) (Fin.cons (U 0 1) (fun _ : Fin n ↦ 0)))
    (Fin.cons
      (Fin.cons (U 1 0) (Fin.cons (U 1 1) (fun _ : Fin n ↦ 0)))
      (fun i ↦ Fin.cons 0 (Fin.cons 0 (fun j ↦ if i = j then 1 else 0))))

private lemma rowOpsLiftHeadMatrix_mul
    (U W : Matrix (Fin 2) (Fin 2) ℤ) :
    rowOpsLiftHeadMatrix (n := n) (U * W) =
      rowOpsLiftHeadMatrix (n := n) U * rowOpsLiftHeadMatrix (n := n) W := by
  -- The first two coordinates multiply as `U * W`; the remaining block is the identity.
  ext i j
  cases i using Fin.cases with
  | zero =>
      cases j using Fin.cases with
      | zero => simp [rowOpsLiftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
      | succ j =>
          cases j using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
          | succ j => simp [rowOpsLiftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
  | succ i =>
      cases i using Fin.cases with
      | zero =>
          cases j using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
          | succ j =>
              cases j using Fin.cases with
              | zero => simp [rowOpsLiftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
              | succ j => simp [rowOpsLiftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
      | succ i =>
          cases j using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
          | succ j =>
              cases j using Fin.cases with
              | zero => simp [rowOpsLiftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
              | succ j =>
                  by_cases hij : i = j
                  · subst j
                    simp [rowOpsLiftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ]
                  · simp [rowOpsLiftHeadMatrix, Matrix.mul_apply, Fin.sum_univ_succ, hij]

private lemma rowOpsLiftHeadMatrix_one :
    rowOpsLiftHeadMatrix (n := n) (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  -- The explicit head block and the tail block are both identities.
  ext i j
  cases i using Fin.cases with
  | zero =>
      cases j using Fin.cases with
      | zero => simp [rowOpsLiftHeadMatrix, Fin.ext_iff]
      | succ j =>
          cases j using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, Fin.ext_iff]
          | succ j => simp [rowOpsLiftHeadMatrix, Fin.ext_iff]
  | succ i =>
      cases i using Fin.cases with
      | zero =>
          cases j using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, Fin.ext_iff]
          | succ j =>
              cases j using Fin.cases with
              | zero => simp [rowOpsLiftHeadMatrix, Fin.ext_iff]
              | succ j => simp [rowOpsLiftHeadMatrix, Fin.ext_iff]
      | succ i =>
          cases j using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, Fin.ext_iff]
          | succ j =>
              cases j using Fin.cases with
              | zero => simp [rowOpsLiftHeadMatrix, Fin.ext_iff]
              | succ j => simp [rowOpsLiftHeadMatrix, Matrix.one_apply, Fin.ext_iff]

private lemma rowOpsLiftHeadMatrix_rowSwap_zero_one :
    rowOpsLiftHeadMatrix (n := n) (rowSwapMatrix (0 : Fin 2) 1) =
      rowSwapMatrix (0 : Fin (n + 2)) 1 := by
  -- Inspect the two head coordinates and the untouched tail separately.
  ext r k
  cases r using Fin.cases with
  | zero =>
      cases k using Fin.cases with
      | zero => simp [rowOpsLiftHeadMatrix, Matrix.swap, Fin.ext_iff]
      | succ k =>
          cases k using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, Matrix.swap, Fin.ext_iff]
          | succ k => simp [rowOpsLiftHeadMatrix, Matrix.swap, Fin.ext_iff]
  | succ r =>
      cases r using Fin.cases with
      | zero =>
          cases k using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, Matrix.swap, Fin.ext_iff]
          | succ k =>
              cases k using Fin.cases with
              | zero => simp [rowOpsLiftHeadMatrix, Matrix.swap, Fin.ext_iff]
              | succ k => simp [rowOpsLiftHeadMatrix, Matrix.swap, Fin.ext_iff]
      | succ r =>
          cases k using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, Matrix.swap, Equiv.swap_apply_def, Fin.ext_iff]
          | succ k =>
              cases k using Fin.cases with
              | zero => simp [rowOpsLiftHeadMatrix, Matrix.swap, Equiv.swap_apply_def, Fin.ext_iff]
              | succ k =>
                  simp [rowOpsLiftHeadMatrix, Matrix.swap, Equiv.swap_apply_def,
                    Fin.ext_iff]

private lemma rowOpsLiftHeadMatrix_rowSwap_one_zero :
    rowOpsLiftHeadMatrix (n := n) (rowSwapMatrix (1 : Fin 2) 0) =
      rowSwapMatrix (1 : Fin (n + 2)) 0 := by
  -- Swap matrices are symmetric in their two indices.
  simpa only [Matrix.swap_comm] using
    (rowOpsLiftHeadMatrix_rowSwap_zero_one (n := n))

private lemma rowOpsLiftHeadMatrix_rowNeg_zero :
    rowOpsLiftHeadMatrix (n := n) (rowNegMatrix (0 : Fin 2)) =
      rowNegMatrix (0 : Fin (n + 2)) := by
  -- The first diagonal entry is negated and every other diagonal entry remains one.
  ext r k
  cases r using Fin.cases with
  | zero =>
      cases k using Fin.cases with
      | zero => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]
      | succ k =>
          cases k using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, rowNegMatrix]
          | succ k =>
              simp [rowOpsLiftHeadMatrix, rowNegMatrix,
                (Fin.succ_ne_zero k.succ).symm]
  | succ r =>
      cases r using Fin.cases with
      | zero =>
          cases k using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]
          | succ k =>
              cases k using Fin.cases with
              | zero => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]
              | succ k => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]
      | succ r =>
          cases k using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]
          | succ k =>
              cases k using Fin.cases with
              | zero => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]
              | succ k => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]

private lemma rowOpsLiftHeadMatrix_rowNeg_one :
    rowOpsLiftHeadMatrix (n := n) (rowNegMatrix (1 : Fin 2)) =
      rowNegMatrix (1 : Fin (n + 2)) := by
  -- The second diagonal entry is negated and every other diagonal entry remains one.
  ext r k
  cases r using Fin.cases with
  | zero =>
      cases k using Fin.cases with
      | zero => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]
      | succ k =>
          cases k using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]
          | succ k => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]
  | succ r =>
      cases r using Fin.cases with
      | zero =>
          cases k using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]
          | succ k =>
              cases k using Fin.cases with
              | zero => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]
              | succ k => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]
      | succ r =>
          cases k using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]
          | succ k =>
              cases k using Fin.cases with
              | zero => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]
              | succ k => simp [rowOpsLiftHeadMatrix, rowNegMatrix, Fin.ext_iff]

private lemma rowOpsLiftHeadMatrix_rowAdd_zero_one (c : ℤ) :
    rowOpsLiftHeadMatrix (n := n) (rowAddMatrix (0 : Fin 2) 1 c) =
      rowAddMatrix (0 : Fin (n + 2)) 1 c := by
  -- The sole off-diagonal coefficient remains in position `(0, 1)`.
  ext r k
  cases r using Fin.cases with
  | zero =>
      cases k using Fin.cases with
      | zero => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
      | succ k =>
          cases k using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
          | succ k => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
  | succ r =>
      cases r using Fin.cases with
      | zero =>
          cases k using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
          | succ k =>
              cases k using Fin.cases with
              | zero => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
              | succ k => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
      | succ r =>
          cases k using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
          | succ k =>
              cases k using Fin.cases with
              | zero => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
              | succ k => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]

private lemma rowOpsLiftHeadMatrix_rowAdd_one_zero (c : ℤ) :
    rowOpsLiftHeadMatrix (n := n) (rowAddMatrix (1 : Fin 2) 0 c) =
      rowAddMatrix (1 : Fin (n + 2)) 0 c := by
  -- The sole off-diagonal coefficient remains in position `(1, 0)`.
  ext r k
  cases r using Fin.cases with
  | zero =>
      cases k using Fin.cases with
      | zero => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
      | succ k =>
          cases k using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
          | succ k => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
  | succ r =>
      cases r using Fin.cases with
      | zero =>
          cases k using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
          | succ k =>
              cases k using Fin.cases with
              | zero => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
              | succ k => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
      | succ r =>
          cases k using Fin.cases with
          | zero => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
          | succ k =>
              cases k using Fin.cases with
              | zero => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]
              | succ k => simp [rowOpsLiftHeadMatrix, rowAddMatrix, Fin.ext_iff]

private lemma reachableByUnimodularRowOps_liftHead
    {U : Matrix (Fin 2) (Fin 2) ℤ}
    (hU : reachableByUnimodularRowOps U) :
    reachableByUnimodularRowOps (rowOpsLiftHeadMatrix (n := n) U) := by
  rcases hU with ⟨ops, hOps, hFold⟩
  subst U
  induction ops with
  | nil =>
      simpa only [List.foldl_nil, rowOpsLiftHeadMatrix_one] using
        (reachableByUnimodularRowOps_one (n := n + 2))
  | cons E ops ih =>
      have hmemE : E ∈ E :: ops := List.mem_cons_self
      have hE : IsElementaryUnimodularRowMatrix E := hOps E hmemE
      have hTail : ∀ M ∈ ops, IsElementaryUnimodularRowMatrix M := by
        intro M hM
        exact hOps M (List.mem_cons_of_mem E hM)
      have hLiftE : IsElementaryUnimodularRowMatrix
          (rowOpsLiftHeadMatrix (n := n) E) := by
        rcases hE with ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, c, hij, rfl⟩
        · by_cases hi : i = 0
          · have hj : j = 1 := by omega
            subst i
            subst j
            rw [rowOpsLiftHeadMatrix_rowSwap_zero_one]
            have hne : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
            exact Or.inl ⟨0, 1, hne, rfl⟩
          · have hi' : i = 1 := by omega
            have hj : j = 0 := by omega
            subst i
            subst j
            rw [rowOpsLiftHeadMatrix_rowSwap_one_zero]
            have hne : (1 : Fin (n + 2)) ≠ 0 := Fin.zero_ne_one.symm
            exact Or.inl ⟨1, 0, hne, rfl⟩
        · by_cases hi : i = 0
          · subst i
            rw [rowOpsLiftHeadMatrix_rowNeg_zero]
            exact Or.inr (Or.inl ⟨0, rfl⟩)
          · have hi' : i = 1 := by omega
            subst i
            rw [rowOpsLiftHeadMatrix_rowNeg_one]
            exact Or.inr (Or.inl ⟨1, rfl⟩)
        · by_cases hi : i = 0
          · have hj : j = 1 := by omega
            subst i
            subst j
            rw [rowOpsLiftHeadMatrix_rowAdd_zero_one]
            have hne : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
            exact Or.inr (Or.inr ⟨0, 1, c, hne, rfl⟩)
          · have hi' : i = 1 := by omega
            have hj : j = 0 := by omega
            subst i
            subst j
            rw [rowOpsLiftHeadMatrix_rowAdd_one_zero]
            have hne : (1 : Fin (n + 2)) ≠ 0 := Fin.zero_ne_one.symm
            exact Or.inr (Or.inr ⟨1, 0, c, hne, rfl⟩)
      rw [List.foldl_cons, mul_one, foldl_leftMul_eq_foldl_one_mul,
        rowOpsLiftHeadMatrix_mul]
      exact reachableByUnimodularRowOps_mul
        (reachableByUnimodularRowOps_of_elementary hLiftE) (ih hTail)

private lemma rowOpsLiftTailMatrix_mulVec
    (S : Matrix (Fin n) (Fin n) ℤ)
    (x : ℤ)
    (xs : Fin n → ℤ) :
    rowOpsLiftTailMatrix S *ᵥ Fin.cons x xs = Fin.cons x (S *ᵥ xs) := by
  -- Split the output coordinate into its head and tail cases.
  ext i
  cases i using Fin.cases with
  | zero => simp [rowOpsLiftTailMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  | succ i => simp [rowOpsLiftTailMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private lemma rowOpsLiftHeadMatrix_mulVec
    (U : Matrix (Fin 2) (Fin 2) ℤ)
    (x y : ℤ)
    (zs : Fin n → ℤ) :
    rowOpsLiftHeadMatrix (n := n) U *ᵥ Fin.cons x (Fin.cons y zs) =
      Fin.cons ((U *ᵥ (![x, y] : Fin 2 → ℤ)) 0)
        (Fin.cons ((U *ᵥ (![x, y] : Fin 2 → ℤ)) 1) zs) := by
  -- The explicit block matrix separates the first two dot products from every tail coordinate.
  ext i
  cases i using Fin.cases with
  | zero =>
      simp [rowOpsLiftHeadMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  | succ i =>
      cases i using Fin.cases with
      | zero =>
          simp [rowOpsLiftHeadMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      | succ i =>
          simp [rowOpsLiftHeadMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private def integerVectorGcd (a : Fin n → ℤ) : ℤ :=
  Finset.univ.gcd a

private lemma integerVectorGcd_cons (x : ℤ) (xs : Fin n → ℤ) :
    integerVectorGcd (Fin.cons x xs) = Int.gcd x (integerVectorGcd xs) := by
  -- Decompose `Fin (n + 1)` into its head and successor image inside the finite gcd.
  have huniv :
      (Finset.univ : Finset (Fin (n + 1))) = insert 0 (Finset.univ.image Fin.succ) := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp
  rw [integerVectorGcd, huniv, Finset.gcd_insert, Finset.gcd_image, integerVectorGcd]
  have hxs : (Finset.univ : Finset (Fin n)).gcd (fun i => xs i) = integerVectorGcd xs := by rfl
  rw [hxs]
  exact (Int.coe_gcd x (integerVectorGcd xs)).symm

private lemma exists_reachable_rowReduction_to_gcd
    (a : Fin (n + 1) → ℤ) :
    ∃ R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
      reachableByUnimodularRowOps R ∧
        R *ᵥ a = Fin.cons (integerVectorGcd a) (fun _ : Fin n ↦ 0) := by
  induction n with
  | zero =>
      by_cases ha : 0 ≤ a 0
      · refine ⟨1, reachableByUnimodularRowOps_one, ?_⟩
        -- In dimension one, the gcd is the nonnegative value of the sole coordinate.
        ext i
        fin_cases i
        simpa [integerVectorGcd] using (Int.normalize_of_nonneg ha).symm
      · have haNeg : a 0 < 0 := lt_of_not_ge ha
        let D : Matrix (Fin 1) (Fin 1) ℤ := rowNegMatrix 0
        have hD : reachableByUnimodularRowOps D :=
          reachableByUnimodularRowOps_of_elementary
            (Or.inr (Or.inl ⟨0, rfl⟩))
        refine ⟨D, hD, ?_⟩
        -- The sole sign change turns a negative coefficient into its nonnegative gcd.
        ext i
        fin_cases i
        simpa [D, rowNegMatrix, Matrix.mulVec, dotProduct, integerVectorGcd] using
          (Int.normalize_of_nonpos (le_of_lt haNeg)).symm
  | succ n ih =>
      let x : ℤ := a 0
      let xs : Fin (n + 1) → ℤ := Fin.tail a
      rcases ih xs with ⟨S, hS, hSaction⟩
      rcases exists_reachable_pairReduction_to_gcd x (integerVectorGcd xs) with
        ⟨P, hP, hPaction⟩
      let S' := rowOpsLiftTailMatrix S
      let P' := rowOpsLiftHeadMatrix (n := n) P
      have hS' : reachableByUnimodularRowOps S' :=
        reachableByUnimodularRowOps_liftTail hS
      have hP' : reachableByUnimodularRowOps P' :=
        reachableByUnimodularRowOps_liftHead hP
      have haCons : a = Fin.cons x xs := by
        dsimp only [x, xs]
        exact (Fin.cons_self_tail a).symm
      refine ⟨P' * S', reachableByUnimodularRowOps_mul hS' hP', ?_⟩
      -- First normalize the tail; then the lifted pair operation combines its gcd with the head.
      calc
        (P' * S') *ᵥ a = P' *ᵥ (S' *ᵥ a) := by rw [Matrix.mulVec_mulVec]
        _ = P' *ᵥ Fin.cons x (S *ᵥ xs) := by
          rw [haCons]
          dsimp only [S']
          rw [rowOpsLiftTailMatrix_mulVec]
        _ = P' *ᵥ Fin.cons x
            (Fin.cons (integerVectorGcd xs) (fun _ : Fin n ↦ 0)) := by rw [hSaction]
        _ = Fin.cons ((P *ᵥ (![x, integerVectorGcd xs] : Fin 2 → ℤ)) 0)
            (Fin.cons ((P *ᵥ (![x, integerVectorGcd xs] : Fin 2 → ℤ)) 1)
              (fun _ : Fin n ↦ 0)) := by
                exact rowOpsLiftHeadMatrix_mulVec P x (integerVectorGcd xs)
                  (fun _ : Fin n ↦ 0)
        _ = Fin.cons (integerVectorGcd a) (fun _ : Fin (n + 1) ↦ 0) := by
          rw [hPaction, haCons, integerVectorGcd_cons]
          ext i
          cases i using Fin.cases with
          | zero => simp
          | succ i =>
              cases i using Fin.cases with
              | zero => simp
              | succ i => simp

private lemma rowAddMatrix_mul_apply_same
    (i j : Fin n) (c : ℤ) (hij : i ≠ j)
    (A : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    (rowAddMatrix i j c * A) i k = A i k + c * A j k := by
  -- Rewrite to the canonical transvection computation rule.
  rw [rowAddMatrix_eq_transvection i j c hij]
  exact Matrix.transvection_mul_apply_same i j k c A

private lemma rowAddMatrix_mul_apply_of_ne
    (i j r : Fin n) (c : ℤ) (hij : i ≠ j) (hri : r ≠ i)
    (A : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    (rowAddMatrix i j c * A) r k = A r k := by
  -- Rewrite to the canonical transvection computation rule.
  rw [rowAddMatrix_eq_transvection i j c hij]
  exact Matrix.transvection_mul_apply_of_ne i j r k hri c A

private lemma foldl_topRowAdds_apply
    (L : List (Fin n × ℤ))
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (r k : Fin (n + 1)) :
    (L.foldl
        (fun X p ↦ rowAddMatrix (0 : Fin (n + 1)) p.1.succ p.2 * X) A) r k =
      if r = 0 then
        A 0 k + (L.map (fun p ↦ p.2 * A p.1.succ k)).sum
      else A r k := by
  induction L generalizing A with
  | nil =>
      by_cases hr : r = 0
      · subst r
        simp
      · simp [hr]
  | cons p L ih =>
      rw [List.foldl_cons, ih]
      by_cases hr : r = 0
      · subst r
        rw [if_pos rfl, rowAddMatrix_mul_apply_same]
        · simp only [List.map_cons, List.sum_cons]
          have hsource (q : Fin n × ℤ) :
              (rowAddMatrix (0 : Fin (n + 1)) p.1.succ p.2 * A) q.1.succ k =
                A q.1.succ k := by
            exact rowAddMatrix_mul_apply_of_ne 0 p.1.succ q.1.succ p.2
              (Fin.succ_ne_zero p.1).symm (Fin.succ_ne_zero q.1) A k
          simp only [hsource]
          rw [if_true]
          ring
        · exact (Fin.succ_ne_zero p.1).symm
      · simp only [if_neg hr]
        exact rowAddMatrix_mul_apply_of_ne 0 p.1.succ r p.2
          (Fin.succ_ne_zero p.1).symm hr A k

private def topRowAddMatrix (c : Fin n → ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Fin.cons
    (Fin.cons 1 c)
    (fun i ↦ Fin.cons 0 (fun j ↦ if i = j then 1 else 0))

private lemma reachableByUnimodularRowOps_topRowAddMatrix (c : Fin n → ℤ) :
    reachableByUnimodularRowOps (topRowAddMatrix c) := by
  let ops : List (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :=
    List.ofFn (fun i : Fin n ↦ rowAddMatrix 0 i.succ (c i))
  refine ⟨ops, ?_, ?_⟩
  · intro M hM
    simp only [ops, List.mem_ofFn] at hM
    rcases hM with ⟨i, rfl⟩
    exact Or.inr (Or.inr ⟨0, i.succ, c i, (Fin.succ_ne_zero i).symm, rfl⟩)
  · -- The fold formula evaluates to the explicit first-row matrix on the identity.
    ext r k
    have hfold := foldl_topRowAdds_apply
      (L := List.ofFn fun i : Fin n ↦ (i, c i))
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) r k
    have hops : ops = (List.ofFn fun i : Fin n ↦ (i, c i)).map
        (fun p ↦ rowAddMatrix (0 : Fin (n + 1)) p.1.succ p.2) := by
      simpa only [ops] using
        (List.ofFn_comp' (fun i : Fin n ↦ (i, c i))
          (fun p ↦ rowAddMatrix (0 : Fin (n + 1)) p.1.succ p.2))
    rw [hops, List.foldl_map, hfold]
    cases r using Fin.cases with
    | zero =>
        cases k using Fin.cases with
        | zero => simp [topRowAddMatrix, List.sum_ofFn]
        | succ k =>
            simp [topRowAddMatrix, Matrix.one_apply, List.sum_ofFn,
              (Fin.succ_ne_zero k).symm]
    | succ r =>
        cases k using Fin.cases with
        | zero => simp [topRowAddMatrix]
        | succ k => simp [topRowAddMatrix, Matrix.one_apply, Fin.ext_iff]

private def upperBlockMatrix
    (b : Fin n → ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Fin.cons
    (Fin.cons 1 b)
    (fun i ↦ Fin.cons 0 (fun j ↦ A i j))

private lemma topRowAddMatrix_mul_liftTail
    (c : Fin n → ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    topRowAddMatrix c * rowOpsLiftTailMatrix A = upperBlockMatrix (c ᵥ* A) A := by
  -- Compare the head row, head column, and trailing block entrywise.
  ext i j
  cases i using Fin.cases with
  | zero =>
      cases j using Fin.cases with
      | zero =>
          simp [topRowAddMatrix, rowOpsLiftTailMatrix, upperBlockMatrix, Matrix.mul_apply,
            Fin.sum_univ_succ]
      | succ j =>
          simp [topRowAddMatrix, rowOpsLiftTailMatrix, upperBlockMatrix, Matrix.mul_apply,
            Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
  | succ i =>
      cases j using Fin.cases with
      | zero =>
          simp [topRowAddMatrix, rowOpsLiftTailMatrix, upperBlockMatrix, Matrix.mul_apply,
            Fin.sum_univ_succ]
      | succ j =>
          simp [topRowAddMatrix, rowOpsLiftTailMatrix, upperBlockMatrix, Matrix.mul_apply,
            Fin.sum_univ_succ]

private lemma reachableByUnimodularRowOps_upperBlockMatrix
    (b : Fin n → ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : IsUnit A.det)
    (hReachA : reachableByUnimodularRowOps A) :
    reachableByUnimodularRowOps (upperBlockMatrix b A) := by
  let c : Fin n → ℤ := b ᵥ* A⁻¹
  have hc : c ᵥ* A = b := by
    -- The nonsingular inverse solves the row equation defining the desired first row.
    calc
      c ᵥ* A = b ᵥ* (A⁻¹ * A) := by rw [Matrix.vecMul_vecMul]
      _ = b := by rw [A.nonsing_inv_mul hA, Matrix.vecMul_one]
  have hTop := reachableByUnimodularRowOps_topRowAddMatrix c
  have hTail := reachableByUnimodularRowOps_liftTail hReachA
  rw [← hc, ← topRowAddMatrix_mul_liftTail]
  exact reachableByUnimodularRowOps_mul hTail hTop

private lemma integerVectorGcd_dvd (a : Fin n → ℤ) (i : Fin n) :
    integerVectorGcd a ∣ a i := by
  -- This is the defining divisibility property of a finite gcd.
  rw [integerVectorGcd]
  have hi : i ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ i
  exact Finset.gcd_dvd hi

private lemma integerVectorGcd_firstColumn_eq_one
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (hU : IsUnit U.det) :
    integerVectorGcd (fun i ↦ U i 0) = 1 := by
  rcases (isUnit_det_iff_exists_int_inverse U).mp hU with ⟨V, _, hVU⟩
  let g := integerVectorGcd (fun i ↦ U i 0)
  have hgDvdSum : g ∣ ∑ i, V 0 i * U i 0 := by
    -- Each summand is divisible by the column gcd.
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_right (integerVectorGcd_dvd (fun k ↦ U k 0) i) (V 0 i)
  have hsum : (∑ i, V 0 i * U i 0) = 1 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply, if_pos] using
      congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ ↦ M 0 0) hVU
  have hgDvdOne : g ∣ 1 := by simpa only [hsum] using hgDvdSum
  rcases hgDvdOne with ⟨q, hq⟩
  have hgUnit : IsUnit g := IsUnit.of_mul_eq_one q hq.symm
  have hgNonneg : 0 ≤ g := by
    dsimp only [g, integerVectorGcd]
    exact Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  -- The only nonnegative unit of `ℤ` is `1`.
  rcases Int.isUnit_eq_one_or hgUnit with hg | hg
  · exact hg
  · omega

private lemma det_upperBlockMatrix
    (b : Fin n → ℤ)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    (upperBlockMatrix b A).det = A.det := by
  -- Expand along the first column, whose only nonzero entry is its leading one.
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [upperBlockMatrix]
  congr 1

/-- Every integer matrix with unit determinant is reachable by unimodular row operations. -/
private lemma reachableByUnimodularRowOps_of_isUnit_det :
    ∀ (m : ℕ) (U : Matrix (Fin m) (Fin m) ℤ),
      IsUnit U.det → reachableByUnimodularRowOps U := by
  intro m
  induction m with
  | zero =>
      intro U hU
      have hUOne : U = 1 := by
        ext i
        exact Fin.elim0 i
      rw [hUOne]
      exact reachableByUnimodularRowOps_one
  | succ n ih =>
      intro U hU
      let a : Fin (n + 1) → ℤ := fun i ↦ U i 0
      have hgcd : integerVectorGcd a = 1 :=
        integerVectorGcd_firstColumn_eq_one U hU
      rcases exists_reachable_rowReduction_to_gcd a with ⟨R, hR, hRaction⟩
      rcases reachableByUnimodularRowOps_hasInverse hR with
        ⟨Rinv, hRinv, hRRinv, hRinvR⟩
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := R * U
      let A : Matrix (Fin n) (Fin n) ℤ := M.submatrix Fin.succ Fin.succ
      let b : Fin n → ℤ := fun j ↦ M 0 j.succ
      have hMcol (i : Fin (n + 1)) :
          M i 0 = ((Fin.cons (1 : ℤ) (fun _ : Fin n ↦ 0)) : Fin (n + 1) → ℤ) i := by
        have hi := congrFun hRaction i
        simpa only [M, a, Matrix.mul_apply, Matrix.mulVec, dotProduct, hgcd] using hi
      have hMUpper : M = upperBlockMatrix b A := by
        -- The reduced first column and the trailing submatrix determine this upper block form.
        ext i j
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => simpa [upperBlockMatrix] using hMcol 0
            | succ j => rfl
        | succ i =>
            cases j using Fin.cases with
            | zero => simpa [upperBlockMatrix] using hMcol i.succ
            | succ j => rfl
      have hMdet : IsUnit M.det := by
        have hRdet := isUnit_det_of_reachableByUnimodularRowOps hR
        simpa only [M, Matrix.det_mul] using hRdet.mul hU
      have hAdet : IsUnit A.det := by
        rw [hMUpper, det_upperBlockMatrix] at hMdet
        exact hMdet
      have hA : reachableByUnimodularRowOps A := ih A hAdet
      have hM : reachableByUnimodularRowOps M := by
        rw [hMUpper]
        exact reachableByUnimodularRowOps_upperBlockMatrix b A hAdet hA
      have hRinvM : reachableByUnimodularRowOps (Rinv * M) :=
        reachableByUnimodularRowOps_mul hM hRinv
      have hrecover : Rinv * M = U := by
        -- Undo the initial column reduction to recover the original matrix.
        calc
          Rinv * M = (Rinv * R) * U := by simp only [M, Matrix.mul_assoc]
          _ = U := by rw [hRinvR, Matrix.one_mul]
      rwa [hrecover] at hRinvM

/-- An integer square matrix has unit determinant exactly when it is reachable from the identity by finitely many elementary unimodular row operations. -/
theorem isUnit_det_iff_reachableByUnimodularRowOps (U : Matrix (Fin n) (Fin n) ℤ) :
    IsUnit U.det ↔ reachableByUnimodularRowOps U := by
  -- The forward direction is integer row reduction; the reverse uses a reachable inverse.
  constructor
  · exact reachableByUnimodularRowOps_of_isUnit_det n U
  · exact isUnit_det_of_reachableByUnimodularRowOps


end RowOperations

end Matrix
