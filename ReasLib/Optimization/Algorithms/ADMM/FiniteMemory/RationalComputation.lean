/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalReconstruction
public meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalReconstruction
import Mathlib.Tactic.FinCases

/-! Finite tables and exact checks for rational finite-memory ADMM certificates. -/

@[expose] public section

open scoped BigOperators

namespace ADMM.FiniteMemory.Reconstruction.Computation

/-- A quadratic contraction omitting terms whose coordinate factor vanishes. -/
def sparseQuadraticStorage {k : ℕ}
    (P : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (Z : (Fin k × Fin 2) → ℚ) : ℚ :=
  ∑ i, if Z i = 0 then 0 else
    ∑ j, if Z j = 0 then 0 else P i j * Z i * Z j

/-- Skipping zero coordinates gives the same value as the full quadratic storage contraction. -/
theorem sparseQuadraticStorage_eq {k : ℕ}
    (P : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (Z : (Fin k × Fin 2) → ℚ) :
    sparseQuadraticStorage P Z = quadraticStorage P Z := by
  rw [quadraticStorage_apply]
  unfold sparseQuadraticStorage
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : Z i = 0
  · simp [hi]
  · rw [ite_eq_right hi]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : Z j = 0
    · simp [hj]
    · rw [ite_eq_right hj]


universe u

/-- Tabulate a finite function through a list for transparent kernel evaluation. -/
@[noinline] def tabulateVector {n : Nat} {α : Type u} (f : Fin n → α) : Vector α n :=
  ⟨⟨List.ofFn f⟩, by simp⟩

/-- List-backed tabulation gives the same vector as `Vector.ofFn`. -/
@[simp] theorem tabulateVector_eq {n : Nat} {α : Type u} (f : Fin n → α) :
    tabulateVector f = Vector.ofFn f := by
  simp [tabulateVector, Vector.ofFn, ← List.toArray_ofFn]

/-- A fixed-length table of pairs with entries of type `α`. -/
abbrev PairTable (k : ℕ) (α : Type u) := Vector (Vector α 2) k

/-- Tabulate a function on paired coordinates as a vector of two-entry rows. -/
@[noinline] def tabulatePair {k : ℕ} {α : Type u}
    (f : (Fin k × Fin 2) → α) : PairTable k α :=
  tabulateVector fun i : Fin k ↦ tabulateVector fun j : Fin 2 ↦ f (i, j)

/-- Read the entry at a paired coordinate from a vector of two-entry rows. -/
def readPair {k : ℕ} {α : Type u}
    (values : PairTable k α) (p : Fin k × Fin 2) : α := values[p.1][p.2]

/-- Reading a tabulated function at a paired coordinate recovers its value there. -/
theorem read_tabulatePair {k : ℕ} {α : Type u}
    (f : (Fin k × Fin 2) → α) (p : Fin k × Fin 2) :
    readPair (tabulatePair f) p = f p := by
  simp [readPair, tabulatePair]

/-- A square rational matrix table with paired row and column coordinates. -/
abbrev MatrixTable (k : ℕ) := PairTable k (PairTable k ℚ)

/-- Tabulate all entries of a square rational matrix indexed by paired coordinates. -/
@[noinline] def tabulateMatrix {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) : MatrixTable k :=
  tabulatePair fun i ↦ tabulatePair (K i)

/-- Read a square rational matrix from its paired-coordinate table. -/
def readMatrix {k : ℕ} (values : MatrixTable k) :
    Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ :=
  fun i j ↦ readPair (readPair values i) j

/-- Reading a tabulated matrix recovers the original matrix. -/
theorem read_tabulateMatrix {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ) :
    readMatrix (tabulateMatrix K) = K := by
  funext i j
  simp [readMatrix, tabulateMatrix, read_tabulatePair]

/-- A rational matrix table with paired rows and two scalar columns. -/
abbrev TwoColumnTable (k : ℕ) := PairTable k (Vector ℚ 2)

/-- Tabulate both columns of a rational matrix with paired rows. -/
@[noinline] def tabulateTwoColumns {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin 2) ℚ) : TwoColumnTable k :=
  tabulatePair fun i ↦ tabulateVector (K i)

/-- Read a two-column rational matrix from its paired-row table. -/
def readTwoColumns {k : ℕ} (values : TwoColumnTable k) :
    Matrix (Fin k × Fin 2) (Fin 2) ℚ :=
  fun i j ↦ (readPair values i)[j]

/-- Decode rational rows into a two-column matrix indexed by paired row coordinates.
A missing row or entry contributes zero. -/
def twoColumnMatrixOfRows {r : ℕ} (values : List (List ℚ)) :
    Matrix (Fin r × Fin 2) (Fin 2) ℚ :=
  pairedTwoColumnMatrixOfRows values

/-- A two-column entry is the nested lookup at the paired row rank and scalar column index,
with an empty row and zero as the defaults. -/
theorem twoColumnMatrixOfRows_apply {r : ℕ} (values : List (List ℚ))
    (i : Fin r × Fin 2) (j : Fin 2) :
    twoColumnMatrixOfRows values i j =
      (values.getD (coordinateRank i) []).getD j.val 0 := rfl

/-- Decode a rational matrix with scalar row and column indices.
A missing row or entry contributes zero. -/
def scalarMatrixOfRows {r s : ℕ} (rows : List (List ℚ)) :
    Matrix (Fin r) (Fin s) ℚ :=
  Matrix.of fun i j ↦ (rows.getD i.val []).getD j.val 0

/-- Read a rational table entry in the selected block.
A missing row or entry contributes zero. -/
def blockEntryOfRows (blockF blockJ : List (List ℚ)) (b : Block) (row column : ℕ) : ℚ :=
  let rows := match b with | .F => blockF | .J => blockJ
  (rows.getD row []).getD column 0

/-- Reading a tabulated two-column matrix recovers each original entry. -/
theorem read_tabulateTwoColumns {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin 2) ℚ) (i : Fin k × Fin 2) (j : Fin 2) :
    readTwoColumns (tabulateTwoColumns K) i j = K i j := by
  simp [readTwoColumns, tabulateTwoColumns, read_tabulatePair]

/-- Materialize the supply action, its prefix sums, and the completed storage blocks. -/
@[noinline] def storageTable {ℓ : ℕ} (c : RationalCase ℓ) (e : Endpoint) :
    MatrixTable (ℓ + 1) :=
  let q := tabulateTwoColumns (supplyConstantModes c (endpointGamma c e))
  let x := tabulateTwoColumns fun (i : Fin (ℓ + 1) × Fin 2) (j : Fin 2) ↦
    -∑ t : Fin (ℓ + 2), if t ≤ i.1.castSucc then readTwoColumns q (t, i.2) j else 0
  let a := tabulateMatrix (upperTriangleMatrix c e)
  let t := tabulateTwoColumns fun (i : Fin ℓ × Fin 2) (j : Fin 2) ↦
    readTwoColumns x (i.1.castSucc, i.2) j -
      ∑ r : Fin ℓ × Fin 2, readMatrix a i r * constantModes ℓ r j
  let w := tabulateVector fun (i : Fin 2) ↦ tabulateVector fun (j : Fin 2) ↦
    readTwoColumns x (Fin.last ℓ, i) j -
      ∑ r : Fin ℓ × Fin 2, readTwoColumns t r i * constantModes ℓ r j
  tabulateMatrix fun (i j : Fin (ℓ + 1) × Fin 2) ↦
    if hi : i.1 < ℓ then
      if hj : j.1 < ℓ then
        readMatrix a (⟨i.1, hi⟩, i.2) (⟨j.1, hj⟩, j.2)
      else readTwoColumns t (⟨i.1, hi⟩, i.2) j.2
    else if hj : j.1 < ℓ then readTwoColumns t (⟨j.1, hj⟩, j.2) i.2
    else w[i.2][j.2]

/-- Reading the endpoint storage table gives the reconstructed storage matrix. -/
theorem storageTable_eq {ℓ : ℕ} (c : RationalCase ℓ) (e : Endpoint) :
    readMatrix (storageTable c e) = storageMatrix c e := by
  funext i j
  simp [storageTable, readMatrix, tabulateMatrix, readTwoColumns, tabulateTwoColumns,
    read_tabulatePair, storageMatrix, storageTerminal_apply, storageOffDiagonal_apply,
    cumulativePrefix_apply, Matrix.mul_apply]

/-- Tabulate the endpoint descent matrix from the previous and current storage contractions and the supply. -/
@[noinline] def descentTable {ℓ : ℕ} (c : RationalCase ℓ) (e : Endpoint) :
    MatrixTable (ℓ + 2) :=
  let p := storageTable c e
  tabulateMatrix (matrixOfQuadratic fun Z ↦
    sparseQuadraticStorage (readMatrix p) (fun i ↦ Z (i.1.succ, i.2)) -
      sparseQuadraticStorage (readMatrix p) (fun i ↦ Z (i.1.castSucc, i.2)) -
        supply c (endpointGamma c e) Z)

/-- Reading the endpoint descent table gives the full descent matrix. -/
theorem descentTable_eq {ℓ : ℕ} (c : RationalCase ℓ) (e : Endpoint) :
    readMatrix (descentTable c e) = descentMatrix c e := by
  simp [descentTable, read_tabulateMatrix, storageTable_eq,
    sparseQuadraticStorage_eq, descentMatrix]

/-- Tabulate the leading principal block of the endpoint descent matrix by omitting the last pair. -/
@[noinline] def principalTable {ℓ : ℕ} (c : RationalCase ℓ) (e : Endpoint) :
    MatrixTable (ℓ + 1) :=
  let data := descentTable c e
  tabulateMatrix fun (i j : Fin (ℓ + 1) × Fin 2) ↦
    readMatrix data (i.1.castSucc, i.2) (j.1.castSucc, j.2)

/-- Reading the leading descent table gives the descent principal matrix. -/
theorem principalTable_eq {ℓ : ℕ} (c : RationalCase ℓ) (e : Endpoint) :
    readMatrix (principalTable c e) = descentPrincipal c e := by
  simp only [principalTable, descentTable_eq]
  funext i j
  simpa only [readMatrix, tabulateMatrix, read_tabulatePair] using
    (descentPrincipal_apply c e i j).symm

/-- Encode the origin as zero and each ordinary coordinate as its successor index. -/
def optionIndex {ℓ : ℕ} : Option (Fin ℓ) → Fin (ℓ + 1)
  | none => 0
  | some i => i.succ

/-- Decode the zero index as the origin and each successor index as its predecessor coordinate. -/
def optionCoordinate {ℓ : ℕ} (i : Fin (ℓ + 1)) : Option (Fin ℓ) :=
  Fin.cases none some i

/-- Decoding an encoded optional coordinate recovers the original coordinate. -/
theorem optionCoordinate_index {ℓ : ℕ} (i : Option (Fin ℓ)) :
    optionCoordinate (optionIndex i) = i := by
  cases i <;> simp [optionCoordinate, optionIndex]

/-- Read a weight for an ordered pair of optional coordinates.
The origin occupies the first row and column in both blocks, for any memory length. -/
def interpolationWeightOfRows {ℓ : ℕ} (blockF blockJ : List (List ℚ)) (b : Block)
    (i j : Option (Fin ℓ)) : ℚ :=
  blockEntryOfRows blockF blockJ b (optionIndex i).val (optionIndex j).val

/-- A square rational table of interpolation weights with the origin in row and column zero. -/
abbrev WeightTable (ℓ : ℕ) := Vector (Vector ℚ (ℓ + 1)) (ℓ + 1)

/-- The tabulated interpolation weights for blocks F and J. -/
structure Weights (ℓ : ℕ) where
  blockF : WeightTable ℓ
  blockJ : WeightTable ℓ

/-- Tabulate the reconstructed weights for one block, including the origin row and column. -/
@[noinline] def tabulateWeights {ℓ : ℕ} (c : RationalCase ℓ)
    (b : ADMM.FiniteMemory.Block) : WeightTable ℓ :=
  tabulateVector fun (i : Fin (ℓ + 1)) ↦ tabulateVector fun (j : Fin (ℓ + 1)) ↦
    reconstructMu c b (optionCoordinate i) (optionCoordinate j)

/-- Tabulate the reconstructed interpolation weights of a rational case for both blocks. -/
@[noinline] def weightData {ℓ : ℕ} (c : RationalCase ℓ) : Weights ℓ :=
  ⟨tabulateWeights c .F, tabulateWeights c .J⟩

/-- Read an interpolation weight from the chosen block at two optional coordinates. -/
def weightEntry {ℓ : ℕ} (data : Weights ℓ)
    (b : ADMM.FiniteMemory.Block) (i j : Option (Fin ℓ)) : ℚ :=
  let table := match b with | .F => data.blockF | .J => data.blockJ
  table[optionIndex i][optionIndex j]

/-- Reading the tabulated weight for either block recovers the reconstructed weight at the same coordinates. -/
theorem weightData_eq {ℓ : ℕ} (c : RationalCase ℓ)
    (b : ADMM.FiniteMemory.Block) (i j : Option (Fin ℓ)) :
    weightEntry (weightData c) b i j = reconstructMu c b i j := by
  cases b <;> simp [weightEntry, weightData, tabulateWeights,
    optionCoordinate_index]

/-- Tabulate the endpoint lower matrix using storage, weighted interpolation gaps, and the current-pair penalty. -/
@[noinline] def lowerTable {ℓ : ℕ} (c : RationalCase ℓ) (e : Endpoint) :
    MatrixTable (ℓ + 1) :=
  let p := storageTable c e
  let weights := weightData c
  tabulateMatrix (matrixOfQuadratic fun Z ↦
    sparseQuadraticStorage (readMatrix p) Z -
      (∑ b : ADMM.FiniteMemory.Block, ∑ i : Option (Fin ℓ), ∑ j : Option (Fin ℓ),
        weightEntry weights b i j *
          (-interpolationNormal (endpointGamma c e) b j Z *
            (interpolationPosition b i Z - interpolationPosition b j Z))) -
      c.zeta * (Z (0, 0) ^ 2 + Z (0, 1) ^ 2))

/-- Reading the endpoint lower table gives the reconstructed lower matrix. -/
theorem lowerTable_eq {ℓ : ℕ} (c : RationalCase ℓ) (e : Endpoint) :
    readMatrix (lowerTable c e) = lowerMatrix c e := by
  simp [lowerTable, read_tabulateMatrix, storageTable_eq,
    sparseQuadraticStorage_eq, weightData_eq, lowerMatrix]

/-- Test whether the two off-diagonal entries of the endpoint terminal storage block are equal. -/
@[noinline] def terminalSymmetryCheck {ℓ : ℕ} (c : RationalCase ℓ)
    (e : Endpoint) : Bool :=
  let data := storageTable c e
  decide (readMatrix data (Fin.last ℓ, 0) (Fin.last ℓ, 1) =
    readMatrix data (Fin.last ℓ, 1) (Fin.last ℓ, 0))

/-- The endpoint terminal storage block is symmetric if its off-diagonal equality test passes. -/
theorem storageTerminal_isSymm_of_check {ℓ : ℕ} (c : RationalCase ℓ) (e : Endpoint)
    (h : terminalSymmetryCheck c e = true) : (storageTerminal c e).IsSymm := by
  have equality : readMatrix (storageTable c e) (Fin.last ℓ, 0) (Fin.last ℓ, 1) =
      readMatrix (storageTable c e) (Fin.last ℓ, 1) (Fin.last ℓ, 0) :=
    of_decide_eq_true h
  have offDiagonal : storageTerminal c e 0 1 = storageTerminal c e 1 0 := by
    simpa [storageTable_eq, storageMatrix] using equality
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact offDiagonal.symm
  · exact offDiagonal
  · rfl

/-- The lower matrix and pivot vector of an LDLᵀ state stored as paired-coordinate tables. -/
structure LDLTable (k : ℕ) where
  lower : MatrixTable k
  pivot : PairTable k ℚ

/-- Tabulate both the lower matrix and the pivot vector of an LDLᵀ state. -/
@[noinline] def tabulateLDL {k : ℕ} (s : LDL k) : LDLTable k :=
  { lower := tabulateMatrix s.lower
    pivot := tabulatePair s.pivot }

/-- Read the lower matrix and pivot vector from a tabulated LDLᵀ state. -/
def readLDL {k : ℕ} (s : LDLTable k) : LDL k :=
  { lower := readMatrix s.lower
    pivot := readPair s.pivot }

/-- Reading a tabulated LDLᵀ state recovers both original fields. -/
theorem read_tabulateLDL {k : ℕ} (s : LDL k) :
    readLDL (tabulateLDL s) = s := by
  cases s
  simp [readLDL, tabulateLDL, read_tabulateMatrix,
    funext (read_tabulatePair _)]

/-- Apply one unpivoted LDLᵀ update at the given coordinate and tabulate the resulting state. -/
@[noinline] def ldlTableStep {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (s : LDLTable k) (i : Fin k × Fin 2) : LDLTable k :=
  tabulateLDL (ldlStep K (readLDL s) i)

/-- Reading a fold of tabulated LDLᵀ updates gives the fold of ordinary updates over the same coordinates. -/
theorem read_foldl_ldlTableStep {k : ℕ}
    (K : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℚ)
    (xs : List (Fin k × Fin 2)) (s : LDLTable k) :
    readLDL (xs.foldl (ldlTableStep K) s) =
      xs.foldl (ldlStep K) (readLDL s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    simp [List.foldl_cons, ih, ldlTableStep, read_tabulateLDL]

/-- Compute the tabulated unpivoted LDLᵀ state by updating in row-major order from a zero state. -/
@[noinline] def ldlTable {k : ℕ} (entries : MatrixTable k) :
    LDLTable k :=
  (coordinateList k).foldl (ldlTableStep (readMatrix entries))
    (tabulateLDL { lower := 0, pivot := 0 })


/-- Test whether every pivot of the tabulated LDLᵀ computation strictly exceeds the rational threshold. -/
@[noinline] def pivotsCheck {k : ℕ} (threshold : ℚ)
    (entries : MatrixTable k) : Bool :=
  let state := ldlTable entries
  (List.finRange k).all fun i ↦ (List.finRange 2).all fun j ↦
    decide (threshold < readPair state.pivot (i, j))

/-- Reading the computed LDLᵀ table gives the LDLᵀ state of the input matrix. -/
theorem read_ldlTable {k : ℕ} (entries : MatrixTable k) :
    readLDL (ldlTable entries) = ldl (readMatrix entries) := by
  simp [ldlTable, read_foldl_ldlTableStep, read_tabulateLDL, ldl]

/-- The pivot check passes exactly when every LDLᵀ pivot of the input matrix exceeds the threshold. -/
theorem pivotsCheck_iff {k : ℕ} (threshold : ℚ)
    (entries : MatrixTable k) :
    pivotsCheck threshold entries = true ↔
      PositivePivots threshold (readMatrix entries) := by
  rw [positivePivots_iff, ← read_ldlTable]
  simp [pivotsCheck, readLDL, List.all_eq_true, Prod.forall]

/-- Test whether each row sum over a fixed scalar column across all pairs is zero. -/
@[noinline] def constantModesCheck {k : ℕ} (entries : MatrixTable k) : Bool :=
  (List.finRange k).all fun i ↦ (List.finRange 2).all fun a ↦
    (List.finRange 2).all fun j ↦
      decide ((∑ t : Fin k, readMatrix entries (i, a) (t, j)) = 0)

/-- The column sum check passes exactly when the matrix annihilates both constant modes. -/
theorem constantModesCheck_iff {k : ℕ} (entries : MatrixTable k) :
    constantModesCheck entries = true ↔
      readMatrix entries * constantModes k = 0 := by
  rw [← Matrix.ext_iff]
  simp [constantModesCheck, List.all_eq_true, Prod.forall,
    Matrix.mul_apply, Fintype.sum_prod_type, constantModes_apply]

/-- A passing constant-mode check on the endpoint descent table implies annihilation of the constant modes. -/
theorem descent_constantModes_of_check {ℓ : ℕ} (c : RationalCase ℓ) (e : Endpoint)
    (h : constantModesCheck (descentTable c e) = true) :
    descentMatrix c e * constantModes (ℓ + 2) = 0 := by
  simpa only [descentTable_eq] using
    (constantModesCheck_iff (descentTable c e)).mp h

/-- A passing pivot check on the endpoint principal table bounds every descent principal pivot strictly above the threshold. -/
theorem descent_positivePivots_of_check {ℓ : ℕ} (c : RationalCase ℓ) (e : Endpoint)
    (threshold : ℚ) (h : pivotsCheck threshold (principalTable c e) = true) :
    PositivePivots threshold (descentPrincipal c e) := by
  simpa only [principalTable_eq] using
    (pivotsCheck_iff threshold (principalTable c e)).mp h

/-- A passing pivot check on the endpoint lower table bounds every lower matrix pivot strictly above the threshold. -/
theorem lower_positivePivots_of_check {ℓ : ℕ} (c : RationalCase ℓ) (e : Endpoint)
    (threshold : ℚ) (h : pivotsCheck threshold (lowerTable c e) = true) :
    PositivePivots threshold (lowerMatrix c e) := by
  simpa only [lowerTable_eq] using
    (pivotsCheck_iff threshold (lowerTable c e)).mp h


end ADMM.FiniteMemory.Reconstruction.Computation
