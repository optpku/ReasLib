module

public import Mathlib.Data.Real.Basic

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Tactic.Ring

public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

universe u v

namespace Matrix

/-- Membership in the orthogonal group is equivalent to satisfying both transpose-inverse equations. -/
theorem mem_orthogonalGroup_iff_mul_transpose_eq_one_and_transpose_mul_eq_one
    {n : Type u} [Fintype n] [DecidableEq n] {R : Type v} [CommRing R] {A : Matrix n n R} :
    A ∈ Matrix.orthogonalGroup n R ↔
      A * A.transpose = 1 ∧ A.transpose * A = 1 := by
  constructor
  · intro hA
    exact ⟨(Matrix.mem_orthogonalGroup_iff n R).1 hA, (Matrix.mem_orthogonalGroup_iff' n R).1 hA⟩
  · rintro ⟨hAA, _⟩
    exact (Matrix.mem_orthogonalGroup_iff n R).2 hAA

/-- The transpose of a real orthogonal matrix is orthogonal. -/
theorem transpose_mem_orthogonalGroup
    {n : Type u} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : A ∈ Matrix.orthogonalGroup n ℝ) :
    A.transpose ∈ Matrix.orthogonalGroup n ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  simpa [Matrix.transpose_mul] using (Matrix.mem_orthogonalGroup_iff n ℝ).1 hA

open scoped BigOperators Matrix

/-- Conjugation by a real orthogonal matrix `U` preserves the trace of any real square
matrix `A` in the form `Uᵀ * A * U`. -/
theorem trace_eq_trace_orthogonal_conj
    {n : Type u} [Fintype n] [DecidableEq n]
    (A U : Matrix n n ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) :
    Matrix.trace A = Matrix.trace (Uᵀ * A * U) := by
  have hU' : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp hU
  calc
    Matrix.trace A = Matrix.trace (A * U * Uᵀ) := by
      simp [Matrix.mul_assoc, hU']
    _ = Matrix.trace (Uᵀ * A * U) := Matrix.trace_mul_cycle A U Uᵀ

/-- The trace of an orthogonal conjugate of a real diagonal matrix is the sum
of its diagonal entries. -/
theorem trace_orthogonal_conj_diagonal
    {n : Type u} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (d : n → ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) :
    Matrix.trace (U * Matrix.diagonal d * Uᵀ) = ∑ i, d i := by
  calc
    Matrix.trace (U * Matrix.diagonal d * Uᵀ) = Matrix.trace (Matrix.diagonal d) := by
      simpa only [Matrix.transpose_transpose] using
        (trace_eq_trace_orthogonal_conj (Matrix.diagonal d) Uᵀ
          (transpose_mem_orthogonalGroup U hU)).symm
    _ = ∑ i, d i := Matrix.trace_diagonal d

/-- Squaring an orthogonal conjugate of a real diagonal matrix retains the
orthogonal basis and squares the diagonal entries. -/
theorem sq_orthogonal_conj_diagonal
    {n : Type u} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (d : n → ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ) :
    (U * Matrix.diagonal d * Uᵀ) ^ 2 =
      U * Matrix.diagonal (fun i ↦ d i ^ 2) * Uᵀ := by
  have hUtU : Uᵀ * U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hU
  -- Expand the square once and cancel the orthogonal middle factor.
  calc
    (U * Matrix.diagonal d * Uᵀ) ^ 2
        = (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) := by
            rw [pow_two]
    _ = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
          simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
          rw [hUtU]
          simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ d i ^ 2) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp only [pow_two]

/-- The Gram matrix of `V * diagonal c * Uᵀ` with `V` orthogonal is
`U * diagonal (fun i ↦ c i ^ 2) * Uᵀ`. -/
theorem transpose_mul_self_orthogonal_diagonal
    {n : Type u} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℝ} (c : n → ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ) :
    (V * Matrix.diagonal c * Uᵀ)ᵀ * (V * Matrix.diagonal c * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ c i ^ 2) * Uᵀ := by
  have hVtV : Vᵀ * V = 1 :=
    (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hV
  -- Rewrite the transpose once, then cancel the orthogonal factor on the left basis.
  calc
    (V * Matrix.diagonal c * Uᵀ)ᵀ * (V * Matrix.diagonal c * Uᵀ)
        = (U * Matrix.diagonal c * Vᵀ) * (V * Matrix.diagonal c * Uᵀ) := by
            simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal c * (Vᵀ * V) * Matrix.diagonal c) * Uᵀ := by
          simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal c * Matrix.diagonal c) * Uᵀ := by
          rw [hVtV]
          simp [Matrix.mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ c i ^ 2) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          simp only [pow_two]

namespace orthogonalGroup

/-- A real orthogonal matrix acting after its transpose fixes every vector. -/
theorem mulVec_transpose_mulVec {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : Matrix.orthogonalGroup ι ℝ) (z : ι → ℝ) :
    (A : Matrix ι ι ℝ).mulVec ((A : Matrix ι ι ℝ).transpose.mulVec z) = z := by
  -- Collapse the composition to the identity matrix using orthogonality.
  rw [Matrix.mulVec_mulVec]
  have hA : (A : Matrix ι ι ℝ) * (A : Matrix ι ι ℝ).transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff ι ℝ).1 A.2
  rw [hA, Matrix.one_mulVec]

/-- The transpose of a real orthogonal matrix cancels its action on every vector. -/
theorem transpose_mulVec_mulVec {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A : Matrix.orthogonalGroup ι ℝ) (x : ι → ℝ) :
    (A : Matrix ι ι ℝ).transpose.mulVec ((A : Matrix ι ι ℝ).mulVec x) = x := by
  -- Collapse the transpose-after-action composition to the identity matrix.
  rw [Matrix.mulVec_mulVec]
  have hA : (A : Matrix ι ι ℝ).transpose * (A : Matrix ι ι ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' ι ℝ).1 A.2
  rw [hA, Matrix.one_mulVec]

end orthogonalGroup

end Matrix

section

open Matrix
open scoped BigOperators Matrix

noncomputable section

@[expose] public section

variable {n : ℕ}

/-- The diagonal entries of an orthogonal conjugate of a diagonal matrix
are weighted by squared entries of the orthogonal matrix. -/
lemma diagonal_conj_entry (y : Fin n → ℝ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    (((Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) = ∑ j, (Q i j)^2 * y j := by
  -- Unfold the diagonal matrix and normalize the finite sum.
  rw [mul_assoc]
  simp [Matrix.diagonal, Matrix.mul_apply]
  ring_nf

/-- Reindexing the relative orthogonal matrix by the common permutation
preserves the left orthogonality relation `QOrd QOrdᵀ = 1`. -/
lemma ordered_relative_orthogonal_left
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (σ₀ : Equiv.Perm (Fin n)) :
    let QOrd : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ)
    QOrd * QOrdᵀ = 1 := by
  dsimp
  -- Reindex the already-known identity `Q Qᵀ = 1` into the ordered coordinates.
  calc
    Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ) * (Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ))ᵀ
        = Matrix.reindex σ₀ σ₀ ((Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
            rw [show (Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ))ᵀ =
                Matrix.reindex σ₀ σ₀ ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) by
                  simp [Matrix.transpose_submatrix]]
            symm
            simpa using
              (Matrix.reindexLinearEquiv_mul ℝ ℝ σ₀ σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ) ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ))
    _ = Matrix.reindex σ₀ σ₀ (1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [show (Q : Matrix (Fin n) (Fin n) ℝ) * (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = (1 : Matrix (Fin n) (Fin n) ℝ) by
            exact (Matrix.mem_orthogonalGroup_iff (A := (Q : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 Q.2]
    _ = 1 := by
          simp

/-- Reindexing the relative orthogonal matrix by the common permutation
preserves the right orthogonality relation `QOrdᵀ QOrd = 1`. -/
lemma ordered_relative_orthogonal_right
    (Q : Matrix.orthogonalGroup (Fin n) ℝ) (σ₀ : Equiv.Perm (Fin n)) :
    let QOrd : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ)
    QOrdᵀ * QOrd = 1 := by
  dsimp
  -- Reindex the companion identity `Qᵀ Q = 1` into the same ordered basis.
  calc
    (Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ))ᵀ * Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ)
        = Matrix.reindex σ₀ σ₀ (((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (Q : Matrix (Fin n) (Fin n) ℝ)) := by
            rw [show (Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ))ᵀ =
                Matrix.reindex σ₀ σ₀ ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) by
                  simp [Matrix.transpose_submatrix]]
            symm
            simpa using
              (Matrix.reindexLinearEquiv_mul ℝ ℝ σ₀ σ₀ σ₀ ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) (Q : Matrix (Fin n) (Fin n) ℝ))
    _ = Matrix.reindex σ₀ σ₀ (1 : Matrix (Fin n) (Fin n) ℝ) := by
          rw [show ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (Q : Matrix (Fin n) (Fin n) ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) by
            exact (Matrix.mem_orthogonalGroup_iff' (A := (Q : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 Q.2]
    _ = 1 := by
          simp

/-- Distinct rows of a real matrix satisfying the left transpose-inverse equation have zero
Euclidean inner product. -/
lemma ordered_relative_row_inner_eq_zero
    (QOrd : Matrix (Fin n) (Fin n) ℝ) (hQOrd_left : QOrd * QOrdᵀ = 1) {i j : Fin n} (hij : i ≠ j) :
    ∑ k, QOrd i k * QOrd j k = 0 := by
  -- Read the `(i,j)` entry of `QOrd QOrdᵀ = 1`.
  have hij_entry : (QOrd * QOrdᵀ) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    exact congrFun (congrFun hQOrd_left i) j
  simpa [Matrix.mul_apply, hij] using hij_entry

/-- The ordered prefix projector obtained by conjugating a diagonal
`0/1` prefix indicator has the expected entrywise expansion against the rows of `QOrd`. -/
lemma ordered_prefix_projector_entry
    (QOrd : Matrix (Fin n) (Fin n) ℝ) (m i j : Fin n) :
    ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j) =
      ∑ k, (if k ≤ m then (1 : ℝ) else 0) * QOrd i k * QOrd j k := by
  -- Expand the conjugated diagonal projector entrywise so the prefix weights are explicit.
  simp [Matrix.mul_apply, Matrix.diagonal, mul_comm]

/-- The ordered prefix projector is symmetric in its row and column
indices. -/
lemma ordered_prefix_projector_entry_symm
    (QOrd : Matrix (Fin n) (Fin n) ℝ) (m i j : Fin n) :
    ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j) =
      ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) j i) := by
  -- The entrywise expansion is unchanged after swapping the two row factors.
  rw [ordered_prefix_projector_entry, ordered_prefix_projector_entry]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- Conjugating a real diagonal matrix by a matrix satisfying
`Q * Qᵀ = 1` preserves its characteristic polynomial. -/
lemma orthogonal_conjugate_diagonal_charpoly_eq
    (x : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q * Qᵀ = 1) :
    (Qᵀ * diagonal x * Q : Matrix (Fin n) (Fin n) ℝ).charpoly = (diagonal x : Matrix (Fin n) (Fin n) ℝ).charpoly := by
  -- Cyclically commute the factors inside the characteristic polynomial until the orthogonal
  -- cancellation `Q * Qᵀ = 1` becomes visible.
  calc
    (Qᵀ * diagonal x * Q : Matrix (Fin n) (Fin n) ℝ).charpoly = ((diagonal x * Q) * Qᵀ).charpoly := by
      rw [show Qᵀ * diagonal x * Q = Qᵀ * (diagonal x * Q) by simp [Matrix.mul_assoc]]
      simpa [Matrix.mul_assoc] using Matrix.charpoly_mul_comm Qᵀ (diagonal x * Q)
    _ = ((diagonal x) * (Q * Qᵀ)).charpoly := by
      simp [Matrix.mul_assoc]
    _ = (diagonal x : Matrix (Fin n) (Fin n) ℝ).charpoly := by
      simp [hQ]

end

end

open Matrix
open scoped BigOperators Matrix
noncomputable section
variable {n : ℕ}

/-- The trace pairing of two diagonal matrices in relative orthogonal coordinates equals the dot
product against the entrywise square of the orthogonal matrix. -/
lemma orthogonal_trace_reduction (x y : Fin n → ℝ) (Q : Matrix.orthogonalGroup (Fin n) ℝ) :
    trace (diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) =
      dotProduct x ((fun i j : Fin n => (Q i j)^2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) := by
  calc
    trace (diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ))
      = ∑ i, x i * ∑ j, (Q i j)^2 * y j := by
          rw [Matrix.trace]
          apply Finset.sum_congr rfl
          intro i hi
          change ((diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) = _
          -- The left diagonal factor contributes the scalar `x i`.
          have hmul : ((diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)).diag i) =
              x i * (((Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) := by
            rw [show (diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)).diag i
                = ((diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) by rfl]
            rw [mul_assoc]
            simp [Matrix.diagonal, Matrix.mul_apply]
            ring_nf
            simpa [mul_assoc] using
              (Finset.mul_sum Finset.univ (fun j : Fin n => (Q i j)^2 * y j) (x i)).symm
          have hmul' : ((diagonal x * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) =
              x i * (((Q : Matrix (Fin n) (Fin n) ℝ) * diagonal y * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) i i) := by
            simpa [Matrix.diag] using hmul
          rw [hmul', diagonal_conj_entry y Q i]
    _ = dotProduct x ((fun i j : Fin n => (Q i j)^2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) := by
          simp [Matrix.mulVec, dotProduct]


end
