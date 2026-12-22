/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.FourierMotzkin

/-!
# Iterated Fourier–Motzkin elimination

Starting with a finite system in `n` variables, the stage recursion keeps
the coefficient matrix and right-hand side together as the row index type
changes. At each positive dimension it eliminates the last variable. The
dimension at stage `k` is `n - k`, and the system is stationary at dimension
zero.

The successor feasibility theorem identifies the reduced solution set with
the projection of the preceding one. Rational entries of a real coefficient
matrix remain rational through the elimination stages.
-/

open scoped Matrix

@[expose] public section

variable {𝕜 : Type*}

section LinearOrderRing

-- The exposed stage projections reduce through the private recursion so that the row and
-- column types compute at stage zero and at successors.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable [Ring 𝕜] [LinearOrder 𝕜]

private abbrev FourierStageMatrixData (𝕜 : Type*) (n : ℕ) :=
  Σ ι : Type, Fintype ι × Matrix ι (Fin n) 𝕜

private def initial_fourier_stage_matrix_data {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    FourierStageMatrixData 𝕜 n :=
  ⟨Fin m, inferInstance, A⟩

private noncomputable def fourier_step_matrix_data {ι : Type} {n : ℕ}
    [rowFintype : Fintype ι] (A : Matrix ι (Fin (n + 1)) 𝕜) :
    FourierStageMatrixData 𝕜 n :=
  ⟨FourierStepIndex A, inferInstance, fourier_step_matrix A⟩

private noncomputable def next_fourier_stage_matrix_data :
    (Σ n : ℕ, FourierStageMatrixData 𝕜 n) → Σ n : ℕ, FourierStageMatrixData 𝕜 n
  | ⟨0, S⟩ => ⟨0, S⟩
  | ⟨n + 1, S⟩ => ⟨n, fourier_step_matrix_data (rowFintype := S.2.1) S.2.2⟩

private noncomputable def fourier_stage_matrix_data {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) : ℕ → Σ r : ℕ, FourierStageMatrixData 𝕜 r
  | 0 => ⟨n, initial_fourier_stage_matrix_data A⟩
  | k + 1 => next_fourier_stage_matrix_data (fourier_stage_matrix_data A k)

/-- The ambient dimension of the `k`th Fourier-Motzkin stage. -/
noncomputable abbrev fourier_stage_dim {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) : ℕ :=
  (fourier_stage_matrix_data A k).1

/-- The row-index family of the `k`th Fourier-Motzkin stage. -/
noncomputable abbrev fourier_stage_row {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) : Type :=
  (fourier_stage_matrix_data A k).2.1

/-- The canonical finite enumeration of the rows at stage `k`. -/
noncomputable instance fourier_stage_row_fintype {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) : Fintype (fourier_stage_row A k) :=
  (fourier_stage_matrix_data A k).2.2.1

/-- The coefficient matrix of the `k`th Fourier-Motzkin stage. -/
noncomputable abbrev fourier_stage_matrix {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    Matrix (fourier_stage_row A k) (Fin (fourier_stage_dim A k)) 𝕜 :=
  (fourier_stage_matrix_data A k).2.2.2

/-- The row count of the `k`th Fourier-Motzkin stage. -/
noncomputable abbrev fourier_stage_rows {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) : ℕ :=
  Fintype.card (fourier_stage_row A k)

private noncomputable def next_fourier_stage_rhs
    (S : Σ r : ℕ, FourierStageMatrixData 𝕜 r) (rhs : S.2.1 → 𝕜) :
    (next_fourier_stage_matrix_data S).2.1 → 𝕜 :=
  match S with
  | ⟨0, _⟩ => rhs
  | ⟨_ + 1, T⟩ => fourier_step_rhs T.2.2 rhs

private noncomputable def fourier_stage_rhs_data {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) :
    (k : ℕ) → (fourier_stage_matrix_data A k).2.1 → 𝕜
  | 0 => b
  | k + 1 => next_fourier_stage_rhs (fourier_stage_matrix_data A k) (fourier_stage_rhs_data A b k)

/-- The right-hand side of the system `A x ≤ b` after `k` Fourier-Motzkin elimination
steps. The sequence is stationary once no columns remain. -/
noncomputable abbrev fourier_stage_rhs {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (k : ℕ) :
    fourier_stage_row A k → 𝕜 :=
  fourier_stage_rhs_data A b k

/-- The initial stage has the original number of columns. -/
@[simp] theorem fourier_stage_dim_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    fourier_stage_dim A 0 = n :=
  rfl

/-- The coefficient matrix at stage zero is the input matrix. -/
@[simp] theorem fourier_stage_matrix_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    fourier_stage_matrix A 0 = A :=
  rfl

/-- The initial stage has the original number of rows. -/
@[simp] theorem fourier_stage_rows_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    fourier_stage_rows A 0 = m := by
  change Fintype.card (Fin m) = m
  exact Fintype.card_fin m

/-- The right-hand side at stage zero is the input vector. -/
@[simp] theorem fourier_stage_rhs_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) :
    fourier_stage_rhs A b 0 = b :=
  rfl

@[simp] private theorem next_fourier_stage_matrix_data_dim
    (S : Σ n : ℕ, FourierStageMatrixData 𝕜 n) :
    (next_fourier_stage_matrix_data S).1 = S.1 - 1 := by
  rcases S with ⟨n, S⟩
  cases n with
  | zero =>
      rfl
  | succ n =>
      rfl

/-- Advancing one Fourier-Motzkin stage lowers the ambient dimension by one, unless it is already
zero. -/
theorem fourier_stage_dim_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    fourier_stage_dim A (k + 1) = fourier_stage_dim A k - 1 := by
  exact (next_fourier_stage_matrix_data_dim (fourier_stage_matrix_data A k)).trans <|
    by simp [fourier_stage_dim]

/-- At dimension zero the matrix successor leaves the coefficient matrix unchanged after
transport to zero columns. -/
private theorem next_fourier_stage_matrix_of_dim_eq_zero
    (S : Σ d : ℕ, FourierStageMatrixData 𝕜 d) (h : S.1 = 0) :
    let S0 : Matrix S.2.1 (Fin 0) 𝕜 :=
      cast (congrArg (fun d ↦ Matrix S.2.1 (Fin d) 𝕜) h) S.2.2.2
    HEq (next_fourier_stage_matrix_data S).2.2.2 S0 := by
  -- Split on the package dimension so the successor definition selects its stationary branch.
  rcases S with ⟨d, T⟩
  dsimp at h ⊢
  cases d with
  | zero =>
      cases h
      rfl
  | succ d =>
      cases h

/-- At dimension zero the successor preserves the right-hand side. -/
private theorem next_fourier_stage_rhs_of_dim_eq_zero
    (S : Σ d : ℕ, FourierStageMatrixData 𝕜 d) (rhs : S.2.1 → 𝕜) (h : S.1 = 0) :
    HEq (next_fourier_stage_rhs S rhs) rhs := by
  -- The zero-dimensional constructor returns the supplied right-hand side unchanged.
  rcases S with ⟨d, T⟩
  dsimp at h ⊢
  cases d with
  | zero =>
      cases h
      rfl
  | succ d =>
      cases h

/-- At positive dimension the successor matrix is the one-step Fourier-Motzkin matrix
after transporting the current matrix to the specified column type. -/
private theorem next_fourier_stage_matrix_of_dim_eq_succ {r : ℕ}
    (S : Σ d : ℕ, FourierStageMatrixData 𝕜 d) (h : S.1 = r + 1) :
    let Sr : Matrix S.2.1 (Fin (r + 1)) 𝕜 :=
      cast (congrArg (fun d ↦ Matrix S.2.1 (Fin d) 𝕜) h) S.2.2.2
    HEq (next_fourier_stage_matrix_data S).2.2.2 (fourier_step_matrix Sr) := by
  -- Split on the stored dimension and use `h` to normalize the positive branch and its cast.
  rcases S with ⟨d, T⟩
  dsimp at h ⊢
  cases d with
  | zero =>
      cases h
  | succ d =>
      cases h
      rfl

/-- At positive dimension the successor right-hand side is the one-step Fourier-Motzkin
right-hand side computed with the transported current matrix. -/
private theorem next_fourier_stage_rhs_of_dim_eq_succ {r : ℕ}
    (S : Σ d : ℕ, FourierStageMatrixData 𝕜 d) (rhs : S.2.1 → 𝕜) (h : S.1 = r + 1) :
    let Sr : Matrix S.2.1 (Fin (r + 1)) 𝕜 :=
      cast (congrArg (fun d ↦ Matrix S.2.1 (Fin d) 𝕜) h) S.2.2.2
    HEq (next_fourier_stage_rhs S rhs) (fourier_step_rhs Sr rhs) := by
  -- The positive constructor reduces both the matrix cast and the right-hand-side update.
  rcases S with ⟨d, T⟩
  dsimp at h ⊢
  cases d with
  | zero =>
      cases h
  | succ d =>
      cases h
      rfl

/-- At positive dimension a single row equivalence identifies the successor matrix and
right-hand side with the one-step elimination data after both column transports. -/
private theorem next_fourier_stage_reindex_data {r : ℕ}
    (S : Σ d : ℕ, FourierStageMatrixData 𝕜 d) (rhs : S.2.1 → 𝕜)
    (h : S.1 = r + 1) (hNext : (next_fourier_stage_matrix_data S).1 = r) :
    ∃ e : (next_fourier_stage_matrix_data S).2.1 ≃
        FourierStepIndex
          (cast (congrArg (fun d ↦ Matrix S.2.1 (Fin d) 𝕜) h) S.2.2.2),
      (next_fourier_stage_matrix_data S).2.2.2 =
        cast
          (congrArg
            (fun d ↦ Matrix (next_fourier_stage_matrix_data S).2.1 (Fin d) 𝕜) hNext.symm)
          ((fourier_step_matrix
              (cast (congrArg (fun d ↦ Matrix S.2.1 (Fin d) 𝕜) h) S.2.2.2)).reindex
            e.symm (Equiv.refl _)) ∧
        next_fourier_stage_rhs S rhs =
          fun i ↦
            fourier_step_rhs
              (cast (congrArg (fun d ↦ Matrix S.2.1 (Fin d) 𝕜) h) S.2.2.2)
              rhs (e i) := by
  -- Split the package and normalize both dimension equalities before choosing the row equivalence.
  rcases S with ⟨d, T⟩
  dsimp at h hNext ⊢
  cases d with
  | zero =>
      cases h
  | succ d =>
      cases h
      cases hNext
      -- Both successor presentations now have the same row type, so the identity equivalence works.
      refine ⟨Equiv.refl _, ?_, ?_⟩
      · rfl
      · rfl

/-- If the current stage has no variables left, advancing one stage leaves the coefficient matrix
unchanged. -/
theorem fourier_stage_matrix_succ_of_dim_eq_zero {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (h : fourier_stage_dim A k = 0) :
    let Ak0 : Matrix (fourier_stage_row A k) (Fin 0) 𝕜 :=
      cast
        (congrArg (fun d ↦ Matrix (fourier_stage_row A k) (Fin d) 𝕜) h)
        (fourier_stage_matrix A k)
    HEq (fourier_stage_matrix A (k + 1)) Ak0 := by
  -- Apply the package-level computation rule to the current stage and unfold only projections.
  simpa [fourier_stage_dim, fourier_stage_matrix, fourier_stage_row,
    fourier_stage_matrix_data] using
    next_fourier_stage_matrix_of_dim_eq_zero (fourier_stage_matrix_data A k) h

/-- If the current stage has no variables left, advancing one stage leaves the right-hand side
unchanged. -/
theorem fourier_stage_rhs_succ_of_dim_eq_zero {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (h : fourier_stage_dim A k = 0) :
    HEq (fourier_stage_rhs A b (k + 1)) (fourier_stage_rhs A b k) := by
  -- Apply the package-level stationary computation rule to the stored stage right-hand side.
  exact next_fourier_stage_rhs_of_dim_eq_zero
      (fourier_stage_matrix_data A k) (fourier_stage_rhs_data A b k) h

/-- If the current stage has one more coordinate to eliminate, the next coefficient matrix is the
canonical one-step Fourier-Motzkin elimination of the current stage. -/
theorem fourier_stage_matrix_succ_of_dim_eq_succ {m n r k : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (h : fourier_stage_dim A k = r + 1) :
    let Ak : Matrix (fourier_stage_row A k) (Fin (r + 1)) 𝕜 :=
      cast
        (congrArg (fun d ↦ Matrix (fourier_stage_row A k) (Fin d) 𝕜) h)
        (fourier_stage_matrix A k)
    HEq (fourier_stage_matrix A (k + 1)) (fourier_step_matrix Ak) := by
  -- Bridge the public stage projections to the positive package-level computation rule.
  simpa [fourier_stage_dim, fourier_stage_matrix, fourier_stage_row,
    fourier_stage_matrix_data] using
    next_fourier_stage_matrix_of_dim_eq_succ (fourier_stage_matrix_data A k) h

/-- If the current stage has one more coordinate to eliminate, the next right-hand side is the
canonical one-step Fourier-Motzkin elimination of the current stage. -/
theorem fourier_stage_rhs_succ_of_dim_eq_succ {m n r k : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜) (h : fourier_stage_dim A k = r + 1) :
    let Ak : Matrix (fourier_stage_row A k) (Fin (r + 1)) 𝕜 :=
      cast
        (congrArg (fun d ↦ Matrix (fourier_stage_row A k) (Fin d) 𝕜) h)
        (fourier_stage_matrix A k)
    HEq (fourier_stage_rhs A b (k + 1)) (fourier_step_rhs Ak (fourier_stage_rhs A b k)) := by
  -- Bridge the stored matrix and right-hand side to the package-level successor computation.
  simpa [fourier_stage_dim, fourier_stage_rhs, fourier_stage_rhs_data,
    fourier_stage_matrix, fourier_stage_row, fourier_stage_matrix_data] using
    next_fourier_stage_rhs_of_dim_eq_succ
      (fourier_stage_matrix_data A k) (fourier_stage_rhs_data A b k) h

/-- At dimension `r + 1`, a single row equivalence identifies the successor matrix and right-hand
side with one-step Fourier-Motzkin elimination after transporting the column dimensions. -/
theorem fourier_stage_succ_reindex_data {m n r k : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (h : fourier_stage_dim A k = r + 1)
    (hNext : fourier_stage_dim A (k + 1) = r) :
    ∃ e : fourier_stage_row A (k + 1) ≃
        FourierStepIndex
          (cast
            (congrArg (fun d ↦ Matrix (fourier_stage_row A k) (Fin d) 𝕜) h)
            (fourier_stage_matrix A k)),
      fourier_stage_matrix A (k + 1) =
        cast
          (congrArg (fun d ↦ Matrix (fourier_stage_row A (k + 1)) (Fin d) 𝕜) hNext.symm)
          ((fourier_step_matrix
              (cast
                (congrArg (fun d ↦ Matrix (fourier_stage_row A k) (Fin d) 𝕜) h)
                (fourier_stage_matrix A k))).reindex e.symm (Equiv.refl _)) ∧
        fourier_stage_rhs A b (k + 1) =
          fun i ↦
            fourier_step_rhs
              (cast
                (congrArg (fun d ↦ Matrix (fourier_stage_row A k) (Fin d) 𝕜) h)
                (fourier_stage_matrix A k))
              (fourier_stage_rhs A b k)
              (e i) := by
  -- Instantiate the package-level reindexing interface at the stored stage and right-hand side.
  exact next_fourier_stage_reindex_data
      (fourier_stage_matrix_data A k) (fourier_stage_rhs_data A b k) h hNext

/-- For an explicit stage-data package with successor ambient dimension, the next-stage
feasibility proposition is definitionally the ordinary one-step Fourier-Motzkin feasibility
proposition. -/
private theorem next_fourier_stage_feasibility_iff
    {r : ℕ}
    (S : Σ d : ℕ, FourierStageMatrixData 𝕜 d)
    (rhs : S.2.1 → 𝕜)
    (h : S.1 = r + 1)
    (hNext : (next_fourier_stage_matrix_data S).1 = r)
    (x : Fin r → 𝕜) :
    let Ak : Matrix S.2.1 (Fin (r + 1)) 𝕜 :=
      cast (congrArg (fun d ↦ Matrix S.2.1 (Fin d) 𝕜) h) S.2.2.2
    let xNext : Fin ((next_fourier_stage_matrix_data S).1) → 𝕜 :=
      cast (congrArg (fun d ↦ Fin d → 𝕜) hNext.symm) x
    (next_fourier_stage_matrix_data S).2.2.2 *ᵥ xNext ≤ next_fourier_stage_rhs S rhs ↔
      fourier_step_matrix Ak *ᵥ x ≤ fourier_step_rhs Ak rhs := by
  -- Unfold the sigma package once: when its dimension is `r + 1`, the successor stage is
  -- literally the one-step Fourier-Motzkin stage on the packaged matrix and right-hand side.
  cases S with
  | mk dim T =>
      dsimp at h hNext ⊢
      cases dim with
      | zero =>
          cases h
      | succ dim =>
          cases h
          cases hNext
          rfl

/-- If the current stage still has one last coordinate to eliminate, then successor-stage
feasibility is exactly the ordinary one-step Fourier-Motzkin feasibility condition after the
canonical column cast. -/
theorem fourier_stage_succ_feasibility_iff {m n r k : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (b : Fin m → 𝕜)
    (h : fourier_stage_dim A k = r + 1)
    (hNext : fourier_stage_dim A (k + 1) = r) (x : Fin r → 𝕜) :
    let Ak : Matrix (fourier_stage_row A k) (Fin (r + 1)) 𝕜 :=
      cast
        (congrArg (fun d ↦ Matrix (fourier_stage_row A k) (Fin d) 𝕜) h)
        (fourier_stage_matrix A k)
    let xNext : Fin (fourier_stage_dim A (k + 1)) → 𝕜 :=
      cast (congrArg (fun d ↦ Fin d → 𝕜) hNext.symm) x
    fourier_stage_matrix A (k + 1) *ᵥ xNext ≤ fourier_stage_rhs A b (k + 1) ↔
      fourier_step_matrix Ak *ᵥ x ≤ fourier_step_rhs Ak (fourier_stage_rhs A b k) := by
  let S : Σ d : ℕ, FourierStageMatrixData 𝕜 d := fourier_stage_matrix_data A k
  have hS : S.1 = r + 1 := h
  have hNextS : (next_fourier_stage_matrix_data S).1 = r := by
    simpa [S, fourier_stage_dim, fourier_stage_matrix_data] using hNext
  exact next_fourier_stage_feasibility_iff S (fourier_stage_rhs A b k) hS hNextS x

/-- After `k` elimination steps, the ambient dimension is `n - k`. -/
theorem fourier_stage_dim_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (k : ℕ) :
    fourier_stage_dim A k = n - k := by
  induction k with
  | zero =>
      rfl
  | succ k ih =>
      calc
        fourier_stage_dim A (k + 1) = fourier_stage_dim A k - 1 := fourier_stage_dim_succ A k
        _ = (n - k) - 1 := by rw [ih]
        _ = n - (k + 1) := by omega

end LinearOrderRing

namespace FourierMotzkin

/-- Before the last elimination step, the current tail has one more coordinate
than the next tail. -/
private lemma tail_length_succ_eq {k t : ℕ} (ht : t < k) :
    k - t = (k - (t + 1)) + 1 := by
  omega

/-- Transporting the column dimension of a matrix evaluates by casting the column index back. -/
private lemma cast_matrix_entry_eq
    {ι : Type*} {p q : ℕ}
    (h : p = q)
    (A : Matrix ι (Fin p) ℝ)
    (i : ι)
    (j : Fin q) :
    cast (congrArg (fun t ↦ Matrix ι (Fin t) ℝ) h) A i j = A i (Fin.cast h.symm j) := by
  -- Eliminate the equality proof so the transported matrix entry becomes definitional.
  cases h
  rfl

/-- One Fourier–Motzkin step preserves entrywise rational-cast coefficients. -/
private lemma step_matrix_entries_are_rational
    {ι : Type*} {n : ℕ}
    (A : Matrix ι (Fin (n + 1)) ℝ)
    (hA : ∀ i j, ∃ q : ℚ, A i j = (q : ℝ)) :
    ∀ s : FourierStepIndex A, ∀ j : Fin n,
      ∃ q : ℚ, fourier_step_matrix A s j = (q : ℝ) := by
  intro s j
  -- Read the explicit step-row formula and combine the rational witnesses by rational arithmetic.
  rcases s with ⟨i, k⟩ | i
  · rcases hA i.1 (Fin.last n) with ⟨qiLast, hqiLast⟩
    rcases hA k.1 (Fin.last n) with ⟨qkLast, hqkLast⟩
    rcases hA i.1 j.castSucc with ⟨qij, hqij⟩
    rcases hA k.1 j.castSucc with ⟨qkj, hqkj⟩
    refine ⟨qiLast * qkj - qkLast * qij, ?_⟩
    calc
      fourier_step_matrix A (Sum.inl (i, k)) j
          = (qiLast : ℝ) * (qkj : ℝ) - (qkLast : ℝ) * (qij : ℝ) := by
              simp [fourier_step_matrix, hqiLast, hqkLast, hqij, hqkj]
      _ = ((qiLast * qkj : ℚ) : ℝ) - ((qkLast * qij : ℚ) : ℝ) := by
            rw [Rat.cast_mul, Rat.cast_mul]
      _ = ((qiLast * qkj - qkLast * qij : ℚ) : ℝ) := by
            rw [← Rat.cast_sub]
  · simpa [fourier_step_matrix] using hA i.1 j.castSucc

/-- If the entries of `A` are rational casts, then every entry at Fourier–Motzkin
stage `t` is a rational cast provided `t` is at most the initial number of columns.
Each elimination step combines coefficients using only multiplication and subtraction. -/
theorem stage_matrix_entries_are_rational
    {m n t : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ i j, ∃ q : ℚ, A i j = (q : ℝ)) (ht : t ≤ n)
    (i : fourier_stage_row A t) (j : Fin (fourier_stage_dim A t)) :
    ∃ q : ℚ, fourier_stage_matrix A t i j = (q : ℝ) := by
  induction t with
  | zero =>
      -- Stage `0` is the starting matrix itself.
      simpa using hA i j
  | succ t ih =>
      have htle : t ≤ n := by omega
      let r : ℕ := n - (t + 1)
      have hDim : fourier_stage_dim A t = r + 1 := by
        rw [fourier_stage_dim_eq]
        dsimp [r]
        omega
      let Mk : Matrix (fourier_stage_row A t) (Fin (r + 1)) ℝ :=
        cast
          (congrArg (fun q ↦ Matrix (fourier_stage_row A t) (Fin q) ℝ) hDim)
          (fourier_stage_matrix A t)
      have hMk :
          ∀ a : fourier_stage_row A t, ∀ b : Fin (r + 1), ∃ q : ℚ, Mk a b = (q : ℝ) := by
        intro a b
        rcases ih htle a (Fin.cast hDim.symm b) with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        -- Read the casted predecessor-stage entry by transporting the column index back.
        rw [show Mk a b = fourier_stage_matrix A t a (Fin.cast hDim.symm b) by
          simpa [Mk] using cast_matrix_entry_eq hDim (fourier_stage_matrix A t) a b]
        exact hq
      have hNext : fourier_stage_dim A (t + 1) = r :=
        fourier_stage_dim_eq A (t + 1)
      rcases fourier_stage_succ_reindex_data A 0 hDim hNext with ⟨e, hMatrixEq, _⟩
      -- Normalize the successor-stage columns so the reindexed step matrix can be read entrywise.
      have hEntry :
          fourier_stage_matrix A (t + 1) i j =
            fourier_step_matrix Mk (e i) (Fin.cast hNext j) := by
        -- Read the successor-stage casted entry through the reindexing equivalence from one step.
        have hEntry0 := congrFun (congrFun hMatrixEq i) j
        have hCastEntry :=
          cast_matrix_entry_eq
            (h := hNext.symm)
            (((fourier_step_matrix Mk).reindex e.symm (Equiv.refl _)))
            i
            j
        rw [hCastEntry] at hEntry0
        simpa [Matrix.reindex_apply] using hEntry0
      rcases
        step_matrix_entries_are_rational Mk hMk (e i) (Fin.cast hNext j)
        with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [hEntry, hq]

end FourierMotzkin
