/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
-/

module

import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Linarith
public import ReasLib.Analysis.Convex.FinitelyGeneratedCone
import ReasLib.LinearAlgebra.Matrix.MulVecOrder
public import ReasLib.Optimization.FourierMotzkin.Iteration

/-!
# A homogeneous lift for finitely generated cones

For a generator matrix `R`, the lift expresses cone membership as feasibility
of `x = R μ` with `μ ≥ 0`. The block matrix encodes the equality by two opposite
inequalities and places the coefficient coordinates last. Fourier–Motzkin
elimination removes those coordinates in succession, leaving a system in `x`
alone that is equivalent to cone membership. The lifted matrix has rational
entries whenever the generator matrix does.
-/

open scoped Matrix

public section

/-- The sum-indexed block matrix for the lifted homogeneous system before
reindexing rows and columns back to `Fin`. -/
private def liftedConeMatrixBase
    {n k : ℕ} (R : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin n ⊕ (Fin n ⊕ Fin k)) (Fin n ⊕ Fin k) ℝ :=
  Matrix.fromRows
    (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) ℝ) (-R))
    (Matrix.fromRows
      (Matrix.fromCols (-(1 : Matrix (Fin n) (Fin n) ℝ)) R)
      (Matrix.fromCols (0 : Matrix (Fin k) (Fin n) ℝ) (-(1 : Matrix (Fin k) (Fin k) ℝ))))

/-- The canonical row equivalence that identifies the three row blocks of
the lifted homogeneous system with a single `Fin` index family. -/
private abbrev liftedConeMatrixRowEquiv
    {n k : ℕ} : Fin (n + (n + k)) ≃ Fin n ⊕ (Fin n ⊕ Fin k) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)

/-- The canonical column equivalence that splits the lifted variables into
the `x`-coordinates and the trailing coefficient coordinates. -/
private abbrev liftedConeMatrixColEquiv
    {n k : ℕ} : Fin (n + k) ≃ Fin n ⊕ Fin k :=
  finSumFinEquiv.symm

/-- The homogeneous lifted system whose rows encode `x - Rμ ≤ 0`,
`-x + Rμ ≤ 0`, and `-μ ≤ 0`, with the coefficient variables placed in the trailing coordinates. -/
@[expose] def liftedConeMatrix
    {n k : ℕ} (R : Matrix (Fin n) (Fin k) ℝ) :
    Matrix (Fin (n + (n + k))) (Fin (n + k)) ℝ :=
  Matrix.submatrix
    (Matrix.fromRows
      (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) ℝ) (-R))
      (Matrix.fromRows
        (Matrix.fromCols (-(1 : Matrix (Fin n) (Fin n) ℝ)) R)
        (Matrix.fromCols (0 : Matrix (Fin k) (Fin n) ℝ) (-(1 : Matrix (Fin k) (Fin k) ℝ)))))
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm))
    finSumFinEquiv.symm

/-- The first block of the lifted system is exactly `x - R *ᵥ μ`. -/
lemma liftedConeMatrix_first_block
    {n k : ℕ} (R : Matrix (Fin n) (Fin k) ℝ)
    (x : Fin n → ℝ) (μ : Fin k → ℝ) (i : Fin n) :
    (liftedConeMatrix R *ᵥ Fin.append x μ) (Fin.castAdd (n + k) i) =
      x i - (R *ᵥ μ) i := by
  -- Reindex to the block matrix, then read off the first block.
  have hmul :=
    Matrix.submatrix_mulVec_equiv (liftedConeMatrixBase R) (Fin.append x μ)
      liftedConeMatrixRowEquiv liftedConeMatrixColEquiv
  have happend : Fin.append x μ ∘ liftedConeMatrixColEquiv.symm = Sum.elim x μ := by
    exact Fin.append_comp_sumElim (xs := x) (ys := μ)
  have hrow :
      (liftedConeMatrix R *ᵥ Fin.append x μ) (Fin.castAdd (n + k) i) =
        (liftedConeMatrixBase R *ᵥ Sum.elim x μ) (Sum.inl i) := by
    have hrow' := congrFun hmul (Fin.castAdd (n + k) i)
    rw [happend] at hrow'
    simpa [liftedConeMatrix, liftedConeMatrixBase, liftedConeMatrixRowEquiv,
      finSumFinEquiv_symm_apply_castAdd] using hrow'
  calc
    (liftedConeMatrix R *ᵥ Fin.append x μ) (Fin.castAdd (n + k) i)
        = (liftedConeMatrixBase R *ᵥ Sum.elim x μ) (Sum.inl i) := hrow
    _ = x i - (R *ᵥ μ) i := by
      simp [liftedConeMatrixBase, Matrix.neg_mulVec, sub_eq_add_neg]

/-- The second block of the lifted system is exactly `-x + R *ᵥ μ`. -/
lemma liftedConeMatrix_second_block
    {n k : ℕ} (R : Matrix (Fin n) (Fin k) ℝ)
    (x : Fin n → ℝ) (μ : Fin k → ℝ) (i : Fin n) :
    (liftedConeMatrix R *ᵥ Fin.append x μ) (Fin.natAdd n (Fin.castAdd k i)) =
      -x i + (R *ᵥ μ) i := by
  -- Reindex to the block matrix, then read off the second block.
  have hmul :=
    Matrix.submatrix_mulVec_equiv (liftedConeMatrixBase R) (Fin.append x μ)
      liftedConeMatrixRowEquiv liftedConeMatrixColEquiv
  have happend : Fin.append x μ ∘ liftedConeMatrixColEquiv.symm = Sum.elim x μ := by
    exact Fin.append_comp_sumElim (xs := x) (ys := μ)
  have hrow :
      (liftedConeMatrix R *ᵥ Fin.append x μ) (Fin.natAdd n (Fin.castAdd k i)) =
        (liftedConeMatrixBase R *ᵥ Sum.elim x μ) (Sum.inr (Sum.inl i)) := by
    have hrow' := congrFun hmul (Fin.natAdd n (Fin.castAdd k i))
    rw [happend] at hrow'
    simpa [liftedConeMatrix, liftedConeMatrixBase, liftedConeMatrixRowEquiv, finSumFinEquiv_symm_apply_natAdd,
      finSumFinEquiv_symm_apply_castAdd] using hrow'
  calc
    (liftedConeMatrix R *ᵥ Fin.append x μ) (Fin.natAdd n (Fin.castAdd k i))
        = (liftedConeMatrixBase R *ᵥ Sum.elim x μ) (Sum.inr (Sum.inl i)) := hrow
    _ = -x i + (R *ᵥ μ) i := by
      have hblock :=
        Matrix.fromBlocks_mulVec (-(1 : Matrix (Fin n) (Fin n) ℝ)) R
          (0 : Matrix (Fin k) (Fin n) ℝ) (-(1 : Matrix (Fin k) (Fin k) ℝ)) (Sum.elim x μ)
      simpa [liftedConeMatrixBase, Matrix.neg_mulVec] using congrFun hblock (Sum.inl i)

/-- The final block of the lifted matrix applied to `Fin.append x μ` is `-μ`. -/
lemma liftedConeMatrix_third_block
    {n k : ℕ} (R : Matrix (Fin n) (Fin k) ℝ)
    (x : Fin n → ℝ) (μ : Fin k → ℝ) (l : Fin k) :
    (liftedConeMatrix R *ᵥ Fin.append x μ) (Fin.natAdd n (Fin.natAdd n l)) =
      -μ l := by
  -- Reindex to the block matrix, then read off the nonnegativity block.
  have hmul :=
    Matrix.submatrix_mulVec_equiv (liftedConeMatrixBase R) (Fin.append x μ)
      liftedConeMatrixRowEquiv liftedConeMatrixColEquiv
  have happend : Fin.append x μ ∘ liftedConeMatrixColEquiv.symm = Sum.elim x μ := by
    exact Fin.append_comp_sumElim (xs := x) (ys := μ)
  have hrow :
      (liftedConeMatrix R *ᵥ Fin.append x μ) (Fin.natAdd n (Fin.natAdd n l)) =
        (liftedConeMatrixBase R *ᵥ Sum.elim x μ) (Sum.inr (Sum.inr l)) := by
    have hrow' := congrFun hmul (Fin.natAdd n (Fin.natAdd n l))
    rw [happend] at hrow'
    simpa [liftedConeMatrix, liftedConeMatrixBase, liftedConeMatrixRowEquiv, finSumFinEquiv_symm_apply_natAdd] using
      hrow'
  calc
    (liftedConeMatrix R *ᵥ Fin.append x μ) (Fin.natAdd n (Fin.natAdd n l))
        = (liftedConeMatrixBase R *ᵥ Sum.elim x μ) (Sum.inr (Sum.inr l)) := hrow
    _ = -μ l := by
      have hblock :=
        Matrix.fromBlocks_mulVec (-(1 : Matrix (Fin n) (Fin n) ℝ)) R
          (0 : Matrix (Fin k) (Fin n) ℝ) (-(1 : Matrix (Fin k) (Fin k) ℝ)) (Sum.elim x μ)
      simpa [liftedConeMatrixBase, Matrix.neg_mulVec] using congrFun hblock (Sum.inr l)

/-- The lifted homogeneous system is equivalent to the cone
membership data `R *ᵥ μ = x` together with `μ ≥ 0`. -/
lemma lifted_matrix_cone_system_iff
    {n k : ℕ} (R : Matrix (Fin n) (Fin k) ℝ)
    (x : Fin n → ℝ) (μ : Fin k → ℝ) :
    liftedConeMatrix R *ᵥ Fin.append x μ ≤ 0 ↔ R *ᵥ μ = x ∧ 0 ≤ μ := by
  constructor
  · intro hLifted
    refine ⟨?_, ?_⟩
    · -- The two `x ± Rμ` row blocks force equality coordinatewise.
      ext i
      have h₁ : x i - (R *ᵥ μ) i ≤ 0 := by
        simpa [liftedConeMatrix_first_block] using hLifted (Fin.castAdd (n + k) i)
      have h₂ : -x i + (R *ᵥ μ) i ≤ 0 := by
        simpa [liftedConeMatrix_second_block] using hLifted (Fin.natAdd n (Fin.castAdd k i))
      linarith
    · -- The trailing block is precisely the nonnegativity condition on `μ`.
      intro l
      have hμ : -μ l ≤ 0 := by
        simpa [liftedConeMatrix_third_block] using hLifted (Fin.natAdd n (Fin.natAdd n l))
      exact neg_nonpos.mp hμ
  · rintro ⟨hEq, hμ_nonneg⟩
    intro s
    -- Check the three row blocks separately against the equality `R *ᵥ μ = x`.
    cases s using Fin.addCases with
    | left i =>
        have hi : x i - (R *ᵥ μ) i = 0 := by
          simp [hEq]
        simp [liftedConeMatrix_first_block, hi]
    | right s =>
        cases s using Fin.addCases with
        | left i =>
            have hi : -x i + (R *ᵥ μ) i = 0 := by
              simp [hEq]
            simp [liftedConeMatrix_second_block, hi]
        | right l =>
            have hμ : -μ l ≤ 0 := by
              exact neg_nonpos.mpr (hμ_nonneg l)
            simpa [liftedConeMatrix_third_block] using hμ

/-- After `t` Fourier eliminations on the lifted homogeneous system,
exactly the `n` visible coordinates and the remaining `k - t` coefficient coordinates survive. -/
lemma lifted_fourier_stage_dim_eq_tail
    {n k : ℕ} (R : Matrix (Fin n) (Fin k) ℝ) (t : ℕ) (ht : t ≤ k) :
    fourier_stage_dim (liftedConeMatrix R) t = n + (k - t) := by
  -- The lifted system starts with `n + k` variables, and each elimination step removes one of the
  -- trailing coefficient coordinates.
  calc
    fourier_stage_dim (liftedConeMatrix R) t = (n + k) - t := by
      simpa using fourier_stage_dim_eq (liftedConeMatrix R) t
    _ = n + (k - t) := by
      omega

/-- If fewer than `k` coefficient coordinates have been eliminated, then
the current lifted stage still has one trailing coefficient that can be removed next. -/
lemma lifted_fourier_stage_dim_tail_succ
    {n k : ℕ} (R : Matrix (Fin n) (Fin k) ℝ) {t : ℕ} (ht : t < k) :
    fourier_stage_dim (liftedConeMatrix R) t = (n + (k - (t + 1))) + 1 ∧
      fourier_stage_dim (liftedConeMatrix R) (t + 1) = n + (k - (t + 1)) := by
  constructor
  · -- Normalize the current stage into the successor shape required by one-step elimination.
    rw [lifted_fourier_stage_dim_eq_tail R t (Nat.le_of_lt ht)]
    omega
  · -- The next stage has exactly one fewer trailing coefficient coordinate.
    rw [lifted_fourier_stage_dim_eq_tail R (t + 1) (Nat.succ_le_of_lt ht)]

/-- After all `k` eliminations, only the visible `x`-coordinates remain
in the lifted system. -/
lemma lifted_fourier_stage_dim_terminal
    {n k : ℕ} (R : Matrix (Fin n) (Fin k) ℝ) :
    fourier_stage_dim (liftedConeMatrix R) k = n := by
  -- Specialize the general stage-dimension formula to the terminal elimination stage.
  simpa using lifted_fourier_stage_dim_eq_tail R k le_rfl

/-- A point lies in the matrix cone exactly when it admits a feasible
extension to the lifted homogeneous system. -/
lemma mem_matrix_cone_iff_exists_lifted_feasible
    {n k : ℕ} {R : Matrix (Fin n) (Fin k) ℝ} {x : Fin n → ℝ} :
    x ∈ matrix_cone R ↔ ∃ μ : Fin k → ℝ, liftedConeMatrix R *ᵥ Fin.append x μ ≤ 0 := by
  constructor
  · intro hx
    -- Unpack matrix-cone membership into the textbook witness `μ ≥ 0` with `R *ᵥ μ = x`.
    rcases mem_matrix_cone_iff.mp hx with ⟨μ, hμ_nonneg, hμx⟩
    refine ⟨μ, ?_⟩
    exact (lifted_matrix_cone_system_iff R x μ).2 ⟨hμx, hμ_nonneg⟩
  · rintro ⟨μ, hμ⟩
    -- Conversely, any feasible lifted witness gives the nonnegative coefficient vector for `x`.
    rcases (lifted_matrix_cone_system_iff R x μ).1 hμ with ⟨hμx, hμ_nonneg⟩
    exact mem_matrix_cone_iff.mpr ⟨μ, hμ_nonneg, hμx⟩

/-- One Fourier elimination step on the lifted homogeneous system removes
exactly the last surviving coefficient coordinate. -/
lemma lifted_fourier_stage_succ_iff_exists_last
    {n k : ℕ}
    (R : Matrix (Fin n) (Fin k) ℝ)
    {t : ℕ}
    (ht : t < k)
    (z : Fin (n + (k - (t + 1))) → ℝ) :
    fourier_stage_matrix (liftedConeMatrix R) (t + 1) *ᵥ
        cast
          (congrArg (fun q ↦ Fin q → ℝ) (lifted_fourier_stage_dim_tail_succ R ht).2.symm)
          z ≤
      fourier_stage_rhs (liftedConeMatrix R) 0 (t + 1) ↔
      ∃ last : ℝ,
        fourier_stage_matrix (liftedConeMatrix R) t *ᵥ
            cast
              (congrArg
                (fun q ↦ Fin q → ℝ)
                (lifted_fourier_stage_dim_tail_succ R ht).1.symm)
              (Fin.snoc z last) ≤
          fourier_stage_rhs (liftedConeMatrix R) 0 t := by
  rcases lifted_fourier_stage_dim_tail_succ R ht with ⟨hDim, hNext⟩
  let Mk : Matrix (fourier_stage_row (liftedConeMatrix R) t)
      (Fin ((n + (k - (t + 1))) + 1)) ℝ :=
    cast
      (congrArg
        (fun q ↦
          Matrix (fourier_stage_row (liftedConeMatrix R) t) (Fin q) ℝ)
        hDim)
      (fourier_stage_matrix (liftedConeMatrix R) t)
  -- First transport the stage-`t+1` feasibility proposition to the canonical one-step system.
  calc
    fourier_stage_matrix (liftedConeMatrix R) (t + 1) *ᵥ
        cast (congrArg (fun q ↦ Fin q → ℝ) hNext.symm) z ≤
          fourier_stage_rhs (liftedConeMatrix R) 0 (t + 1)
      ↔ fourier_step_matrix Mk *ᵥ z ≤
          fourier_step_rhs Mk (fourier_stage_rhs (liftedConeMatrix R) 0 t) := by
            simpa [Mk] using
              fourier_stage_succ_feasibility_iff (liftedConeMatrix R) 0 hDim hNext z
    _ ↔ ∃ last : ℝ, Mk *ᵥ Fin.snoc z last ≤ fourier_stage_rhs (liftedConeMatrix R) 0 t := by
          simpa [satisfies_fourier_motzkin_step] using
            fourier_motzkin_step_iff_exists_last_coordinate
              Mk
              (fourier_stage_rhs (liftedConeMatrix R) 0 t)
              z
    _ ↔ ∃ last : ℝ,
          fourier_stage_matrix (liftedConeMatrix R) t *ᵥ
              cast
                (congrArg (fun q ↦ Fin q → ℝ) hDim.symm)
                (Fin.snoc z last) ≤
            fourier_stage_rhs (liftedConeMatrix R) 0 t := by
          -- Undo the column transport on the stage-`t` matrix once the last coordinate is restored.
          refine exists_congr ?_
          intro last
          simpa [Mk] using
            Matrix.cast_mulVec_le_iff
              hDim
              (fourier_stage_matrix (liftedConeMatrix R) t)
              (fourier_stage_rhs (liftedConeMatrix R) 0 t)
              (Fin.snoc z last)

/-- Casting a `Fin`-indexed function across a dimension equality is the
same as precomposing with the inverse `Fin.cast`. -/
private lemma cast_fin_fn_eq_comp
    {α : Sort*} {p q : ℕ} (h : p = q) (x : Fin p → α) :
    cast (congrArg (fun t ↦ Fin t → α) h) x = x ∘ Fin.cast h.symm := by
  -- Eliminate the equality proof so that the cast becomes definitional.
  cases h
  rfl

/-- When one more coefficient coordinate remains, its tail length is the
previous tail length minus one. -/
private lemma lifted_tail_succ_eq
    {k t : ℕ} (ht : t < k) :
    k - t = (k - (t + 1)) + 1 := by
  -- This is the arithmetic normalization needed to decompose the stage-`t` witness by `Fin.snoc`.
  omega

/-- Rewriting the stage-`t` feasibility witness by decomposing the
surviving coefficient block as a casted `Fin.snoc`. -/
private lemma append_snoc_stage_feasibility_iff
    {n k t : ℕ}
    (R : Matrix (Fin n) (Fin k) ℝ)
    {ht : t < k}
    (x : Fin n → ℝ)
    (z : Fin (k - (t + 1)) → ℝ)
    (last : ℝ) :
    fourier_stage_matrix (liftedConeMatrix R) t *ᵥ
        cast
          (congrArg
            (fun q ↦ Fin q → ℝ)
            (lifted_fourier_stage_dim_eq_tail R t (Nat.le_of_lt ht)).symm)
          (Fin.append x
            (cast
              (congrArg (fun q ↦ Fin q → ℝ) (lifted_tail_succ_eq ht).symm)
              (Fin.snoc z last))) ≤
      fourier_stage_rhs (liftedConeMatrix R) 0 t
    ↔
    fourier_stage_matrix (liftedConeMatrix R) t *ᵥ
        cast
          (congrArg
            (fun q ↦ Fin q → ℝ)
            (lifted_fourier_stage_dim_tail_succ R ht).1.symm)
          (Fin.snoc (Fin.append x z) last) ≤
      fourier_stage_rhs (liftedConeMatrix R) 0 t := by
  have hvec :
      cast
          (congrArg
            (fun q ↦ Fin q → ℝ)
            (lifted_fourier_stage_dim_eq_tail R t (Nat.le_of_lt ht)).symm)
          (Fin.append x
            (cast
              (congrArg (fun q ↦ Fin q → ℝ) (lifted_tail_succ_eq ht).symm)
              (Fin.snoc z last))) =
      cast
          (congrArg
            (fun q ↦ Fin q → ℝ)
            (lifted_fourier_stage_dim_tail_succ R ht).1.symm)
          (Fin.snoc (Fin.append x z) last) := by
    let hEqTail :=
      lifted_fourier_stage_dim_eq_tail R t (Nat.le_of_lt ht)
    let htail : k - t = (k - (t + 1)) + 1 :=
      lifted_tail_succ_eq ht
    let hsum : n + (k - t) = (n + (k - (t + 1))) + 1 := by
      simp [htail, Nat.add_assoc]
    let hDim := (lifted_fourier_stage_dim_tail_succ R ht).1
    have hDimEq : hDim = hEqTail.trans hsum := by
      -- The two public dimension equalities describe the same arithmetic normalization.
      apply Subsingleton.elim
    -- Normalize both casts to `Fin.cast` composition and then use `Fin.append_snoc`.
    calc
      cast
          (congrArg
            (fun q ↦ Fin q → ℝ)
            hEqTail.symm)
          (Fin.append x
            (cast
              (congrArg (fun q ↦ Fin q → ℝ) htail.symm)
              (Fin.snoc z last)))
          = (Fin.append x
              (cast
                (congrArg (fun q ↦ Fin q → ℝ) htail.symm)
                (Fin.snoc z last))) ∘ Fin.cast hEqTail := by
                rw [cast_fin_fn_eq_comp (h := hEqTail.symm)]
      _ = (Fin.append x (Fin.snoc z last) ∘ Fin.cast (by rw [htail])) ∘ Fin.cast hEqTail := by
            simp [cast_fin_fn_eq_comp, htail, Fin.append_cast_right]
      _ = Fin.snoc (Fin.append x z) last ∘ Fin.cast (hEqTail.trans hsum) := by
            ext i
            simp [Function.comp, Fin.append_snoc, Fin.cast_cast]
      _ = Fin.snoc (Fin.append x z) last ∘ Fin.cast hDim := by
            rw [hDimEq]
      _ = cast
            (congrArg
              (fun q ↦ Fin q → ℝ)
              hDim.symm)
            (Fin.snoc (Fin.append x z) last) := by
            symm
            rw [cast_fin_fn_eq_comp (h := hDim.symm)]
  constructor
  · intro h
    -- Rewrite the casted witness into the `Fin.snoc` form expected by one elimination step.
    rw [hvec] at h
    exact h
  · intro h
    -- Undo the same cast normalization when rebuilding the stage-`t` witness.
    rw [hvec]
    exact h

/-- The type `Fin (k - k)` is empty. -/
private lemma fin_sub_self_false
    {k : ℕ} (i : Fin (k - k)) : False := by
  -- The defining inequality for `i` simplifies to a contradiction.
  simpa using i.2

/-- After eliminating `t` coefficient coordinates from the lifted cone
system, the remaining feasibility problem keeps the visible vector `x` fixed in the first `n`
coordinates and remembers only the surviving coefficient coordinates. -/
private lemma matrix_cone_iff_exists_stage_feasible
    {n k t : ℕ}
    (R : Matrix (Fin n) (Fin k) ℝ)
    (x : Fin n → ℝ)
    (ht : t ≤ k) :
    x ∈ matrix_cone R ↔
      ∃ z : Fin (k - t) → ℝ,
        fourier_stage_matrix (liftedConeMatrix R) t *ᵥ
            cast
              (congrArg
                (fun q ↦ Fin q → ℝ)
                (lifted_fourier_stage_dim_eq_tail R t ht).symm)
              (Fin.append x z) ≤
          fourier_stage_rhs (liftedConeMatrix R) 0 t := by
  induction t generalizing x with
  | zero =>
      -- Stage `0` is exactly the original lifted feasibility formulation of cone membership.
      exact mem_matrix_cone_iff_exists_lifted_feasible (R := R) (x := x)
  | succ t ih =>
      have htlt : t < k := Nat.lt_of_succ_le ht
      have htle : t ≤ k := Nat.le_of_lt htlt
      constructor
      · intro hx
        rcases (ih x htle).mp hx with ⟨w, hw⟩
        let w' : Fin ((k - (t + 1)) + 1) → ℝ :=
          cast (congrArg (fun q ↦ Fin q → ℝ) (lifted_tail_succ_eq htlt)) w
        let z : Fin (k - (t + 1)) → ℝ := fun i ↦ w' i.castSucc
        let last : ℝ := w' (Fin.last (k - (t + 1)))
        have hsnoc : Fin.snoc z last = w' := by
          -- Decompose the casted stage-`t` tail witness into its tail and last coordinate.
          exact Fin.snoc_init_self (α := fun _ ↦ ℝ) w'
        have hw_tail :
            cast
              (congrArg (fun q ↦ Fin q → ℝ) (lifted_tail_succ_eq htlt).symm)
              (Fin.snoc z last) = w := by
          -- Casting the reconstructed `Fin.snoc` tuple back recovers the original witness `w`.
          simpa [w'] using congrArg
            (cast (congrArg (fun q ↦ Fin q → ℝ) (lifted_tail_succ_eq htlt).symm))
            hsnoc
        have hw_cast :
            fourier_stage_matrix (liftedConeMatrix R) t *ᵥ
                cast
                  (congrArg
                    (fun q ↦ Fin q → ℝ)
                    (lifted_fourier_stage_dim_eq_tail R t htle).symm)
                  (Fin.append x
                    (cast
                      (congrArg (fun q ↦ Fin q → ℝ) (lifted_tail_succ_eq htlt).symm)
                      (Fin.snoc z last))) ≤
              fourier_stage_rhs (liftedConeMatrix R) 0 t := by
          -- Rewrite the old witness `w` into the casted `Fin.snoc` form needed for the step lemma.
          simpa [hw_tail] using hw
        have hw_snoc :
            fourier_stage_matrix (liftedConeMatrix R) t *ᵥ
                cast
                  (congrArg
                    (fun q ↦ Fin q → ℝ)
                    (lifted_fourier_stage_dim_tail_succ R htlt).1.symm)
                  (Fin.snoc (Fin.append x z) last) ≤
              fourier_stage_rhs (liftedConeMatrix R) 0 t := by
          -- The adapter removes the remaining cast mismatch between `Fin.append` and `Fin.snoc`.
          exact (append_snoc_stage_feasibility_iff (R := R) (ht := htlt) x z last).mp hw_cast
        have hnext :
            fourier_stage_matrix (liftedConeMatrix R) (t + 1) *ᵥ
                cast
                  (congrArg
                    (fun q ↦ Fin q → ℝ)
                    (lifted_fourier_stage_dim_tail_succ R htlt).2.symm)
                  (Fin.append x z) ≤
              fourier_stage_rhs (liftedConeMatrix R) 0 (t + 1) := by
          -- One Fourier-Motzkin elimination step removes the last surviving coefficient coordinate.
          exact
            (lifted_fourier_stage_succ_iff_exists_last
              (R := R) htlt (Fin.append x z)).2 ⟨last, hw_snoc⟩
        refine ⟨z, ?_⟩
        simpa using hnext
      · rintro ⟨z, hz⟩
        have hz' :
            fourier_stage_matrix (liftedConeMatrix R) (t + 1) *ᵥ
                cast
                  (congrArg
                    (fun q ↦ Fin q → ℝ)
                    (lifted_fourier_stage_dim_tail_succ R htlt).2.symm)
                  (Fin.append x z) ≤
              fourier_stage_rhs (liftedConeMatrix R) 0 (t + 1) := by
          -- Reexpress the successor-stage feasibility proposition in the public step-lemma shape.
          simpa using hz
        rcases (lifted_fourier_stage_succ_iff_exists_last
          (R := R) htlt (Fin.append x z)).1 hz' with ⟨last, hlast⟩
        have hw_cast :
            fourier_stage_matrix (liftedConeMatrix R) t *ᵥ
                cast
                  (congrArg
                    (fun q ↦ Fin q → ℝ)
                    (lifted_fourier_stage_dim_eq_tail R t htle).symm)
                  (Fin.append x
                    (cast
                      (congrArg (fun q ↦ Fin q → ℝ) (lifted_tail_succ_eq htlt).symm)
                      (Fin.snoc z last))) ≤
              fourier_stage_rhs (liftedConeMatrix R) 0 t := by
          -- Undo the adapter to recover the stage-`t` witness in the theorem statement.
          exact (append_snoc_stage_feasibility_iff (R := R) (ht := htlt) x z last).mpr hlast
        refine (ih x htle).mpr ?_
        refine ⟨
          cast
            (congrArg (fun q ↦ Fin q → ℝ) (lifted_tail_succ_eq htlt).symm)
            (Fin.snoc z last),
          ?_⟩
        simpa using hw_cast

/-- After all coefficient coordinates are eliminated, cone membership is
exactly feasibility of the terminal lifted Fourier stage. -/
lemma matrix_cone_iff_terminal_lifted_feasible
    {n k : ℕ}
    (R : Matrix (Fin n) (Fin k) ℝ)
    (x : Fin n → ℝ) :
    x ∈ matrix_cone R ↔
      fourier_stage_matrix (liftedConeMatrix R) k *ᵥ
          cast
            (congrArg
              (fun q ↦ Fin q → ℝ)
              (lifted_fourier_stage_dim_terminal R).symm)
            x ≤
        fourier_stage_rhs (liftedConeMatrix R) 0 k := by
  constructor
  · intro hx
    rcases (matrix_cone_iff_exists_stage_feasible (R := R) (x := x) (t := k) le_rfl).mp hx with
      ⟨z, hz⟩
    let hEqTail := lifted_fourier_stage_dim_eq_tail R k le_rfl
    let hZero : n + (k - k) = n := by
      simp
    let hTerminal := lifted_fourier_stage_dim_terminal R
    have happend : Fin.append x z = x ∘ Fin.cast hZero := by
      -- The terminal coefficient block is indexed by `Fin (k - k)`, so it has no coordinates.
      ext i
      cases i using Fin.addCases with
      | left i =>
          have hi : Fin.cast hZero (Fin.castAdd (k - k) i) = i := by
            ext
            simp
          simpa [Function.comp, hi]
      | right i =>
          exfalso
          exact fin_sub_self_false i
    have hTerminalEq : hTerminal = hEqTail.trans hZero := by
      -- The terminal-stage dimension equality is the stage-tail equality with `k - k = 0`.
      apply Subsingleton.elim
    have hcast :
        cast
          (congrArg
            (fun q ↦ Fin q → ℝ)
            hEqTail.symm)
          (Fin.append x z) =
        cast
          (congrArg
            (fun q ↦ Fin q → ℝ)
            hTerminal.symm)
          x := by
      -- Rewrite the unique terminal witness away and identify the two public dimension casts.
      calc
        cast
          (congrArg
            (fun q ↦ Fin q → ℝ)
            hEqTail.symm)
          (Fin.append x z)
            = Fin.append x z ∘ Fin.cast hEqTail := by
                rw [cast_fin_fn_eq_comp (h := hEqTail.symm)]
        _ = (x ∘ Fin.cast hZero) ∘ Fin.cast hEqTail := by
              rw [happend]
        _ = x ∘ Fin.cast (hEqTail.trans hZero) := by
              ext i
              simp [Function.comp, Fin.cast_cast]
        _ = x ∘ Fin.cast hTerminal := by
              rw [hTerminalEq]
        _ = cast
              (congrArg
                (fun q ↦ Fin q → ℝ)
                hTerminal.symm)
              x := by
              symm
              rw [cast_fin_fn_eq_comp (h := hTerminal.symm)]
    rw [hcast] at hz
    exact hz
  · intro hx
    refine (matrix_cone_iff_exists_stage_feasible (R := R) (x := x) (t := k) le_rfl).mpr ?_
    let z0 : Fin (k - k) → ℝ := fun i ↦ False.elim (fin_sub_self_false i)
    refine ⟨z0, ?_⟩
    let hEqTail := lifted_fourier_stage_dim_eq_tail R k le_rfl
    let hZero : n + (k - k) = n := by
      simp
    let hTerminal := lifted_fourier_stage_dim_terminal R
    have happend : Fin.append x z0 = x ∘ Fin.cast hZero := by
      -- Use the unique `Fin 0` witness in the reverse direction as well.
      ext i
      cases i using Fin.addCases with
      | left i =>
          have hi : Fin.cast hZero (Fin.castAdd (k - k) i) = i := by
            ext
            simp
          simpa [Function.comp, hi]
      | right i =>
          exfalso
          exact fin_sub_self_false i
    have hTerminalEq : hTerminal = hEqTail.trans hZero := by
      apply Subsingleton.elim
    have hcast :
        cast
          (congrArg
            (fun q ↦ Fin q → ℝ)
            hEqTail.symm)
          (Fin.append x z0) =
        cast
          (congrArg
            (fun q ↦ Fin q → ℝ)
            hTerminal.symm)
          x := by
      -- The same terminal cast normalization works for the canonical empty witness.
      calc
        cast
          (congrArg
            (fun q ↦ Fin q → ℝ)
            hEqTail.symm)
          (Fin.append x z0)
            = Fin.append x z0 ∘ Fin.cast hEqTail := by
                rw [cast_fin_fn_eq_comp (h := hEqTail.symm)]
        _ = (x ∘ Fin.cast hZero) ∘ Fin.cast hEqTail := by
              rw [happend]
        _ = x ∘ Fin.cast (hEqTail.trans hZero) := by
              ext i
              simp [Function.comp, Fin.cast_cast]
        _ = x ∘ Fin.cast hTerminal := by
              rw [hTerminalEq]
        _ = cast
              (congrArg
                (fun q ↦ Fin q → ℝ)
                hTerminal.symm)
              x := by
              symm
              rw [cast_fin_fn_eq_comp (h := hTerminal.symm)]
    rwa [hcast]

/-- The basis vector on a visible coordinate is its visible basis vector with a zero coefficient tail. -/
private lemma single_castAdd_eq_append_single_zero
    {n k : ℕ} (j : Fin n) :
    (Pi.single (Fin.castAdd k j) (1 : ℝ) : Fin (n + k) → ℝ) =
      Fin.append (Pi.single j 1) 0 := by
  -- Split the ambient coordinates into the visible block and the coefficient block.
  ext l
  cases l using Fin.addCases with
  | left l =>
      by_cases hl : l = j
      · subst hl
        simp
      · simp [hl]
  | right l =>
      have hneq : Fin.castAdd k j ≠ Fin.natAdd n l := by
        intro hEq
        have hval : (j : ℕ) = n + (l : ℕ) := by
          simpa using congrArg Fin.val hEq
        omega
      simp [hneq]

/-- The basis vector on a coefficient coordinate is a zero visible block followed by its
coefficient basis vector. -/
private lemma single_natAdd_eq_append_zero_single
    {n k : ℕ} (j : Fin k) :
    (Pi.single (Fin.natAdd n j) (1 : ℝ) : Fin (n + k) → ℝ) =
      Fin.append 0 (Pi.single j 1) := by
  -- Split the ambient coordinates into the visible block and the coefficient block.
  ext l
  cases l using Fin.addCases with
  | left l =>
      have hneq : Fin.natAdd n j ≠ Fin.castAdd k l := by
        intro hEq
        have hval : n + (j : ℕ) = (l : ℕ) := by
          simpa using congrArg Fin.val hEq
        omega
      simp [hneq]
  | right l =>
      by_cases hl : l = j
      · subst hl
        simp
      · simp [hl]

/-- If the generator matrix is a rational cast, every entry of its lifted cone matrix is
a rational cast. The visible and nonnegativity blocks use only zero and signed unit entries. -/
lemma lifted_cone_matrix_entries_are_rational
    {n k : ℕ}
    (R : Matrix (Fin n) (Fin k) ℚ) :
    ∀ i : Fin (n + (n + k)), ∀ j : Fin (n + k),
      ∃ q : ℚ, liftedConeMatrix (R.map (Rat.castHom ℝ)) i j = (q : ℝ) := by
  intro i j
  cases j using Fin.addCases with
  | left jx =>
      cases i using Fin.addCases with
      | left ix =>
          -- Read an `x`-column through the first lifted block by testing against the
          -- corresponding standard basis vector in the visible coordinates.
          by_cases hix : ix = jx
          · refine ⟨1, ?_⟩
            have hvec := single_castAdd_eq_append_single_zero (k := k) jx
            have hentry :
                liftedConeMatrix (R.map (Rat.castHom ℝ)) (Fin.castAdd (n + k) ix)
                    (Fin.castAdd k jx) =
                  (liftedConeMatrix (R.map (Rat.castHom ℝ)) *ᵥ
                      Fin.append (Pi.single jx 1) 0) (Fin.castAdd (n + k) ix) := by
              simpa [Matrix.col, hvec] using
                (congrFun
                  (Matrix.mulVec_single_one
                    (liftedConeMatrix (R.map (Rat.castHom ℝ)))
                    (Fin.castAdd k jx))
                  (Fin.castAdd (n + k) ix)).symm
            rw [hentry, liftedConeMatrix_first_block]
            simp [hix]
          · refine ⟨0, ?_⟩
            have hvec := single_castAdd_eq_append_single_zero (k := k) jx
            have hentry :
                liftedConeMatrix (R.map (Rat.castHom ℝ)) (Fin.castAdd (n + k) ix)
                    (Fin.castAdd k jx) =
                  (liftedConeMatrix (R.map (Rat.castHom ℝ)) *ᵥ
                      Fin.append (Pi.single jx 1) 0) (Fin.castAdd (n + k) ix) := by
              simpa [Matrix.col, hvec] using
                (congrFun
                  (Matrix.mulVec_single_one
                    (liftedConeMatrix (R.map (Rat.castHom ℝ)))
                    (Fin.castAdd k jx))
                  (Fin.castAdd (n + k) ix)).symm
            rw [hentry, liftedConeMatrix_first_block]
            simp [hix]
      | right irest =>
          cases irest using Fin.addCases with
          | left ix =>
              -- The second lifted block contributes the negated visible standard basis row.
              by_cases hix : ix = jx
              · refine ⟨-1, ?_⟩
                have hvec := single_castAdd_eq_append_single_zero (k := k) jx
                have hentry :
                    liftedConeMatrix (R.map (Rat.castHom ℝ))
                        (Fin.natAdd n (Fin.castAdd k ix))
                        (Fin.castAdd k jx) =
                      (liftedConeMatrix (R.map (Rat.castHom ℝ)) *ᵥ
                          Fin.append (Pi.single jx 1) 0) (Fin.natAdd n (Fin.castAdd k ix)) := by
                  simpa [Matrix.col, hvec] using
                    (congrFun
                      (Matrix.mulVec_single_one
                        (liftedConeMatrix (R.map (Rat.castHom ℝ)))
                        (Fin.castAdd k jx))
                      (Fin.natAdd n (Fin.castAdd k ix))).symm
                rw [hentry, liftedConeMatrix_second_block]
                simp [hix]
              · refine ⟨0, ?_⟩
                have hvec := single_castAdd_eq_append_single_zero (k := k) jx
                have hentry :
                    liftedConeMatrix (R.map (Rat.castHom ℝ))
                        (Fin.natAdd n (Fin.castAdd k ix))
                        (Fin.castAdd k jx) =
                      (liftedConeMatrix (R.map (Rat.castHom ℝ)) *ᵥ
                          Fin.append (Pi.single jx 1) 0) (Fin.natAdd n (Fin.castAdd k ix)) := by
                  simpa [Matrix.col, hvec] using
                    (congrFun
                      (Matrix.mulVec_single_one
                        (liftedConeMatrix (R.map (Rat.castHom ℝ)))
                        (Fin.castAdd k jx))
                      (Fin.natAdd n (Fin.castAdd k ix))).symm
                rw [hentry, liftedConeMatrix_second_block]
                simp [hix]
          | right ik =>
              -- The trailing nonnegativity block has zero coefficients on the visible columns.
              refine ⟨0, ?_⟩
              have hvec := single_castAdd_eq_append_single_zero (k := k) jx
              have hentry :
                  liftedConeMatrix (R.map (Rat.castHom ℝ))
                      (Fin.natAdd n (Fin.natAdd n ik))
                      (Fin.castAdd k jx) =
                    (liftedConeMatrix (R.map (Rat.castHom ℝ)) *ᵥ
                        Fin.append (Pi.single jx 1) 0) (Fin.natAdd n (Fin.natAdd n ik)) := by
                simpa [Matrix.col, hvec] using
                  (congrFun
                    (Matrix.mulVec_single_one
                      (liftedConeMatrix (R.map (Rat.castHom ℝ)))
                      (Fin.castAdd k jx))
                    (Fin.natAdd n (Fin.natAdd n ik))).symm
              rw [hentry, liftedConeMatrix_third_block]
              simp
  | right jμ =>
      cases i using Fin.addCases with
      | left ix =>
          -- A coefficient-column in the first block is the negated corresponding column of `R`.
          refine ⟨-R ix jμ, ?_⟩
          have hvec := single_natAdd_eq_append_zero_single (n := n) jμ
          have hentry :
              liftedConeMatrix (R.map (Rat.castHom ℝ)) (Fin.castAdd (n + k) ix)
                  (Fin.natAdd n jμ) =
                (liftedConeMatrix (R.map (Rat.castHom ℝ)) *ᵥ
                    Fin.append 0 (Pi.single jμ 1)) (Fin.castAdd (n + k) ix) := by
            simpa [Matrix.col, hvec] using
              (congrFun
                (Matrix.mulVec_single_one
                  (liftedConeMatrix (R.map (Rat.castHom ℝ)))
                  (Fin.natAdd n jμ))
                (Fin.castAdd (n + k) ix)).symm
          rw [hentry, liftedConeMatrix_first_block]
          simp
      | right irest =>
          cases irest using Fin.addCases with
          | left ix =>
              -- A coefficient-column in the second block is the corresponding column of `R`.
              refine ⟨R ix jμ, ?_⟩
              have hvec := single_natAdd_eq_append_zero_single (n := n) jμ
              have hentry :
                  liftedConeMatrix (R.map (Rat.castHom ℝ))
                      (Fin.natAdd n (Fin.castAdd k ix))
                      (Fin.natAdd n jμ) =
                    (liftedConeMatrix (R.map (Rat.castHom ℝ)) *ᵥ
                        Fin.append 0 (Pi.single jμ 1)) (Fin.natAdd n (Fin.castAdd k ix)) := by
                simpa [Matrix.col, hvec] using
                  (congrFun
                    (Matrix.mulVec_single_one
                      (liftedConeMatrix (R.map (Rat.castHom ℝ)))
                      (Fin.natAdd n jμ))
                    (Fin.natAdd n (Fin.castAdd k ix))).symm
              rw [hentry, liftedConeMatrix_second_block]
              simp
          | right ik =>
              -- In the trailing block the coefficient columns form `-I_k`.
              by_cases hik : ik = jμ
              · refine ⟨-1, ?_⟩
                have hvec := single_natAdd_eq_append_zero_single (n := n) jμ
                have hentry :
                    liftedConeMatrix (R.map (Rat.castHom ℝ))
                        (Fin.natAdd n (Fin.natAdd n ik))
                        (Fin.natAdd n jμ) =
                      (liftedConeMatrix (R.map (Rat.castHom ℝ)) *ᵥ
                          Fin.append 0 (Pi.single jμ 1)) (Fin.natAdd n (Fin.natAdd n ik)) := by
                  simpa [Matrix.col, hvec] using
                    (congrFun
                      (Matrix.mulVec_single_one
                        (liftedConeMatrix (R.map (Rat.castHom ℝ)))
                        (Fin.natAdd n jμ))
                      (Fin.natAdd n (Fin.natAdd n ik))).symm
                rw [hentry, liftedConeMatrix_third_block]
                simp [hik]
              · refine ⟨0, ?_⟩
                have hvec := single_natAdd_eq_append_zero_single (n := n) jμ
                have hentry :
                    liftedConeMatrix (R.map (Rat.castHom ℝ))
                        (Fin.natAdd n (Fin.natAdd n ik))
                        (Fin.natAdd n jμ) =
                      (liftedConeMatrix (R.map (Rat.castHom ℝ)) *ᵥ
                          Fin.append 0 (Pi.single jμ 1)) (Fin.natAdd n (Fin.natAdd n ik)) := by
                  simpa [Matrix.col, hvec] using
                    (congrFun
                      (Matrix.mulVec_single_one
                        (liftedConeMatrix (R.map (Rat.castHom ℝ)))
                        (Fin.natAdd n jμ))
                      (Fin.natAdd n (Fin.natAdd n ik))).symm
                rw [hentry, liftedConeMatrix_third_block]
                simp [hik]
