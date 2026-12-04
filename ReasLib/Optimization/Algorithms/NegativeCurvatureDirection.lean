module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
public import ReasLib.Analysis.Calculus.Gradient.Hessian.Curvature
import ReasLib.LinearAlgebra.Matrix.DiagonalPullback
public import ReasLib.LinearAlgebra.Matrix.ModifiedCholesky
public import ReasLib.LinearAlgebra.Matrix.UnitLowerTriangular
public import ReasLib.Optimization.Algorithms.NegativeCurvaturePivot
public import ReasLib.Optimization.LineSearch.Step

/-!
# The negative-curvature direction method

A modified Cholesky factorization supplies a linear-system direction when the
gradient norm exceeds the tolerance. For a small gradient, a negative pivot
score yields a direction from a transposed triangular solve. The sign is
chosen so that the direction has nonpositive pairing with the gradient.
The file proves that a negative pivot score gives negative Hessian curvature.

The finite run records decrease up to termination by a small-gradient pivot
test or a step that fails to decrease the objective. The infinite
zero-tolerance formulation also admits a uniform descent condition.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming* (2006), Chapter 3
-/

@[expose] public section

noncomputable section

/-- The ambient Euclidean space `ℝ^n` for the negative-curvature direction method. -/
abbrev NegativeCurvaturePoint (n : ℕ) := EuclideanSpace ℝ (Fin n)

section

open Matrix
open scoped BigOperators

variable {n : ℕ}

/-- If the coordinates strictly above `j` vanish, the `j`-th row of the transposed
unit lower triangular factor returns the `j`-th coordinate. -/
private lemma transpose_row_eq_current_entry_of_zero_tail
    (Lk : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n)
    (dk : NegativeCurvaturePoint n)
    (hLk_unitLower : Lk.IsUnitLowerTriangular)
    (hAbove : ∀ r : Fin n, j < r → dk.ofLp r = 0) :
    (Lk.transpose.mulVec dk.ofLp) j = dk.ofLp j := by
  -- Lower triangularity and the zero tail eliminate the off-diagonal terms.
  have hsum : ∑ r : Fin n, Lk.transpose j r * dk.ofLp r = dk.ofLp j := by
    calc
      ∑ r : Fin n, Lk.transpose j r * dk.ofLp r = Lk.transpose j j * dk.ofLp j := by
        refine Finset.sum_eq_single j ?_ ?_
        · intro r _ hr
          by_cases hrj : r < j
          · rw [show Lk.transpose j r = 0 by
                  simpa using hLk_unitLower.apply_eq_zero hrj]
            simp
          · have hjr : j < r := lt_of_le_of_ne (le_of_not_gt hrj) (by simpa using hr.symm)
            rw [hAbove r hjr]
            simp
        · simp
      _ = dk.ofLp j := by
        simp [hLk_unitLower.apply_diag]
  simpa [Matrix.mulVec, dotProduct] using hsum

/-- In the transposed unit lower triangular solve `Lkᵀ dk = e_t`, the `j`-th coordinate
agrees with the pivot basis vector at `j` when all higher coordinates vanish. -/
private lemma transpose_solve_entry_eq_unitVector_entry
    (Lk : Matrix (Fin n) (Fin n) ℝ)
    (t j : Fin n)
    (dk : NegativeCurvaturePoint n)
    (solve_eq : Lk.transpose.mulVec dk.ofLp = Pi.single t (1 : ℝ))
    (hLk_unitLower : Lk.IsUnitLowerTriangular)
    (hAbove : ∀ r : Fin n, j < r → dk.ofLp r = 0) :
    dk.ofLp j = (Pi.single t (1 : ℝ) : Fin n → ℝ) j := by
  -- Collapse the `j`-th row of the solve equation to the diagonal term `dk.ofLp j`.
  have hrow :
      (Lk.transpose.mulVec dk.ofLp) j = dk.ofLp j :=
    transpose_row_eq_current_entry_of_zero_tail (Lk := Lk) (j := j) (dk := dk)
      hLk_unitLower hAbove
  -- Then read the coordinate directly from the right-hand side `e_t`.
  have hsolve :
      (Lk.transpose.mulVec dk.ofLp) j = (Pi.single t (1 : ℝ) : Fin n → ℝ) j :=
    congrFun solve_eq j
  exact hrow.symm.trans hsolve

/-- Back substitution in the transposed unit lower triangular solve `Lkᵀ dk = e_t`
forces all coordinates strictly above the pivot `t` to vanish. -/
private lemma reverse_back_substitution_zero_above_pivot
    (Lk : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n)
    (dk : NegativeCurvaturePoint n)
    (solve_eq : Lk.transpose.mulVec dk.ofLp = Pi.single t (1 : ℝ))
    (hLk_unitLower : Lk.IsUnitLowerTriangular) :
    ∀ j : Fin n, t < j → dk.ofLp j = 0 := by
  -- Reverse induction on `Fin.rev` turns “indices above `j`” into the ordinary strong-induction
  -- hypotheses on smaller reversed indices.
  intro j htj
  let motive : Fin n → Prop := fun i ↦ t < i.rev → dk.ofLp i.rev = 0
  have hrev : motive j.rev := by
    refine Fin.strong_induction_on (motive := motive) (i := j.rev) ?_
    intro i ih hti
    have hAbove : ∀ r : Fin n, i.rev < r → dk.ofLp r = 0 := by
      intro r hir
      have hrrev : r.rev < i := by
        simpa using (Fin.rev_lt_rev.mpr hir)
      have htr : t < r := lt_trans hti hir
      simpa using ih r.rev hrrev (by simpa using htr)
    have hentry :
        dk.ofLp i.rev = (Pi.single t (1 : ℝ) : Fin n → ℝ) i.rev :=
      transpose_solve_entry_eq_unitVector_entry (Lk := Lk) (t := t) (j := i.rev) (dk := dk)
        solve_eq hLk_unitLower hAbove
    have hne : i.rev ≠ t := by
      intro h
      subst h
      exact lt_irrefl _ hti
    simpa [hne] using hentry
  have hzero : dk.ofLp j.rev.rev = 0 := hrev (by simpa using htj)
  simpa using hzero

/-- Solving `Lkᵀ dk = e_t` with `Lk` unit lower triangular gives a pivot coordinate
equal to one and zero coordinates strictly above the pivot. -/
theorem pivot_normal_form_of_transpose_solve
    (Lk : Matrix (Fin n) (Fin n) ℝ)
    (t : Fin n)
    (dk : NegativeCurvaturePoint n)
    (solve_eq : Lk.transpose.mulVec dk.ofLp = Pi.single t (1 : ℝ))
    (hLk_unitLower : Lk.IsUnitLowerTriangular) :
    dk.ofLp t = 1 ∧ ∀ j : Fin n, t < j → dk.ofLp j = 0 := by
  -- First record the reverse back-substitution invariant above the pivot.
  have hzeroAbove :
      ∀ j : Fin n, t < j → dk.ofLp j = 0 :=
    reverse_back_substitution_zero_above_pivot (Lk := Lk) (t := t) (dk := dk)
      solve_eq hLk_unitLower
  -- Then the pivot row has no tail terms left, so it reads off the unit-vector value `1`.
  have hpivot :
      dk.ofLp t = (Pi.single t (1 : ℝ) : Fin n → ℝ) t :=
    transpose_solve_entry_eq_unitVector_entry (Lk := Lk) (t := t) (j := t) (dk := dk)
      solve_eq hLk_unitLower hzeroAbove
  constructor
  · simpa using hpivot
  · exact hzeroAbove

/-- Along a solution of `Lkᵀ dk = e_t`, the LDLᵀ quadratic form equals the selected
diagonal entry `dDiag t`. -/
private lemma factorized_quadratic_eq_selected_diagonal
    (Lk : Matrix (Fin n) (Fin n) ℝ)
    (dDiag : Fin n → ℝ)
    (t : Fin n)
    (dk : NegativeCurvaturePoint n)
    (solve_eq : Lk.transpose.mulVec dk.ofLp = Pi.single t (1 : ℝ)) :
    dotProduct dk.ofLp ((Lk * Matrix.diagonal dDiag * Lk.transpose).mulVec dk.ofLp) = dDiag t := by
  have hpullback :
      dotProduct dk.ofLp ((Lk * Matrix.diagonal dDiag * Lk.transpose).mulVec dk.ofLp) =
        ∑ i, dDiag i * (Lk.transpose.mulVec dk.ofLp) i * (Lk.transpose.mulVec dk.ofLp) i := by
    simpa only [Matrix.transpose_transpose] using
      Matrix.dotProduct_mulVec_diagonal_pullback Lk.transpose dDiag dk.ofLp dk.ofLp
  rw [hpullback, solve_eq, Finset.sum_eq_single t]
  · simp
  · intro i _ hit
    simp [hit]
  · simp

/-- For a nonnegative diagonal correction, the quadratic contribution is at least
`eDiag t` when coordinate `t` of the direction is one. -/
private lemma diagonal_correction_ge_selected_entry
    {eDiag : Fin n → ℝ}
    (t : Fin n)
    (dk : NegativeCurvaturePoint n)
    (hCorrection_nonneg : ∀ i : Fin n, 0 ≤ eDiag i)
    (hdk_t : dk.ofLp t = 1) :
    eDiag t ≤ dotProduct dk.ofLp ((Matrix.diagonal eDiag).mulVec dk.ofLp) := by
  have hnonneg_term : ∀ i : Fin n, 0 ≤ dk.ofLp i * ((Matrix.diagonal eDiag).mulVec dk.ofLp) i := by
    intro i
    -- Each diagonal term is `eDiag i * dk.ofLp i^2`, so it is nonnegative.
    rw [Matrix.mulVec_diagonal]
    rw [mul_left_comm, ← pow_two]
    exact mul_nonneg (hCorrection_nonneg i) (sq_nonneg _)
  have hpivot_le :
      dk.ofLp t * ((Matrix.diagonal eDiag).mulVec dk.ofLp) t ≤
        dotProduct dk.ofLp ((Matrix.diagonal eDiag).mulVec dk.ofLp) := by
    simpa [dotProduct] using
      (Finset.single_le_sum
        (fun i hi => hnonneg_term i)
        (show t ∈ (Finset.univ : Finset (Fin n)) by simp))
  have hpivot_eq :
      eDiag t = dk.ofLp t * ((Matrix.diagonal eDiag).mulVec dk.ofLp) t := by
    simp [Matrix.mulVec_diagonal, hdk_t]
  rw [hpivot_eq]
  exact hpivot_le

variable {f : NegativeCurvaturePoint n → ℝ} {x : NegativeCurvaturePoint n}
  {Gk Lk : Matrix (Fin n) (Fin n) ℝ} {dDiag eDiag : Fin n → ℝ}

/-- Let `Gk` represent the derivative of the gradient of `f` at `x`. If `Gk` plus
a nonnegative diagonal correction has an LDLᵀ factorization with unit lower triangular
factor `Lk`, then a solution of `Lkᵀ dk = e_t` at a strictly negative pivot score
is a negative curvature direction at `x`. -/
theorem isNegativeCurvatureDirectionAt_of_pivotSolve
    (t : Fin n)
    (negative : negativeCurvaturePivotScores dDiag eDiag t < 0)
    (dk : NegativeCurvaturePoint n)
    (solve_eq : Lk.transpose.mulVec dk.ofLp = Pi.single t (1 : ℝ))
    (hHessian : HasFDerivAt (gradient f)
      ((Matrix.toEuclideanCLM :
        Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
          NegativeCurvaturePoint n →L[ℝ] NegativeCurvaturePoint n) Gk) x)
    (hLk_unitLower : Lk.IsUnitLowerTriangular)
    (hCorrection_nonneg : ∀ i : Fin n, 0 ≤ eDiag i)
    (hFactorization : Gk + Matrix.diagonal eDiag = Lk * Matrix.diagonal dDiag * Lk.transpose) :
    IsNegativeCurvatureDirectionAt f x dk := by
  rw [isNegativeCurvatureDirectionAt_iff]
  -- Convert the Hessian quadratic form to the matrix quadratic form `dkᵀ Gk dk`.
  have hquadratic_matrix :
      hessianQuadraticAt f x dk = dotProduct dk.ofLp (Gk.mulVec dk.ofLp) := by
    rw [hessianQuadraticAt, hessianAt, hHessian.fderiv]
    exact Matrix.inner_toEuclideanCLM Gk dk dk
  -- Recover the pivot normal form of the solve direction from the triangular system.
  obtain ⟨hdk_t, _hzeroAbove⟩ :=
    pivot_normal_form_of_transpose_solve (Lk := Lk) (t := t) (dk := dk)
      solve_eq hLk_unitLower
  have hfactorized_term :
      dotProduct dk.ofLp ((Lk * Matrix.diagonal dDiag * Lk.transpose).mulVec dk.ofLp) = dDiag t :=
    factorized_quadratic_eq_selected_diagonal (Lk := Lk) (dDiag := dDiag) (t := t) (dk := dk)
      solve_eq
  have hcorrection_term :
      eDiag t ≤ dotProduct dk.ofLp ((Matrix.diagonal eDiag).mulVec dk.ofLp) :=
    diagonal_correction_ge_selected_entry (eDiag := eDiag) (t := t) (dk := dk)
      hCorrection_nonneg hdk_t
  -- Compare the Hessian quadratic form with the factorized matrix and the nonnegative correction.
  have hfactorization_dot :
      dotProduct dk.ofLp (Gk.mulVec dk.ofLp) +
        dotProduct dk.ofLp ((Matrix.diagonal eDiag).mulVec dk.ofLp) = dDiag t := by
    calc
      _ = dotProduct dk.ofLp ((Gk + Matrix.diagonal eDiag).mulVec dk.ofLp) := by
        rw [Matrix.add_mulVec, dotProduct_add]
      _ = dDiag t := by rw [hFactorization, hfactorized_term]
  have hnegative_score : dDiag t - eDiag t < 0 := by
    simpa using negative
  have hmatrix_neg :
      dotProduct dk.ofLp (Gk.mulVec dk.ofLp) < 0 := by
    have hupper :
        dotProduct dk.ofLp (Gk.mulVec dk.ofLp) ≤ dDiag t - eDiag t := by
      linarith
    exact lt_of_le_of_lt hupper hnegative_score
  rw [hquadratic_matrix]
  exact hmatrix_neg

end

section

variable {n : ℕ}

/-- The sign correction reverses a candidate negative-curvature direction when
`⟪g, d⟫_ℝ > 0`, so the corrected direction is not positively aligned with the gradient. -/
def negativeCurvatureSignCorrection (g d : NegativeCurvaturePoint n) : NegativeCurvaturePoint n :=
  if 0 < dotProduct g.ofLp d.ofLp then -d else d

/-- If `⟪g, d⟫_ℝ ≤ 0`, then the sign correction leaves the candidate direction unchanged. -/
theorem negativeCurvatureSignCorrection_eq_self_of_inner_nonpos
    {g d : NegativeCurvaturePoint n} (hgd : dotProduct g.ofLp d.ofLp ≤ 0) :
    negativeCurvatureSignCorrection g d = d := by
  simp [negativeCurvatureSignCorrection, not_lt.mpr hgd]

/-- If `⟪g, d⟫_ℝ > 0`, then the sign correction flips the candidate direction. -/
theorem negativeCurvatureSignCorrection_eq_neg_of_inner_pos
    {g d : NegativeCurvaturePoint n} (hgd : 0 < dotProduct g.ofLp d.ofLp) :
    negativeCurvatureSignCorrection g d = -d := by
  simp [negativeCurvatureSignCorrection, hgd]

/-- The sign correction always produces a direction whose pairing with `g` is
nonpositive. -/
theorem negativeCurvatureSignCorrection_dotProduct_nonpos (g d : NegativeCurvaturePoint n) :
    dotProduct g.ofLp (negativeCurvatureSignCorrection g d).ofLp ≤ 0 := by
  by_cases hgd : 0 < dotProduct g.ofLp d.ofLp
  · rw [negativeCurvatureSignCorrection_eq_neg_of_inner_pos hgd, WithLp.ofLp_neg, dotProduct_neg]
    exact neg_nonpos.mpr (le_of_lt hgd)
  · have hgd' : dotProduct g.ofLp d.ofLp ≤ 0 := le_of_not_gt hgd
    rw [negativeCurvatureSignCorrection_eq_self_of_inner_nonpos hgd']
    exact hgd'

/-- If `‖g‖ > ε`, the search direction solves the modified Cholesky linear system.
If `‖g‖ ≤ ε`, the selected pivot returns a negative-curvature direction and the search
direction is its sign correction. -/
def NegativeCurvatureDirectionStep (ε : ℝ) (g : NegativeCurvaturePoint n)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (dDiag eDiag : Fin n → ℝ) (step : NegativeCurvaturePivotStep L dDiag eDiag)
    (d : NegativeCurvaturePoint n) : Prop :=
  (ε < ‖g‖ ∧ (modifiedCholeskySystemMatrix L dDiag).mulVec d.ofLp = -g.ofLp) ∨
    (‖g‖ ≤ ε ∧
      ∃ (negative : negativeCurvaturePivotScores dDiag eDiag step.t < 0)
        (dk : NegativeCurvaturePoint n)
        (solve_eq : (Matrix.transpose L).mulVec dk.ofLp = Pi.single step.t (1 : ℝ)),
        step.outcome = NegativeCurvaturePivotOutcome.direction negative dk.ofLp solve_eq ∧
          d = negativeCurvatureSignCorrection g dk)

/-- The small-gradient stopping condition holds when `‖g‖ ≤ ε` and the selected pivot
has nonnegative score and records a stop. -/
def negativeCurvatureTerminalSmallGradient (ε : ℝ) (g : NegativeCurvaturePoint n)
    (L : Matrix (Fin n) (Fin n) ℝ)
    (dDiag eDiag : Fin n → ℝ) (step : NegativeCurvaturePivotStep L dDiag eDiag) : Prop :=
  ‖g‖ ≤ ε ∧
    ∃ nonnegative : 0 ≤ negativeCurvaturePivotScores dDiag eDiag step.t,
      step.outcome = NegativeCurvaturePivotOutcome.stop nonnegative

/-- The terminal line-search branch records that a computed search direction and update
fail to decrease the objective at the terminal iteration index. -/
def negativeCurvatureTerminalLineSearchFailure
    (f : NegativeCurvaturePoint n → ℝ) (ε : ℝ) (x g : ℕ → NegativeCurvaturePoint n)
    (L : ℕ → Matrix (Fin n) (Fin n) ℝ) (dDiag eDiag : ℕ → Fin n → ℝ)
    (pivotStep : ∀ k : ℕ, NegativeCurvaturePivotStep (L k) (dDiag k) (eDiag k))
    (d : ℕ → NegativeCurvaturePoint n) (α : ℕ → ℝ) (k : ℕ) : Prop :=
  NegativeCurvatureDirectionStep ε (g k) (L k) (dDiag k) (eDiag k) (pivotStep k) (d k) ∧
    x (k + 1) = x k + α k • d k ∧
    f (x (k + 1)) ≥ f (x k)

/-- A finite run of the negative-curvature direction method with modified Cholesky
factorization, pivot selection, and line search on `ℝ^n`.

The data `x`, `g`, `G`, `L`, `dDiag`, `eDiag`, `pivotStep`, `d`, and `α` record
one execution starting at `x 0 = x0`. At each index through `terminalIndex`, `g` and
`G` record the gradient and Hessian, and the Hessian plus the nonnegative diagonal
correction factors as `L D Lᵀ`. The pivot step records the selected pivot and its
outcome for the same factor and diagonals. Before the terminal index, the direction
rule and the update `x (k + 1) = x k + α k • d k` hold and the objective strictly
decreases. At the terminal index, either the pivot stops in the small-gradient case
or the computed update fails to decrease the objective. -/
structure NegativeCurvatureDirectionMethodRun (n : ℕ)
    (f : NegativeCurvaturePoint n → ℝ) where
  ε : ℝ
  x0 : NegativeCurvaturePoint n
  x : ℕ → NegativeCurvaturePoint n
  g : ℕ → NegativeCurvaturePoint n
  G : ℕ → Matrix (Fin n) (Fin n) ℝ
  L : ℕ → Matrix (Fin n) (Fin n) ℝ
  dDiag : ℕ → Fin n → ℝ
  eDiag : ℕ → Fin n → ℝ
  pivotStep : ∀ k : ℕ, NegativeCurvaturePivotStep (L k) (dDiag k) (eDiag k)
  d : ℕ → NegativeCurvaturePoint n
  α : ℕ → ℝ
  terminalIndex : ℕ
  x_zero : x 0 = x0
  gradient_eq : ∀ k : ℕ, k ≤ terminalIndex → g k = gradient f (x k)
  hessian :
    ∀ k : ℕ, k ≤ terminalIndex →
      HasFDerivAt (gradient f)
        ((Matrix.toEuclideanCLM :
          Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
            NegativeCurvaturePoint n →L[ℝ] NegativeCurvaturePoint n) (G k))
        (x k)
  correction_nonneg :
    ∀ k : ℕ, k ≤ terminalIndex → ∀ i : Fin n, 0 ≤ eDiag k i
  factorization :
    ∀ k : ℕ, k ≤ terminalIndex →
      G k + Matrix.diagonal (eDiag k) = modifiedCholeskySystemMatrix (L k) (dDiag k)
  iterateDirection :
    ∀ k : ℕ, k < terminalIndex →
      NegativeCurvatureDirectionStep ε (g k) (L k) (dDiag k) (eDiag k) (pivotStep k) (d k)
  update :
    ∀ k : ℕ, k < terminalIndex → x (k + 1) = x k + α k • d k
  strictDecrease :
    ∀ k : ℕ, k < terminalIndex → f (x (k + 1)) < f (x k)
  terminal :
    negativeCurvatureTerminalSmallGradient
        ε (g terminalIndex) (L terminalIndex) (dDiag terminalIndex) (eDiag terminalIndex)
        (pivotStep terminalIndex) ∨
      negativeCurvatureTerminalLineSearchFailure
        f ε x g L dDiag eDiag pivotStep d α terminalIndex

namespace NegativeCurvatureDirectionMethodRun

/-- The sequence of iterates recorded by a negative-curvature direction run. -/
def iterates {n : ℕ} {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f) : ℕ → NegativeCurvaturePoint n :=
  A.x

/-- At index `k`, the iterate sequence gives the recorded point `A.x k`. -/
@[simp] theorem iterates_apply {n : ℕ} {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f) (k : ℕ) : A.iterates k = A.x k :=
  rfl

/-- A run terminates at `k` if the pivot stops in the small-gradient branch or the
computed line-search update fails to decrease `f`. -/
def terminatedAt {n : ℕ} {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f) (k : ℕ) : Prop :=
  negativeCurvatureTerminalSmallGradient
      A.ε (A.g k) (A.L k) (A.dDiag k) (A.eDiag k) (A.pivotStep k) ∨
    negativeCurvatureTerminalLineSearchFailure
      f A.ε A.x A.g A.L A.dDiag A.eDiag A.pivotStep A.d A.α k

/-- Termination at an index is equivalent to a small-gradient pivot stop or a line-search failure. -/
@[simp] theorem terminatedAt_iff {n : ℕ} {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f) (k : ℕ) :
    A.terminatedAt k ↔
      negativeCurvatureTerminalSmallGradient
          A.ε (A.g k) (A.L k) (A.dDiag k) (A.eDiag k) (A.pivotStep k) ∨
        negativeCurvatureTerminalLineSearchFailure
          f A.ε A.x A.g A.L A.dDiag A.eDiag A.pivotStep A.d A.α k :=
  Iff.rfl

/-- At every nonterminal index, the recorded run carries the direction branch, iterate update,
and strict objective decrease. -/
theorem step {n : ℕ} {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f) {k : ℕ}
    (hk : k < A.terminalIndex) :
    NegativeCurvatureDirectionStep
        A.ε (A.g k) (A.L k) (A.dDiag k) (A.eDiag k) (A.pivotStep k) (A.d k) ∧
      A.x (k + 1) = A.x k + A.α k • A.d k ∧
      f (A.x (k + 1)) < f (A.x k) := by
  exact ⟨A.iterateDirection k hk, A.update k hk, A.strictDecrease k hk⟩

/-- A recorded run satisfies the terminal stopping condition at its terminal index. -/
theorem terminatedAt_terminalIndex {n : ℕ} {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f) :
    A.terminatedAt A.terminalIndex := by
  simpa [terminatedAt] using A.terminal

/-- The terminal pivot records a stop and the terminal gradient norm is at most the tolerance. -/
def terminalStopsBySmallGradient {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f) : Prop :=
  negativeCurvatureTerminalSmallGradient
    A.ε (A.g A.terminalIndex) (A.L A.terminalIndex) (A.dDiag A.terminalIndex)
    (A.eDiag A.terminalIndex) (A.pivotStep A.terminalIndex)

/-- The terminal small-gradient stop is determined by the recorded gradient, factorization,
correction and pivot outcome at the terminal index. -/
@[simp] theorem terminalStopsBySmallGradient_iff {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f) :
    A.terminalStopsBySmallGradient ↔
      negativeCurvatureTerminalSmallGradient
        A.ε (A.g A.terminalIndex) (A.L A.terminalIndex) (A.dDiag A.terminalIndex)
        (A.eDiag A.terminalIndex) (A.pivotStep A.terminalIndex) :=
  Iff.rfl

/-- A finite run has a small-gradient stop if each nonterminal step is a genuine line-search
step and the terminal pivot takes the small-gradient stopping branch. -/
def IsSmallGradientRun {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f) : Prop :=
  (∀ k : ℕ, k < A.terminalIndex → IsLineSearchStep f (A.x k) (A.d k) (A.α k)) ∧
    A.terminalStopsBySmallGradient

/-- A small-gradient run has line-search steps at every nonterminal index and a terminal
small-gradient pivot stop. -/
@[simp] theorem isSmallGradientRun_iff {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f) :
    A.IsSmallGradientRun ↔
      (∀ k : ℕ, k < A.terminalIndex → IsLineSearchStep f (A.x k) (A.d k) (A.α k)) ∧
        A.terminalStopsBySmallGradient :=
  Iff.rfl

/-- The last iterate is the terminal iterate on a small-gradient stop and the post-update
iterate on a terminal line-search failure. -/
def lastIterate {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f) : NegativeCurvaturePoint n := by
  classical
  exact if A.terminalStopsBySmallGradient then
    A.x A.terminalIndex
  else
    A.x (A.terminalIndex + 1)

/-- On a small-gradient stop, the last iterate is the iterate at the terminal index. -/
@[simp] theorem lastIterate_eq_terminalIndex {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f)
    (hA : A.terminalStopsBySmallGradient) :
    A.lastIterate = A.x A.terminalIndex := by
  classical
  rw [lastIterate]
  exact if_pos hA

/-- When the small-gradient stop predicate fails, the last iterate is the post-update iterate. -/
@[simp] theorem lastIterate_eq_terminalIndex_succ {f : NegativeCurvaturePoint n → ℝ}
    (A : NegativeCurvatureDirectionMethodRun n f)
    (hA : ¬ A.terminalStopsBySmallGradient) :
    A.lastIterate = A.x (A.terminalIndex + 1) := by
  classical
  rw [lastIterate]
  exact if_neg hA

end NegativeCurvatureDirectionMethodRun

/-- An infinite zero-tolerance negative-curvature direction execution on `D` starting at `x₀`.
The execution records gradients, Hessians, modified Cholesky factors and pivot choices. At
each iterate it supplies a direction, a positive-definite corrected matrix, an exact step on
the nonnegative ray, and a strictly decreasing update whose iterates belong to `D`. -/
structure ZeroToleranceNegativeCurvatureIterates
    (f : NegativeCurvaturePoint n → ℝ)
    (D : Set (NegativeCurvaturePoint n))
    (x₀ : NegativeCurvaturePoint n) (x : ℕ → NegativeCurvaturePoint n) where
  g : ℕ → NegativeCurvaturePoint n
  G : ℕ → Matrix (Fin n) (Fin n) ℝ
  L : ℕ → Matrix (Fin n) (Fin n) ℝ
  dDiag : ℕ → Fin n → ℝ
  eDiag : ℕ → Fin n → ℝ
  pivotStep : ∀ k : ℕ, NegativeCurvaturePivotStep (L k) (dDiag k) (eDiag k)
  d : ℕ → NegativeCurvaturePoint n
  α : ℕ → ℝ
  x_zero : x 0 = x₀
  gradient_eq : ∀ k : ℕ, g k = gradient f (x k)
  hessian :
    ∀ k : ℕ,
      HasFDerivAt (gradient f)
        (((Matrix.toEuclideanCLM :
            Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
              NegativeCurvaturePoint n →L[ℝ] NegativeCurvaturePoint n) (G k)))
        (x k)
  correction_nonneg :
    ∀ k : ℕ, ∀ i : Fin n, 0 ≤ eDiag k i
  factorization :
    ∀ k : ℕ,
      G k + Matrix.diagonal (eDiag k) = modifiedCholeskySystemMatrix (L k) (dDiag k)
  iterateDirection :
    ∀ k : ℕ,
      NegativeCurvatureDirectionStep 0
        (g k) (L k) (dDiag k) (eDiag k) (pivotStep k) (d k)
  corrected_posDef :
    ∀ k : ℕ, Matrix.PosDef (modifiedCholeskySystemMatrix (L k) (dDiag k))
  exactLineSearch :
    ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k)
  update :
    ∀ k : ℕ, x (k + 1) = x k + α k • d k
  strictDecrease :
    ∀ k : ℕ, f (x (k + 1)) < f (x k)
  iterates_mem : ∀ k : ℕ, x k ∈ D

namespace ZeroToleranceNegativeCurvatureIterates

/-- Uniform descent for an infinite run means that one `κ > 0` bounds the negative gradient
pairing per unit direction below by `1 / κ` times the gradient norm at every iterate with
nonzero gradient. -/
def HasUniformDescent
    {f : NegativeCurvaturePoint n → ℝ}
    {D : Set (NegativeCurvaturePoint n)}
    {x₀ : NegativeCurvaturePoint n}
    {x : ℕ → NegativeCurvaturePoint n}
    (A : ZeroToleranceNegativeCurvatureIterates f D x₀ x) : Prop :=
  ∃ κ > 0, ∀ k : ℕ, gradient f (x k) ≠ 0 →
    -(inner ℝ (gradient f (x k)) (A.d k)) / ‖A.d k‖ ≥ (1 / κ) * ‖gradient f (x k)‖

end ZeroToleranceNegativeCurvatureIterates

/-- An infinite zero-tolerance negative-curvature direction run with a uniform descent
certificate for its nonstationary iterates. -/
structure ZeroToleranceNegativeCurvatureRun
    (f : NegativeCurvaturePoint n → ℝ)
    (D : Set (NegativeCurvaturePoint n))
    (x₀ : NegativeCurvaturePoint n) (x : ℕ → NegativeCurvaturePoint n)
    extends ZeroToleranceNegativeCurvatureIterates f D x₀ x where
  descentEstimate :
    toZeroToleranceNegativeCurvatureIterates.HasUniformDescent

/-- Equip the supplied zero-tolerance execution with its uniform descent certificate. -/
def ZeroToleranceNegativeCurvatureRun.ofIterates
    {f : NegativeCurvaturePoint n → ℝ}
    {D : Set (NegativeCurvaturePoint n)}
    {x₀ : NegativeCurvaturePoint n} {x : ℕ → NegativeCurvaturePoint n}
    (A : ZeroToleranceNegativeCurvatureIterates f D x₀ x)
    (h : A.HasUniformDescent) :
    ZeroToleranceNegativeCurvatureRun f D x₀ x where
  toZeroToleranceNegativeCurvatureIterates := A
  descentEstimate := h

end
