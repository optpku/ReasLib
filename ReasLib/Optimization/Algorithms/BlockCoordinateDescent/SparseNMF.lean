/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import ReasLib.Logic.Function.Trajectory
public import ReasLib.LinearAlgebra.Matrix.NonnegProjection
public import ReasLib.Optimization.Problems.MatrixFactorization
public import ReasLib.Optimization.Proximal.Operators.MatrixHardThresholding
public import ReasLib.Optimization.Proximal.Operators.NonnegSparseMatrix

/-! # Sparse NMF transitions and runs -/

public section

open scoped Matrix.Norms.Frobenius

universe u v w

/-- For a nonnegative budget and a positive coefficient, the hard-thresholding set
of the nonnegative projection agrees with the proximal set of the sum of the
nonnegativity and support-budget indicators. -/
private lemma Matrix.thresholdUpdate_iff_prox {ι κ : Type*} [Fintype ι] [Fintype κ]
    (budget : ℝ) (hBudget : 0 ≤ budget) (input output : Matrix ι κ ℝ) (coeff : ℝ) :
    let cone : Set (Matrix ι κ ℝ) := (Set.Ici (0 : ℝ)).matrix
    let sparse : Set (Matrix ι κ ℝ) :=
      {X | (hammingNorm (fun ij : ι × κ ↦ X ij.1 ij.2) : ℝ) ≤ budget}
    (0 < coeff ∧ output ∈ Matrix.hardThresholding (Nat.floor budget) input.projNonneg) ↔
      (0 < coeff ∧
        output ∈ Moreau.prox (fun X ↦ cone.indicatorTop X + sparse.indicatorTop X)
          coeff input) := by
  -- Keep the positivity guard and use it to identify the two output sets.
  dsimp only
  refine and_congr_right fun hCoeff ↦ ?_
  rw [Matrix.proxNonnegSparse_eq_hardThreshold budget hBudget input coeff hCoeff]

namespace NMF

variable {rows : Type u} {rank : Type v} {cols : Type w}
  [Fintype rows] [Fintype rank] [Fintype cols]

/-- Legal successors of a factor pair under the projected hard-thresholding update.
The right update uses the newly selected left factor, and both coefficients must be positive. -/
@[expose] noncomputable def sparseStep (A : Matrix rows cols ℝ) (α β γ₁ γ₂ : ℝ)
    (s : Matrix rows rank ℝ × Matrix rank cols ℝ) :
    Set (Matrix rows rank ℝ × Matrix rank cols ℝ) :=
  {t |
    let c := γ₁ * ‖s.2 * s.2.transpose‖
    let U := s.1 - c⁻¹ • leftGradient A s.1 s.2
    let d := γ₂ * ‖t.1 * t.1.transpose‖
    let V := s.2 - d⁻¹ • rightGradient A t.1 s.2
    (0 ≤ α ∧ 1 < γ₁ ∧ 0 < c ∧ t.1 ∈ Matrix.hardThresholding (Nat.floor α) U.projNonneg) ∧
      (0 ≤ β ∧ 1 < γ₂ ∧ 0 < d ∧
        t.2 ∈ Matrix.hardThresholding (Nat.floor β) V.projNonneg)}

/-- A successor is legal exactly when it satisfies both ordered thresholding updates and
their budget, relaxation, and coefficient conditions. -/
theorem mem_sparseStep_iff_hardThresholding (A : Matrix rows cols ℝ) (α β γ₁ γ₂ : ℝ)
    (s t : Matrix rows rank ℝ × Matrix rank cols ℝ) :
    t ∈ sparseStep A α β γ₁ γ₂ s ↔
      let c := γ₁ * ‖s.2 * s.2.transpose‖
      let U := s.1 - c⁻¹ • leftGradient A s.1 s.2
      let d := γ₂ * ‖t.1 * t.1.transpose‖
      let V := s.2 - d⁻¹ • rightGradient A t.1 s.2
      (0 ≤ α ∧ 1 < γ₁ ∧ 0 < c ∧ t.1 ∈ Matrix.hardThresholding (Nat.floor α) U.projNonneg) ∧
        (0 ≤ β ∧ 1 < γ₂ ∧ 0 < d ∧
          t.2 ∈ Matrix.hardThresholding (Nat.floor β) V.projNonneg) := by
  -- Membership unfolds to the defining predicate, including both coefficient guards.
  exact Iff.rfl

/-- Legal successors for sparse NMF with safeguarded Gram moduli. Each coefficient is the
relaxation multiplier times the maximum of the floor `ν` and the Frobenius norm of the
corresponding Gram matrix. The right update uses the newly selected left factor. -/
@[expose] noncomputable def safeguardedSparseStep (A : Matrix rows cols ℝ) (α β γ₁ γ₂ ν : ℝ)
    (s : Matrix rows rank ℝ × Matrix rank cols ℝ) :
    Set (Matrix rows rank ℝ × Matrix rank cols ℝ) :=
  {t |
    let c := γ₁ * max ν ‖s.2 * s.2.transpose‖
    let U := s.1 - c⁻¹ • leftGradient A s.1 s.2
    let d := γ₂ * max ν ‖t.1 * t.1.transpose‖
    let V := s.2 - d⁻¹ • rightGradient A t.1 s.2
    (0 ≤ α ∧ 1 < γ₁ ∧ 0 < c ∧ t.1 ∈ Matrix.hardThresholding (Nat.floor α) U.projNonneg) ∧
      (0 ≤ β ∧ 1 < γ₂ ∧ 0 < d ∧
        t.2 ∈ Matrix.hardThresholding (Nat.floor β) V.projNonneg)}

/-- Membership in a safeguarded sparse step is equivalent to the two ordered hard-thresholding
updates of the nonnegative projections, with nonnegative budgets, relaxation multipliers
greater than one, and positive safeguarded coefficients. -/
theorem mem_safeguardedSparseStep_iff (A : Matrix rows cols ℝ) (α β γ₁ γ₂ ν : ℝ)
    (s t : Matrix rows rank ℝ × Matrix rank cols ℝ) :
    t ∈ safeguardedSparseStep A α β γ₁ γ₂ ν s ↔
      let c := γ₁ * max ν ‖s.2 * s.2.transpose‖
      let U := s.1 - c⁻¹ • leftGradient A s.1 s.2
      let d := γ₂ * max ν ‖t.1 * t.1.transpose‖
      let V := s.2 - d⁻¹ • rightGradient A t.1 s.2
      (0 ≤ α ∧ 1 < γ₁ ∧ 0 < c ∧ t.1 ∈ Matrix.hardThresholding (Nat.floor α) U.projNonneg) ∧
        (0 ≤ β ∧ 1 < γ₂ ∧ 0 < d ∧
          t.2 ∈ Matrix.hardThresholding (Nat.floor β) V.projNonneg) := by
  exact Iff.rfl

/-- A sparse NMF run is a trajectory of `sparseStep` with entrywise nonnegative initial factors. -/
@[expose] def IsSparseRun (A : Matrix rows cols ℝ) (α β γ₁ γ₂ : ℝ)
    (z : ℕ → Matrix rows rank ℝ × Matrix rank cols ℝ) : Prop :=
  z 0 ∈ Set.prod (Set.Ici (0 : ℝ)).matrix (Set.Ici (0 : ℝ)).matrix ∧
    Function.IsTrajectory (sparseStep A α β γ₁ γ₂) z

/-- A run starts in the product of the nonnegative cones and takes a legal step at each index. -/
theorem isSparseRun_iff (A : Matrix rows cols ℝ) (α β γ₁ γ₂ : ℝ)
    (z : ℕ → Matrix rows rank ℝ × Matrix rank cols ℝ) :
    IsSparseRun A α β γ₁ γ₂ z ↔
      z 0 ∈ Set.prod (Set.Ici (0 : ℝ)).matrix (Set.Ici (0 : ℝ)).matrix ∧
        ∀ k : ℕ, z (k + 1) ∈ sparseStep A α β γ₁ γ₂ (z k) := by
  -- Unfolding the trajectory leaves the same initial condition and successor tests.
  exact Iff.rfl

/-- For nonnegative support budgets and relaxation multipliers greater than one,
a legal successor satisfies exactly the two ordered proximal updates with positive
coefficients. The right update uses the newly selected left factor. -/
theorem mem_sparseStep_iff_prox (A : Matrix rows cols ℝ) (α β γ₁ γ₂ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (s t : Matrix rows rank ℝ × Matrix rank cols ℝ) :
    let leftCone : Set (Matrix rows rank ℝ) := (Set.Ici (0 : ℝ)).matrix
    let rightCone : Set (Matrix rank cols ℝ) := (Set.Ici (0 : ℝ)).matrix
    let leftSparse : Set (Matrix rows rank ℝ) :=
      {X | (hammingNorm (fun ij : rows × rank ↦ X ij.1 ij.2) : ℝ) ≤ α}
    let rightSparse : Set (Matrix rank cols ℝ) :=
      {Y | (hammingNorm (fun ij : rank × cols ↦ Y ij.1 ij.2) : ℝ) ≤ β}
    let c := γ₁ * ‖s.2 * s.2.transpose‖
    let U := s.1 - c⁻¹ • NMF.leftGradient A s.1 s.2
    let d := γ₂ * ‖t.1 * t.1.transpose‖
    let V := s.2 - d⁻¹ • NMF.rightGradient A t.1 s.2
    t ∈ NMF.sparseStep A α β γ₁ γ₂ s ↔
      (0 < c ∧ t.1 ∈
        Moreau.prox (fun X ↦ leftCone.indicatorTop X + leftSparse.indicatorTop X) c U) ∧
      (0 < d ∧ t.2 ∈
        Moreau.prox (fun Y ↦ rightCone.indicatorTop Y + rightSparse.indicatorTop Y) d V) := by
  dsimp only
  rw [mem_sparseStep_iff_hardThresholding]
  simp only [hα, hβ, hγ₁, hγ₂, true_and]
  -- Convert the remaining membership test for each block, keeping its coefficient guard.
  exact and_congr (Matrix.thresholdUpdate_iff_prox α hα _ _ _)
    (Matrix.thresholdUpdate_iff_prox β hβ _ _ _)

/-- For nonnegative support budgets and relaxation multipliers greater than one,
a projected hard-thresholding run is equivalent to entrywise nonnegative initialization
and two ordered proximal updates with positive coefficients at every step. Each penalty
sums the nonnegativity and support-budget indicators. Their proximal sets agree with the
thresholding sets by `Matrix.proxNonnegSparse_eq_hardThreshold`. -/
theorem isSparseRun_iff_prox (A : Matrix rows cols ℝ) (α β γ₁ γ₂ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (z : ℕ → Matrix rows rank ℝ × Matrix rank cols ℝ) :
    let leftCone : Set (Matrix rows rank ℝ) := (Set.Ici (0 : ℝ)).matrix
    let rightCone : Set (Matrix rank cols ℝ) := (Set.Ici (0 : ℝ)).matrix
    let leftSparse : Set (Matrix rows rank ℝ) :=
      {X | (hammingNorm (fun ij : rows × rank ↦ X ij.1 ij.2) : ℝ) ≤ α}
    let rightSparse : Set (Matrix rank cols ℝ) :=
      {Y | (hammingNorm (fun ij : rank × cols ↦ Y ij.1 ij.2) : ℝ) ≤ β}
    let R₁ := fun X ↦ leftCone.indicatorTop X + leftSparse.indicatorTop X
    let R₂ := fun Y ↦ rightCone.indicatorTop Y + rightSparse.indicatorTop Y
    NMF.IsSparseRun A α β γ₁ γ₂ z ↔
      z 0 ∈ leftCone.prod rightCone ∧ ∀ k : ℕ,
        let s := z k
        let t := z (k + 1)
        let c := γ₁ * ‖s.2 * s.2.transpose‖
        let U := s.1 - c⁻¹ • NMF.leftGradient A s.1 s.2
        let d := γ₂ * ‖t.1 * t.1.transpose‖
        let V := s.2 - d⁻¹ • NMF.rightGradient A t.1 s.2
        (0 < c ∧ t.1 ∈ Moreau.prox R₁ c U) ∧ (0 < d ∧ t.2 ∈ Moreau.prox R₂ d V) := by
  -- Keep the initial cone condition and compare legal successors at each index.
  dsimp only
  rw [isSparseRun_iff]
  exact and_congr Iff.rfl (forall_congr' fun k ↦
    mem_sparseStep_iff_prox A α β γ₁ γ₂ hα hβ hγ₁ hγ₂ (z k) (z (k + 1)))

end NMF

section

variable {rows : Type u} {rank : Type v} {cols : Type w}
  [Fintype rows] [Fintype rank] [Fintype cols]

/-- A positive Gram floor yields a square-root factor floor. -/
private lemma Matrix.sqrt_le_frobenius_of_le_gramNorm (M : Matrix rows cols ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hM : b ≤ ‖M * M.transpose‖) : Real.sqrt b ≤ ‖M‖ := by
  -- Compare squares using the upper Gram bound.
  refine (sq_le_sq₀ (Real.sqrt_nonneg b) (norm_nonneg _)).mp ?_
  rw [Real.sq_sqrt hb]
  exact hM.trans (frobenius_norm_gram_le_sq M)

/-- A nonnegative factor floor yields a dimension-adjusted Gram floor. -/
private lemma Matrix.div_cardSucc_le_gramNorm (M : Matrix rows cols ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hM : ε ≤ ‖M‖) :
    ε ^ 2 / ((Fintype.card rows : ℝ) + 1) ≤ ‖M * M.transpose‖ := by
  -- Divide the dimension-dependent comparison by its positive dimension factor.
  have hd : (0 : ℝ) < (Fintype.card rows : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hd, mul_comm]
  exact ((sq_le_sq₀ hε (norm_nonneg _)).mpr hM).trans (frobenius_norm_sq_le_card_succ_mul_gram M)

/-- A nonnegative real family has positive infimum exactly when it has
a positive uniform lower bound. -/
private lemma positive_ciInf_iff {ι : Type*} [Nonempty ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 < (⨅ i, f i) ↔ ∃ ε > 0, ∀ i, ε ≤ f i := by
  -- Zero bounds the range below, so both conditional infimum rules apply.
  constructor
  · intro h
    have hbdd : BddBelow (Set.range f) := ⟨0, Set.forall_mem_range.mpr hf⟩
    exact ⟨_, h, ciInf_le hbdd⟩
  · rintro ⟨ε, hε, hfloor⟩
    exact hε.trans_le (le_ciInf hfloor)

/-- The two factor norms have a positive uniform lower bound exactly when the Gram norms
of the left factor at `k + 1` and the right factor at `k` have one and `‖(z 0).1‖` is positive.
The initial condition accounts for the left factor omitted from the Gram samples. -/
theorem NMF.gramModuliFloor_iff (z : ℕ → Matrix rows rank ℝ × Matrix rank cols ℝ) :
    (0 < ‖(z 0).1‖ ∧
      0 < (⨅ k : ℕ, min ‖(z (k + 1)).1 * (z (k + 1)).1.transpose‖
        ‖(z k).2 * (z k).2.transpose‖)) ↔
    0 < (⨅ k : ℕ, min ‖(z k).1‖ ‖(z k).2‖) := by
  have factorNonneg (k : ℕ) : 0 ≤ min ‖(z k).1‖ ‖(z k).2‖ :=
    le_min (norm_nonneg _) (norm_nonneg _)
  have gramNonneg (k : ℕ) : 0 ≤ min ‖(z (k + 1)).1 * (z (k + 1)).1.transpose‖
      ‖(z k).2 * (z k).2.transpose‖ := le_min (norm_nonneg _) (norm_nonneg _)
  rw [positive_ciInf_iff factorNonneg, positive_ciInf_iff gramNonneg]
  constructor
  · rintro ⟨hzero, b, hb, hgram⟩
    -- The Gram floor bounds each sampled norm by √b; include the missing X₀ separately.
    refine ⟨min ‖(z 0).1‖ (Real.sqrt b), lt_min hzero (Real.sqrt_pos.2 hb), fun k ↦
      le_min ?_ ((min_le_right _ _).trans (Matrix.sqrt_le_frobenius_of_le_gramNorm
        (z k).2 hb.le (le_min_iff.mp (hgram k)).2))⟩
    cases k with
    | zero => exact min_le_left _ _
    | succ k => exact (min_le_right _ _).trans (Matrix.sqrt_le_frobenius_of_le_gramNorm
        (z (k + 1)).1 hb.le (le_min_iff.mp (hgram k)).1)
  · rintro ⟨ε, hε, hfactor⟩
    -- Compare the squared factor floor to the Gram modulus in each dimension.
    refine ⟨hε.trans_le (le_min_iff.mp (hfactor 0)).1,
      min (ε ^ 2 / ((Fintype.card rows : ℝ) + 1)) (ε ^ 2 / ((Fintype.card rank : ℝ) + 1)),
      lt_min ?_ ?_, fun k ↦ le_min ?_ ?_⟩
    · exact div_pos (pow_pos hε _) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    · exact div_pos (pow_pos hε _) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
    · exact (min_le_left _ _).trans (Matrix.div_cardSucc_le_gramNorm
        (z (k + 1)).1 hε.le (le_min_iff.mp (hfactor (k + 1))).1)
    · exact (min_le_right _ _).trans (Matrix.div_cardSucc_le_gramNorm
        (z k).2 hε.le (le_min_iff.mp (hfactor k)).2)

/-- With nonnegative budgets, relaxation multipliers greater than one, and a positive
safeguard `ν`, every state has a legal successor under the ordered sparse NMF update. -/
theorem NMF.safeguardedSparseStep_nonempty (A : Matrix rows cols ℝ) (α β γ₁ γ₂ ν : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hν : 0 < ν)
    (s : Matrix rows rank ℝ × Matrix rank cols ℝ) :
    (safeguardedSparseStep A α β γ₁ γ₂ ν s).Nonempty := by
  -- Choose the left minimizer first, since it determines the center on the right.
  let c := γ₁ * max ν ‖s.2 * s.2.transpose‖
  let U := s.1 - c⁻¹ • leftGradient A s.1 s.2
  obtain ⟨Xnext, hXnext⟩ := Matrix.hardThresholding_nonempty (Nat.floor α) U.projNonneg
  let d := γ₂ * max ν ‖Xnext * Xnext.transpose‖
  let V := s.2 - d⁻¹ • rightGradient A Xnext s.2
  obtain ⟨Ynext, hYnext⟩ := Matrix.hardThresholding_nonempty (Nat.floor β) V.projNonneg
  -- Both safeguards yield positive coefficients regardless of the chosen minimizers.
  have hc : 0 < c := mul_pos (zero_lt_one.trans hγ₁) (hν.trans_le (le_max_left _ _))
  have hd : 0 < d := mul_pos (zero_lt_one.trans hγ₂) (hν.trans_le (le_max_left _ _))
  exact ⟨(Xnext, Ynext), (mem_safeguardedSparseStep_iff ..).mpr
    ⟨⟨hα, hγ₁, hc, hXnext⟩, ⟨hβ, hγ₂, hd, hYnext⟩⟩⟩

/-- From an entrywise nonnegative initial pair, nonnegative budgets and relaxation
multipliers greater than one give a sparse NMF run when each Gram modulus is floored at
`ν > 0` before relaxation. The factor norms need no uniform lower bound. -/
theorem NMF.existsSafeguardedRun (A : Matrix rows cols ℝ) (α β γ₁ γ₂ ν : ℝ)
    (s₀ : Matrix rows rank ℝ × Matrix rank cols ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hν : 0 < ν)
    (h₀ : s₀ ∈ Set.prod (Set.Ici (0 : ℝ)).matrix (Set.Ici (0 : ℝ)).matrix) :
    ∃ z : ℕ → Matrix rows rank ℝ × Matrix rank cols ℝ, z 0 = s₀ ∧ ∀ k : ℕ,
      z (k + 1) ∈ NMF.safeguardedSparseStep A α β γ₁ γ₂ ν (z k) := by
  -- Iterate a choice of legal successor from the prescribed start.
  have hnext (s : Matrix rows rank ℝ × Matrix rank cols ℝ) :=
    safeguardedSparseStep_nonempty A α β γ₁ γ₂ ν hα hβ hγ₁ hγ₂ hν s
  let next := fun s ↦ (hnext s).choose
  refine ⟨fun k ↦ next^[k] s₀, Function.iterate_zero_apply next s₀, ?_⟩
  intro k
  simpa only [← Nat.succ_eq_add_one, Function.iterate_succ_apply'] using
    (hnext (next^[k] s₀)).choose_spec

/-- With inactive sparsity budgets the two sparse updates are ordinary
nonnegative projections. The right update uses the new left factor, and both coefficients
still have to be positive. -/
theorem NMF.mem_sparseStep_iff_projected (A : Matrix rows cols ℝ) (α β γ₁ γ₂ : ℝ)
    (s t : Matrix rows rank ℝ × Matrix rank cols ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαcard : Fintype.card (rows × rank) ≤ Nat.floor α)
    (hβcard : Fintype.card (rank × cols) ≤ Nat.floor β) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) :
    t ∈ sparseStep A α β γ₁ γ₂ s ↔
      let c := γ₁ * ‖s.2 * s.2.transpose‖
      let U := s.1 - c⁻¹ • leftGradient A s.1 s.2
      let d := γ₂ * ‖t.1 * t.1.transpose‖
      let V := s.2 - d⁻¹ • rightGradient A t.1 s.2
      (0 < c ∧ t.1 = U.projNonneg) ∧ (0 < d ∧ t.2 = V.projNonneg) := by
  -- With full budgets, the only thresholded outputs are the projected centers.
  simp only [mem_sparseStep_iff_hardThresholding,
    Matrix.hardThresholding_eq_singleton_of_card_le _ _ hαcard,
    Matrix.hardThresholding_eq_singleton_of_card_le _ _ hβcard, Set.mem_singleton_iff,
    hα, hβ, hγ₁, hγ₂, true_and]

end
