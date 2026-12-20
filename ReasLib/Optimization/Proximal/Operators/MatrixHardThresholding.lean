/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Fintype.Prod
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.Filter.Extr
import ReasLib.Data.Finset.TopWeights
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Entrywise hard thresholding of matrices

`Matrix.hardThresholding s U` is the set of nearest matrices to `U` in
Frobenius norm among matrices with at most `s` nonzero entries. Minimizers
exist and can be obtained by retaining `s` positions of largest absolute
value and zeroing all other entries when there are at least `s` positions.
A matrix that already meets the sparsity bound is its own unique minimizer.
A nonzero tie at the cutoff can give distinct minimizers.
-/

public section

universe u v

open scoped Matrix.Norms.Frobenius

namespace Matrix

section

variable {row : Type u} {col : Type v} [Fintype row] [Fintype col]

/-- The real matrices with at most `s` nonzero entries. -/
@[expose] def sparseMatrices (s : ℕ) : Set (Matrix row col ℝ) :=
  {V | hammingNorm (fun ij : row × col ↦ V ij.1 ij.2) ≤ s}

/-- `Matrix.hardThresholding s U` contains all real `m`-by-`n` matrices with at
most `s` nonzero entries that minimize the squared Frobenius residual from `U`. -/
@[expose]
def hardThresholding (s : ℕ) (U : Matrix row col ℝ) : Set (Matrix row col ℝ) :=
  {V | V ∈ sparseMatrices s ∧ IsMinOn (fun W ↦ ‖U - W‖ ^ (2 : ℕ)) (sparseMatrices s) V}

/-- Feasibility is the Hamming weight bound on the matrix entries. -/
lemma mem_sparseMatrices_iff {s : ℕ} {V : Matrix row col ℝ} :
    V ∈ sparseMatrices s ↔ hammingNorm (fun ij : row × col ↦ V ij.1 ij.2) ≤ s := by
  -- Membership reduces to the bound on the entries indexed by `row × col`.
  rfl

/-- A hard-thresholded matrix is feasible and minimizes the residual
over feasible matrices. -/
lemma mem_hardThresholding_iff {s : ℕ} {U V : Matrix row col ℝ} :
    V ∈ hardThresholding s U ↔
      V ∈ sparseMatrices s ∧ IsMinOn (fun W ↦ ‖U - W‖ ^ (2 : ℕ)) (sparseMatrices s) V := by
  -- The set builder requires feasibility and minimality over the feasible set.
  rfl

/-- Every hard-thresholded matrix satisfies the sparsity budget. -/
lemma hardThresholding_subset (s : ℕ) (U : Matrix row col ℝ) :
    hardThresholding s U ⊆ sparseMatrices s := by
  intro V hV
  exact (mem_hardThresholding_iff.mp hV).1

/-- Sparse matrices form a closed set in the Frobenius metric. -/
theorem isClosed_sparseMatrices (s : ℕ) :
    IsClosed (sparseMatrices s : Set (Matrix row col ℝ)) := by
  classical
  -- For each admissible support mask, require all entries outside the mask to vanish.
  let masks := {t : Finset (row × col) // t.card ≤ s}
  let region (t : masks) : Set (Matrix row col ℝ) :=
    ⋂ p : {p : row × col // p ∉ t.1}, {M | M p.1.1 p.1.2 = 0}
  have hregion : (sparseMatrices s : Set (Matrix row col ℝ)) = ⋃ t : masks, region t := by
    ext M
    simp only [mem_sparseMatrices_iff, hammingNorm, Set.mem_iUnion, region, Set.mem_iInter,
      Set.mem_ofPred_eq, Subtype.forall]
    constructor
    · intro h
      refine ⟨⟨Finset.univ.filter (fun p : row × col ↦ M p.1 p.2 ≠ 0), h⟩, ?_⟩
      intro p hp
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] using hp
    · rintro ⟨t, ht⟩
      refine (Finset.card_le_card ?_).trans t.2
      intro p hp
      exact Classical.byContradiction fun h ↦ (Finset.mem_filter.mp hp).2 (ht p h)
  rw [hregion]
  -- Each coordinate is 1-Lipschitz for the Frobenius norm.
  refine isClosed_iUnion_of_finite fun t ↦ isClosed_iInter fun p ↦ isClosed_eq ?_ continuous_const
  refine (LipschitzWith.of_dist_le_mul ?_ : LipschitzWith 1 _).continuous
  intro M N
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  let D := WithLp.toLp 2 fun i : row ↦ WithLp.toLp 2 fun j : col ↦ (M - N) i j
  exact (PiLp.norm_apply_le (D p.1.1) p.1.2).trans (PiLp.norm_apply_le D p.1.1)

/-- Every finite real matrix admits a hard-thresholded approximation. -/
theorem hardThresholding_nonempty (s : ℕ) (U : Matrix row col ℝ) :
    (hardThresholding s U).Nonempty := by
  -- Zero is feasible, so properness gives a closest sparse matrix.
  have hzero : (0 : Matrix row col ℝ) ∈ sparseMatrices s := by
    rw [mem_sparseMatrices_iff]
    exact hammingNorm_zero.le.trans (Nat.zero_le s)
  obtain ⟨V, hV, hdist⟩ := (isClosed_sparseMatrices s).exists_infDist_eq_dist ⟨0, hzero⟩ U
  refine ⟨V, mem_hardThresholding_iff.mpr ⟨hV, isMinOn_iff.mpr ?_⟩⟩
  -- Squaring preserves the nearest-point inequality for nonnegative distances.
  intro W hW
  have hle : dist U V ≤ dist U W := hdist ▸ Metric.infDist_le_dist_of_mem hW
  have hnorm : ‖U - V‖ ≤ ‖U - W‖ := by
    simpa only [dist_eq_norm] using hle
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm

/-- Hard thresholding returns just its input when the budget allows all entries. -/
theorem hardThresholding_eq_singleton_of_card_le (U : Matrix row col ℝ) (supportLimit : ℕ)
    (hcard : Fintype.card (row × col) ≤ supportLimit) :
    Matrix.hardThresholding supportLimit U = {U} := by
  -- The input is feasible and attains the unique zero residual.
  have hU : U ∈ sparseMatrices supportLimit :=
    mem_sparseMatrices_iff.mpr (hammingNorm_le_card_fintype.trans hcard)
  ext V
  rw [mem_hardThresholding_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hmin⟩
    have hres := isMinOn_iff.mp hmin U hU
    simp only [sub_self, norm_zero, zero_pow (Nat.succ_ne_zero 1)] at hres
    have hnorm : ‖U - V‖ ^ 2 = 0 := le_antisymm hres (sq_nonneg _)
    simpa only [pow_eq_zero_iff (Nat.succ_ne_zero 1), norm_eq_zero, sub_eq_zero, eq_comm]
      using hnorm
  · intro h
    subst V
    refine ⟨hU, isMinOn_iff.mpr fun W _ ↦ ?_⟩
    simpa only [sub_self, norm_zero, zero_pow (Nat.succ_ne_zero 1)] using sq_nonneg ‖U - W‖

end

/-- A coordinate mask keeps the entries in `positions`. -/
@[expose]
noncomputable def maskEntries {row : Type u} {col : Type v}
    (U : Matrix row col ℝ) (positions : Finset (row × col)) : Matrix row col ℝ :=
  Matrix.of fun i j ↦ (positions : Set (row × col)).indicator (fun index ↦ U index.1 index.2) (i, j)

/-- Entrywise evaluation of a coordinate mask. -/
lemma maskEntries_apply {row : Type u} {col : Type v}
    (U : Matrix row col ℝ) (positions : Finset (row × col)) (entry : row × col) :
    U.maskEntries positions entry.1 entry.2 =
      (positions : Set (row × col)).indicator (fun index ↦ U index.1 index.2) entry := by
  -- The indicator is evaluated at the same pair of coordinates.
  rfl

/-- A sparse matrix admits a padded support of size `s`. -/
private lemma exists_paddedSupport {row : Type u} {col : Type v}
    [Fintype row] [Fintype col] {s : ℕ} {V : Matrix row col ℝ}
    (hs : s ≤ Fintype.card (row × col)) (hV : V ∈ sparseMatrices s) :
    ∃ A : Finset (row × col), A.card = s ∧ ∀ e ∉ A, V e.1 e.2 = 0 := by
  classical
  -- Enlarge the actual support inside the full coordinate set.
  let support := Finset.univ.filter (fun e : row × col ↦ V e.1 e.2 ≠ 0)
  have hcard : support.card ≤ s := mem_sparseMatrices_iff.mp hV
  have hsize : s ≤ (Finset.univ : Finset (row × col)).card := by simpa using hs
  obtain ⟨A, hsub, _, hA⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ support) hcard hsize
  refine ⟨A, hA, ?_⟩
  intro e he
  by_contra hne
  exact he (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))

/-- A matrix vanishing off `A` is at most `A.card` sparse. -/
private lemma mem_sparseMatrices_of_vanishes {row : Type u} {col : Type v}
    [Fintype row] [Fintype col] {V : Matrix row col ℝ} {A : Finset (row × col)}
    (hV : ∀ e ∉ A, V e.1 e.2 = 0) : V ∈ sparseMatrices A.card := by
  classical
  -- Every actual nonzero entry is among the allowed coordinates.
  refine mem_sparseMatrices_iff.mpr (Finset.card_le_card ?_)
  intro e he
  by_contra h
  exact (Finset.mem_filter.mp he).2 (hV e h)

/-- Squared residual splits into omitted energy
and fitting error. -/
private lemma sqFrobeniusResidualSplit {row : Type u} {col : Type v}
    [Fintype row] [Fintype col] (U W : Matrix row col ℝ) (A : Finset (row × col))
    (hW : ∀ e ∉ A, W e.1 e.2 = 0) :
    ‖U - W‖ ^ (2 : ℕ) + ∑ e ∈ A, U e.1 e.2 ^ (2 : ℕ) =
      (∑ e : row × col, U e.1 e.2 ^ (2 : ℕ)) +
        ∑ e ∈ A, (U e.1 e.2 - W e.1 e.2) ^ (2 : ℕ) := by
  classical
  -- Convert the Frobenius formula to a sum over pairs, then cancel the common complement.
  let energy (e : row × col) := U e.1 e.2 ^ (2 : ℕ)
  let error (e : row × col) := (U e.1 e.2 - W e.1 e.2) ^ (2 : ℕ)
  have hnorm : ‖U - W‖ ^ (2 : ℕ) = ∑ e, error e := by
    rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
    · simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
      exact (Fintype.sum_prod_type error).symm
    · refine Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ?_
      exact Real.rpow_nonneg (norm_nonneg _) _
  have hcomplement : ∑ e ∈ Finset.univ \ A, error e = ∑ e ∈ Finset.univ \ A, energy e := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simp only [error, energy, hW e (Finset.mem_sdiff.mp he).2, sub_zero]
  rw [hnorm, ← Finset.sum_sdiff (Finset.subset_univ A) (f := error),
    ← Finset.sum_sdiff (Finset.subset_univ A) (f := energy), hcomplement]
  dsimp only [energy, error]
  ac_rfl

/-- A coordinate mask has zero fitting error on its positions. -/
private lemma sqFrobeniusMask {row : Type u} {col : Type v}
    [Fintype row] [Fintype col] (U : Matrix row col ℝ) (A : Finset (row × col)) :
    ‖U - U.maskEntries A‖ ^ (2 : ℕ) + ∑ e ∈ A, U e.1 e.2 ^ (2 : ℕ) =
      ∑ e : row × col, U e.1 e.2 ^ (2 : ℕ) := by
  -- Apply the split and remove the zero summands on the kept coordinates.
  have hout : ∀ e ∉ A, U.maskEntries A e.1 e.2 = 0 := by
    intro e he
    exact (U.maskEntries_apply A e).trans (Set.indicator_of_notMem he _)
  have hin : ∀ e ∈ A, (U e.1 e.2 - U.maskEntries A e.1 e.2) ^ (2 : ℕ) = 0 := by
    intro e he
    rw [U.maskEntries_apply A e, Set.indicator_of_mem he, sub_self, zero_pow (Nat.succ_ne_zero 1)]
  rw [sqFrobeniusResidualSplit U _ A hout, Finset.sum_eq_zero hin, add_zero]

/-- A hard-thresholding minimizer keeps exactly `s` positions
of largest absolute value and zeroes all other positions. Kept positions may contain zeros. -/
theorem mem_hardThresholding_iff_topEntries {row : Type u} {col : Type v}
    [Fintype row] [Fintype col] (s : ℕ) (U V : Matrix row col ℝ)
    (hs : s ≤ Fintype.card (row × col)) :
    V ∈ hardThresholding s U ↔
      ∃ positions : Finset (row × col), positions.card = s ∧
        (∀ kept ∈ positions, ∀ omitted ∉ positions, |U omitted.1 omitted.2| ≤ |U kept.1 kept.2|) ∧
        (∀ entry, V entry.1 entry.2 =
          (positions : Set (row × col)).indicator (fun index ↦ U index.1 index.2) entry) := by
  classical
  let w (e : row × col) := U e.1 e.2 ^ (2 : ℕ)
  have feasible (A : Finset (row × col)) (hA : A.card = s) : U.maskEntries A ∈ sparseMatrices s := by
    rw [← hA]
    refine mem_sparseMatrices_of_vanishes fun e he ↦ ?_
    exact (U.maskEntries_apply A e).trans (Set.indicator_of_notMem he _)
  rw [mem_hardThresholding_iff, isMinOn_iff]
  constructor
  · -- On a padded support, the masked input minimizes each coordinate's fitting error.
    rintro ⟨hV, hmin⟩
    obtain ⟨A, hA, hout⟩ := exists_paddedSupport hs hV
    have hsplit := sqFrobeniusResidualSplit U V A hout
    have hmask := sqFrobeniusMask U A
    have hle := hmin _ (feasible A hA)
    have hfit : ∑ e ∈ A, (U e.1 e.2 - V e.1 e.2) ^ (2 : ℕ) = 0 := by
      have hn : 0 ≤ ∑ e ∈ A, (U e.1 e.2 - V e.1 e.2) ^ (2 : ℕ) :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hentry : ∀ e : row × col, V e.1 e.2 = U.maskEntries A e.1 e.2 := by
      intro e
      rw [U.maskEntries_apply A e]
      by_cases he : e ∈ A
      · rw [Set.indicator_of_mem he]
        have hz := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦
          sq_nonneg (U e.1 e.2 - V e.1 e.2)).mp hfit e he
        exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hz)).symm
      · rw [Set.indicator_of_notMem he, hout e he]
    -- Minimality against all other masks gives the fixed-cardinality exchange condition.
    have hVM : V = U.maskEntries A := by
      ext i j
      exact hentry (i, j)
    have hmax : ∀ B : Finset (row × col), B.card = A.card → ∑ e ∈ B, w e ≤ ∑ e ∈ A, w e := by
      intro B hB
      have hother := sqFrobeniusMask U B
      have hle' := hmin _ (feasible B (hB.trans hA))
      rw [hVM] at hle'
      dsimp only [w]
      linarith
    refine ⟨A, hA, ?_, fun e ↦ (hentry e).trans (U.maskEntries_apply A e)⟩
    intro a ha b hb
    exact sq_le_sq.mp ((Finset.sum_maximal_iff_forall_le_of_notMem w A).mp hmax a ha b hb)
  · -- A top-entry mask wins against every feasible competitor on its padded support.
    rintro ⟨A, hA, htop, hentry⟩
    have hVM : V = U.maskEntries A := by
      ext i j
      exact (hentry (i, j)).trans (U.maskEntries_apply A (i, j)).symm
    subst V
    refine ⟨feasible A hA, ?_⟩
    intro W hW
    obtain ⟨B, hB, hout⟩ := exists_paddedSupport hs hW
    have hmax := (Finset.sum_maximal_iff_forall_le_of_notMem w A).mpr
      (fun a ha b hb ↦ sq_le_sq.mpr (htop a ha b hb)) B (hB.trans hA.symm)
    have hmask := sqFrobeniusMask U A
    have hsplit := sqFrobeniusResidualSplit U W B hout
    have hn : 0 ≤ ∑ e ∈ B, (U e.1 e.2 - W e.1 e.2) ^ (2 : ℕ) :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [w] at hmax
    linarith

/-- A nonzero tie at the cutoff can give distinct minimizers:
either of the two entries of the all-ones row may be kept when `s = 1`. -/
theorem hardThresholding_not_subsingleton :
    ¬ (hardThresholding 1 (Matrix.of (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)))).Subsingleton := by
  -- Both singleton masks are optimal; their values at the first column differ.
  let U : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  have hs : 1 ≤ Fintype.card (Fin 1 × Fin 2) := by simp
  have hkeep (e : Fin 1 × Fin 2) : U.maskEntries {e} ∈ hardThresholding 1 U := by
    refine (mem_hardThresholding_iff_topEntries 1 U _ hs).mpr ⟨{e}, Finset.card_singleton _, ?_,
      U.maskEntries_apply {e}⟩
    intro a _ b _
    exact le_rfl
  intro h
  have heq := h (hkeep (0, 0)) (hkeep (0, 1))
  have hat := congrArg (fun V : Matrix (Fin 1) (Fin 2) ℝ ↦ V 0 0) heq
  rw [U.maskEntries_apply {(0, 0)} (0, 0), U.maskEntries_apply {(0, 1)} (0, 0)] at hat
  norm_num [U] at hat

end Matrix
