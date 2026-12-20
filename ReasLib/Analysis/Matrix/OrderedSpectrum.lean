/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import ReasLib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.FieldSimp
import ReasLib.Analysis.InnerProductSpace.Euclidean.DotProduct
public import ReasLib.LinearAlgebra.Matrix.Adjugate.Rank
public import ReasLib.Analysis.InnerProductSpace.EigenvalueComparison
import ReasLib.Algebra.Order.BigOperators.InitialSegment
public import Mathlib.Basic.NNReal.Basic

/-!
# Ordered Hermitian eigenvalues and Loewner comparison

A factorization of the characteristic polynomial determines the ordered
spectrum, including all repeated eigenvalues. The indexing type of the
matrix need not be ordered. Comparison of quadratic forms gives a
pointwise bound on the ordered eigenvalues and, for positive semidefinite
matrices, on the determinant.
-/

public section

namespace Matrix

open scoped ComplexOrder

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
  {A B : Matrix ι ι 𝕜} {m : ℕ}

theorem rank_eq_finrank_range_toEuclideanLin {κ : Type*} [Fintype κ]
    (A : Matrix κ ι 𝕜) :
    A.rank = Module.finrank 𝕜 A.toEuclideanLin.range :=
  Matrix.rank_eq_finrank_range_toLin A (PiLp.basisFun 2 𝕜 κ) (PiLp.basisFun 2 𝕜 ι)

theorem PosSemidef.eigenvalues₀_of_rank_eq_one
    [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hrank : A.rank = 1) :
    0 < hA.isHermitian.eigenvalues₀ 0 ∧
      ∀ i : Fin (Fintype.card ι), i ≠ 0 → hA.isHermitian.eigenvalues₀ i = 0 := by
  have hpos : A.toEuclideanLin.IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hA
  exact hpos.eigenvalues_of_finrank_range_eq_one finrank_euclideanSpace
    ((rank_eq_finrank_range_toEuclideanLin A).symm.trans hrank)

theorem PosSemidef.eigenvalues₀_pos_of_rank_eq_card
    {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hrank : A.rank = Fintype.card ι)
    (i : Fin (Fintype.card ι)) : 0 < hA.isHermitian.eigenvalues₀ i := by
  have hpos : A.toEuclideanLin.IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hA
  exact hpos.eigenvalues_pos_of_finrank_range_eq finrank_euclideanSpace
    ((rank_eq_finrank_range_toEuclideanLin A).symm.trans hrank) i

theorem IsHermitian.eigenvalues₀_eq_zero_of_rank_eq_zero
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hrank : A.rank = 0)
    (i : Fin (Fintype.card ι)) : hA.eigenvalues₀ i = 0 := by
  have hsym : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  exact hsym.eigenvalues_eq_zero_of_finrank_range_eq_zero finrank_euclideanSpace
    ((rank_eq_finrank_range_toEuclideanLin A).symm.trans hrank) i

/-- The trace with multiplicities in decreasing spectral order. -/
theorem IsHermitian.trace_eq_sum_eigenvalues₀ (hA : A.IsHermitian) :
    A.trace = ∑ i, (hA.eigenvalues₀ i : 𝕜) := by
  exact hA.trace_eq_sum_eigenvalues.trans
    ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm.sum_comp
      fun i => (hA.eigenvalues₀ i : 𝕜))

theorem PosSemidef.eigenvalues₀_nonneg (hA : A.PosSemidef) (i : Fin (Fintype.card ι)) :
    0 ≤ hA.isHermitian.eigenvalues₀ i := by
  simpa only [IsHermitian.eigenvalues, Equiv.symm_apply_apply] using
    hA.eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) i)

/-- The decreasing nonnegative spectrum, extended by zero beyond the dimension. -/
noncomputable def PosSemidef.orderedEigenvalue (hA : A.PosSemidef) (i : ℕ) : NNReal :=
  if hi : i < Fintype.card ι then
    (hA.isHermitian.eigenvalues₀ ⟨i, hi⟩).toNNReal
  else 0

theorem PosSemidef.orderedEigenvalue_antitone (hA : A.PosSemidef) :
    Antitone hA.orderedEigenvalue := by
  intro i j hij
  unfold orderedEigenvalue
  by_cases hj : j < Fintype.card ι
  · rw [dite_eq_left hj, dite_eq_left (hij.trans_lt hj)]
    exact Real.toNNReal_mono (hA.isHermitian.eigenvalues₀_antitone (show
      (⟨i, hij.trans_lt hj⟩ : Fin (Fintype.card ι)) ≤ ⟨j, hj⟩ from hij))
  · rw [dite_eq_right hj]
    exact zero_le

theorem PosSemidef.coe_orderedEigenvalue (hA : A.PosSemidef) (i : Fin (Fintype.card ι)) :
    (hA.orderedEigenvalue i : ℝ) = hA.isHermitian.eigenvalues₀ i := by
  rw [orderedEigenvalue, dite_eq_left i.isLt, Real.coe_toNNReal _ (hA.eigenvalues₀_nonneg _)]

theorem PosSemidef.trace_eq_sum_orderedEigenvalue (hA : A.PosSemidef) :
    A.trace = ∑ i ∈ Finset.range (Fintype.card ι), ((hA.orderedEigenvalue i : ℝ) : 𝕜) := by
  simp only [hA.isHermitian.trace_eq_sum_eigenvalues₀, Finset.sum_range, hA.coe_orderedEigenvalue]

/-- Every product of eigenvalues with distinct indices is bounded by the product
of the same number of largest eigenvalues. The dimension may be zero. -/
theorem PosSemidef.prod_le_prod_orderedEigenvalue (hA : A.PosSemidef) {d : ι → NNReal}
    (hd : ∀ i, (d i : ℝ) = hA.isHermitian.eigenvalues i) (s : Finset ι) :
    ∏ i ∈ s, d i ≤ ∏ i ∈ Finset.range s.card, hA.orderedEigenvalue i := by
  let e : ι ≃ Fin (Fintype.card ι) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have h i : d i = hA.orderedEigenvalue (e i) :=
    NNReal.eq ((hd i).trans (hA.coe_orderedEigenvalue (e i)).symm)
  have b := hA.orderedEigenvalue_antitone.prod_le_prod_range
    (s.map (e.toEmbedding.trans Fin.valEmbedding))
  rw [Finset.card_map, Finset.prod_map] at b
  simp only [h]
  exact b

section Real

variable {P : Matrix ι ι ℝ}

theorem real_quad_eq_inner (P : Matrix ι ι ℝ) (c : ι → ℝ) :
    ∑ i, ∑ j, c i * c j * P i j =
      inner ℝ (P.toEuclideanLin (WithLp.toLp 2 c)) (WithLp.toLp 2 c) := by
  rw [real_inner_comm, ← EuclideanSpace.star_dot_mulVec_eq_inner]
  simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Rayleigh lower bound in real matrix coordinates. -/
theorem IsHermitian.mul_sum_sq_le_quad (hP : P.IsHermitian)
    {r : ℝ} (hr : ∀ i, r ≤ hP.eigenvalues₀ i) (c : ι → ℝ) :
    r * ∑ i, c i ^ 2 ≤ ∑ i, ∑ j, c i * c j * P i j := by
  rw [real_quad_eq_inner, real_inner_comm]
  have h := (isSymmetric_toEuclideanLin_iff.mpr hP).mul_norm_sq_le_re_inner_apply
    finrank_euclideanSpace hr (WithLp.toLp 2 c)
  rw [EuclideanSpace.real_norm_sq_eq] at h
  exact h

/-- A real unit vector realizes each ordered eigenvalue as a quadratic form. -/
theorem IsHermitian.exists_sum_sq_eq_one_quad_eq (hP : P.IsHermitian)
    (i : Fin (Fintype.card ι)) :
    ∃ c : ι → ℝ, ∑ j, c j ^ 2 = 1 ∧ ∑ k, ∑ j, c k * c j * P k j = hP.eigenvalues₀ i := by
  obtain ⟨x, hx, he⟩ :=
    LinearMap.IsSymmetric.exists_norm_eq_one_re_inner_apply_eq_eigenvalue
      (isSymmetric_toEuclideanLin_iff.mpr hP) finrank_euclideanSpace i
  refine ⟨x.ofLp, ?_, ?_⟩
  · rw [← EuclideanSpace.real_norm_sq_eq, hx, one_pow]
  · rw [real_quad_eq_inner, real_inner_comm]
    exact he

end Real

theorem IsHermitian.eigenvalues₀_eq_of_charpoly_eq (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : A.charpoly = B.charpoly) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  simp_rw [← List.ofFn_inj, ← IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, h]

/-- Identify ordered eigenvalues from a factorization with real roots
already arranged in decreasing order. -/
theorem IsHermitian.eigenvalues₀_eq_of_charpoly_prod (hA : A.IsHermitian)
    (e : Fintype.card ι = m) {d : Fin m → ℝ} (hd : Antitone d)
    (h : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i : 𝕜))) :
    hA.eigenvalues₀ = fun j => d (Fin.cast e j) := by
  subst m
  have hs := hA.sort_roots_charpoly_eq_eigenvalues₀
  rw [h, Polynomial.roots_prod_X_sub_C_map] at hs
  simp_rw [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
    RCLike.ofReal_re, Multiset.coe_sort] at hs
  exact List.ofFn_inj.mp (hs.symm.trans
    (List.mergeSort_eq_self (r := (· ≥ ·)) hd.sortedGE_ofFn.pairwise))

theorem eigenvalues₀_diagonal_of_antitone {d : Fin m → ℝ} (hd : Antitone d) :
    (isHermitian_diagonal d).eigenvalues₀ =
      fun j => d (Fin.cast (Fintype.card_fin m) j) :=
  (isHermitian_diagonal d).eigenvalues₀_eq_of_charpoly_prod (Fintype.card_fin m) hd
    (charpoly_diagonal d)

/-- A fixed change of index from the eigenvector basis to decreasing order. -/
@[expose] noncomputable def eigenvaluePermutation (m : ℕ) : Equiv.Perm (Fin m) :=
  (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin m))

section Fin

variable {S : Matrix (Fin m) (Fin m) 𝕜}

/-- The decreasing spectrum of a matrix indexed by `Fin m`, indexed again by `Fin m`. -/
@[expose] noncomputable def IsHermitian.orderedEigenvalues (h : S.IsHermitian) : Fin m → ℝ :=
  fun i => h.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm i)

theorem IsHermitian.orderedEigenvalues_antitone (h : S.IsHermitian) :
    Antitone h.orderedEigenvalues :=
  fun _ _ hij => h.eigenvalues₀_antitone (by simpa using hij)

theorem IsHermitian.eigenvalues_eq_ordered_comp_perm (h : S.IsHermitian) :
    h.eigenvalues = h.orderedEigenvalues ∘ eigenvaluePermutation m := by
  ext i
  simp [IsHermitian.eigenvalues, IsHermitian.orderedEigenvalues, eigenvaluePermutation]

theorem orderedEigenvalues_diagonal_of_antitone {d : Fin m → ℝ} (hd : Antitone d) :
    (isHermitian_diagonal d).orderedEigenvalues = d := by
  ext i
  simp [IsHermitian.orderedEigenvalues, eigenvalues₀_diagonal_of_antitone hd]

end Fin

open Unitary

/-- Scaling by a nonnegative real preserves the decreasing order, even at zero. -/
theorem IsHermitian.eigenvalues₀_smul_of_nonneg (hA : A.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) (hcA : (c • A).IsHermitian) :
    hcA.eigenvalues₀ = c • hA.eigenvalues₀ := by
  have ho : Antitone (c • hA.eigenvalues₀) :=
    fun _ _ hij => mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hij) hc
  refine hcA.eigenvalues₀_eq_of_charpoly_prod rfl ho ?_
  conv_lhs => rw [hA.spectral_theorem, conjStarAlgAut_apply, ← Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.diagonal_smul, charpoly_conj_of_mul_eq_one (coe_star_mul_self _),
    charpoly_diagonal]
  rw [← (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm.prod_comp]
  simp [IsHermitian.eigenvalues]

/-- Choose a unitary basis change ordering the eigenvectors by a prescribed
enumeration of the indices. -/
theorem IsHermitian.exists_unitary_diagonalization (hA : A.IsHermitian)
    (e : ι ≃ Fin (Fintype.card ι)) :
    ∃ U : Matrix ι ι 𝕜, U * Uᴴ = 1 ∧
      Uᴴ * A * U = diagonal (fun i => (hA.eigenvalues₀ (e i) : 𝕜)) := by
  let σ := e.trans (Fintype.equivOfCardEq (Fintype.card_fin _))
  let V : Matrix ι ι 𝕜 := hA.eigenvectorUnitary
  refine ⟨V.submatrix id σ, ?_, ?_⟩
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
    exact coe_mul_star_self hA.eigenvectorUnitary
  · have hd : Vᴴ * A * V = diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      simpa only [conjStarAlgAut_star_apply, star_eq_conjTranspose] using
        hA.conjStarAlgAut_star_eigenvectorUnitary
    have hu := congrArg (fun M => M.submatrix σ σ) hd
    rw [submatrix_diagonal_equiv, submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id] at hu
    rw [conjTranspose_submatrix, hu]
    simp [Function.comp_def, IsHermitian.eigenvalues, σ]

/-- Orthogonal diagonalization with the diagonal in decreasing spectral order. -/
theorem IsHermitian.exists_orthogonal_diagonalization {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.IsHermitian) :
    ∃ O : Matrix (Fin m) (Fin m) ℝ, O * Oᵀ = 1 ∧
      Oᵀ * S * O = diagonal hS.orderedEigenvalues := by
  simpa using! hS.exists_unitary_diagonalization (finCongr (Fintype.card_fin m).symm)

/-- For Hermitian matrices, annihilation of the kernel by the adjugate
excludes exactly corank one. -/
theorem IsHermitian.ker_le_ker_adjugate_iff (h : A.IsHermitian) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker A.adjugate.mulVecLin ↔
      A.rank + 1 ≠ Fintype.card ι := by
  constructor
  · intro hk hr
    have hker : LinearMap.ker A.mulVecLin = ⊥ := by
      refine eq_bot_iff.mpr fun x hx => ?_
      by_contra hx0
      have he := Matrix.conjTranspose_adjugate_mulVec_ne_zero hr
        (show x ≠ 0 from hx0) (show A *ᵥ x = 0 from hx)
      rw [h.adjugate.eq] at he
      exact he (hk hx)
    have := (Matrix.mulVec_injective_iff_rank_eq_card A).mp
      (LinearMap.ker_eq_bot.mp hker)
    omega
  · exact fun hr _ hx => Matrix.adjugate_mulVec_eq_zero_of_rank_add_one_ne hr hx

/-- Spectral nullity, with multiplicities and no requirement that the
indexing type be linearly ordered. -/
theorem IsHermitian.card_zero_eigenvalues (hA : A.IsHermitian) :
    Fintype.card {i // hA.eigenvalues i = 0} = Fintype.card ι - A.rank := by
  rw [Fintype.card_zero_eq_card_sub_card_ne_zero, hA.rank_eq_card_non_zero_eigs]

/-- Diagonalization of the adjugate without assuming invertibility. -/
theorem IsHermitian.adjugate_eq_conj_diagonal (hA : A.IsHermitian) :
    A.adjugate = conjStarAlgAut 𝕜 _ hA.eigenvectorUnitary (diagonal fun i =>
      ∏ j ∈ Finset.univ.erase i, (hA.eigenvalues j : 𝕜)) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [conjStarAlgAut_apply, adjugate_conj_of_mul_eq_one (coe_mul_star_self _),
    adjugate_diagonal]
  rfl

theorem PosSemidef.adjugate (hA : A.PosSemidef) : A.adjugate.PosSemidef := by
  rw [hA.isHermitian.adjugate_eq_conj_diagonal, conjStarAlgAut_apply,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff isUnit_coe]
  exact PosSemidef.diagonal fun i => Finset.prod_nonneg fun j _ =>
    RCLike.ofReal_nonneg.mpr (hA.eigenvalues_nonneg j)

/-- When a positive semidefinite matrix has corank at most one, its adjugate
is positive on the kernel, so adding any natural power gives a positive
definite matrix. -/
theorem PosSemidef.posDef_pow_add_adjugate (hA : A.PosSemidef)
    (hr : Fintype.card ι ≤ A.rank + 1) (k : ℕ) : (A ^ k + A.adjugate).PosDef := by
  let hH := hA.isHermitian
  have hz : Fintype.card {i // hH.eigenvalues i = 0} ≤ 1 := by
    rw [hH.card_zero_eigenvalues]
    omega
  rw [hH.adjugate_eq_conj_diagonal]
  conv => arg 1; lhs; rw [hH.spectral_theorem, ← map_pow]
  rw [← map_add, conjStarAlgAut_apply, Matrix.IsUnit.posDef_star_right_conjugate_iff isUnit_coe,
    diagonal_pow, diagonal_add]
  apply PosDef.diagonal
  intro i
  simp only [Pi.pow_apply, Function.comp_apply]
  rcases (hA.eigenvalues_nonneg i).eq_or_lt with hi | hi
  · apply add_pos_of_nonneg_of_pos (pow_nonneg (RCLike.ofReal_nonneg.mpr hi.le) _)
    refine Finset.prod_pos fun j hj => RCLike.ofReal_pos.mpr ?_
    refine (hA.eigenvalues_nonneg j).lt_of_ne fun hj' => ?_
    exact (Finset.mem_erase.mp hj).1 (congrArg Subtype.val (Fintype.card_le_one_iff.mp hz
      ⟨j, hj'.symm⟩ ⟨i, hi.symm⟩))
  · exact add_pos_of_pos_of_nonneg (pow_pos (RCLike.ofReal_pos.mpr hi) _)
      (Finset.prod_nonneg fun j _ => RCLike.ofReal_nonneg.mpr (hA.eigenvalues_nonneg j))

/-- Monotonicity of the ordered eigenvalues in the Loewner order. -/
theorem IsHermitian.eigenvalues₀_le_of_sub_posSemidef (hA : A.IsHermitian)
    (hB : B.IsHermitian) (h : (B - A).PosSemidef) :
    hA.eigenvalues₀ ≤ hB.eigenvalues₀ := by
  intro i
  refine LinearMap.IsSymmetric.eigenvalues_le_of_re_inner_le_on_submodule
    (isSymmetric_toEuclideanLin_iff.mpr hA) (isSymmetric_toEuclideanLin_iff.mpr hB)
    finrank_euclideanSpace ⊤ i i (by simp) ?_
  intro x _
  simp only [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toLpLin, toLin'_apply]
  rw [dotProduct_comm, dotProduct_comm _ (star _)]
  simpa only [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] using
    h.re_dotProduct_nonneg x

/-- A perturbation of rank at most `i - j` shifts the ordered spectrum by at most
that many indices. The matrices need not be comparable in the Loewner order. -/
theorem IsHermitian.eigenvalues₀_le_of_rank_sub_le (hA : A.IsHermitian)
    (hB : B.IsHermitian) (i j : Fin (Fintype.card ι))
    (h : (A - B).rank + j.val ≤ i.val) : hA.eigenvalues₀ i ≤ hB.eigenvalues₀ j := by
  let T := (A - B).toEuclideanLin
  refine LinearMap.IsSymmetric.eigenvalues_le_of_re_inner_le_on_submodule
    (isSymmetric_toEuclideanLin_iff.mpr hA) (isSymmetric_toEuclideanLin_iff.mpr hB)
    finrank_euclideanSpace (LinearMap.ker T) i j ?_ ?_
  · have hd := T.finrank_range_add_finrank_ker
    have hr : (A - B).rank = Module.finrank 𝕜 (LinearMap.range T) :=
      rank_eq_finrank_range_toLin _ (EuclideanSpace.basisFun ι 𝕜).toBasis
        (EuclideanSpace.basisFun ι 𝕜).toBasis
    rw [← hr, finrank_euclideanSpace] at hd
    omega
  · intro x hx
    have he := LinearMap.mem_ker.mp hx
    rw [show T = A.toEuclideanLin - B.toEuclideanLin by exact map_sub _ _ _,
      LinearMap.sub_apply, sub_eq_zero] at he
    exact le_of_eq (congrArg (fun z ↦ RCLike.re (inner 𝕜 x z)) he)

theorem PosSemidef.norm_det_eq_prod_eigenvalues (hA : A.PosSemidef) :
    ‖A.det‖ = ∏ i, hA.isHermitian.eigenvalues i := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues, norm_prod]
  exact Finset.prod_congr rfl fun i _ ↦ RCLike.norm_of_nonneg (hA.eigenvalues_nonneg i)

/-- The determinant comparison does not require either matrix to be invertible. -/
theorem PosSemidef.norm_det_le_of_sub_posSemidef (hA : A.PosSemidef)
    (h : (B - A).PosSemidef) : ‖A.det‖ ≤ ‖B.det‖ := by
  have hB : B.PosSemidef := sub_add_cancel B A ▸ h.add hA
  rw [hA.norm_det_eq_prod_eigenvalues, hB.norm_det_eq_prod_eigenvalues]
  exact Finset.prod_le_prod₀ (fun i _ ↦ hA.eigenvalues_nonneg i) fun i _ ↦
    hA.isHermitian.eigenvalues₀_le_of_sub_posSemidef hB.isHermitian h
      ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)

/-- Cauchy–Schwarz inequality for determinants: if the real or complex block matrix with rows (P, A) and
(B, Q), all blocks square of the same size, is positive semidefinite, then |det A|² ≤ |det
P|·|det Q|. -/
lemma PosSemidef.norm_det_sq_le_of_fromBlocks
    {P Q B : Matrix ι ι 𝕜} (h : (fromBlocks P A B Q).PosSemidef) :
    ‖A.det‖ ^ 2 ≤ ‖P.det‖ * ‖Q.det‖ := by
  classical
  by_cases e : Q.det = 0
  simp [*, ← exists_mulVec_eq_zero_iff] at *
  obtain ⟨v, hv, he⟩ := e
  refine ⟨v, hv, ?_⟩
  simpa [fromBlocks_mulVec, *, dotProduct, funext_iff] using h.dotProduct_mulVec_zero_iff (x :=
    0 ⊕ᵥ v)
  have q : Q.PosDef := (h.submatrix .inr).posDef_iff_det_ne_zero.2 e
  let := q.isUnit.invertible
  simpa [field, mul_comm] using PosSemidef.norm_det_le_of_sub_posSemidef (.mul_mul_conjTranspose_same
    q.inv.posSemidef A) ((q.fromBlocks₂₂ P A).1 ((isHermitian_fromBlocks_iff.1 h.1).2.1 ▸ h))


theorem PosSemidef.det_le_of_sub_posSemidef {P Q : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hd : (Q - P).PosSemidef) : P.det ≤ Q.det := by
  have hQ' : Q.PosSemidef := sub_add_cancel Q P ▸ hd.add hP
  simpa only [Real.norm_eq_abs, abs_of_nonneg hP.det_nonneg, abs_of_nonneg hQ'.det_nonneg]
    using hP.norm_det_le_of_sub_posSemidef hd

/-- A pointwise comparison of real quadratic forms gives a determinant comparison. -/
theorem PosSemidef.det_le_of_dotProduct_mulVec_le {P Q : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (hQ : Q.IsHermitian)
    (h : ∀ x, x ⬝ᵥ P *ᵥ x ≤ x ⬝ᵥ Q *ᵥ x) : P.det ≤ Q.det := by
  have hd : (Q - P).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hQ.sub hP.isHermitian, fun x ↦ ?_⟩
    rw [sub_mulVec, dotProduct_sub, star_trivial, sub_nonneg]
    exact h x
  exact hP.det_le_of_sub_posSemidef hd

end Matrix
