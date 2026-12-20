/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.EReal
public import ReasLib.Optimization.Algorithms.BlockCoordinateDescent.SparseNMF
public import ReasLib.Optimization.Problems.MatrixFactorization.Sparse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import ReasLib.Analysis.Calculus.LSmooth.GradientBounds
import ReasLib.Analysis.KurdykaLojasiewicz.Isometry
import ReasLib.Analysis.Matrix.FrobeniusCoordinates
import ReasLib.Data.NNReal.Bounds
import ReasLib.Optimization.Algorithms.BlockCoordinateDescent.PALMConvergence
import ReasLib.Optimization.Problems.MatrixFactorization.Gradient
import ReasLib.Optimization.Problems.MatrixFactorization.Polynomial
import ReasLib.Optimization.Problems.TwoBlockObjective.Semialgebraic
import ReasLib.Set.Indicator
import ReasLib.Topology.Hamming

/-!
# Convergence of sparse nonnegative matrix factorization

The proximal alternating linearized minimization (PALM) steps for sparse
nonnegative matrix factorization are transferred to finite Euclidean coordinates
using the Frobenius isometries. The squared reconstruction loss and the indicators
of the nonnegative, support-constrained factor sets give a semialgebraic objective,
so the Kurdyka–Łojasiewicz convergence argument applies.

When the trajectory is bounded and both factor norms are uniformly bounded away
from zero, the Frobenius step lengths are summable from the second update onward
and the factors converge to a critical point of the constrained objective.
-/

public section

open scoped Matrix.Norms.Frobenius Topology BigOperators NNReal
open Filter Set Matrix

universe u v w

namespace NMF

/- The two blocks use Euclidean entry coordinates, and PALM finite length controls
   the sum of their step lengths through the norm on the lifted product. -/

/-- The Frobenius isometry identifies a matrix with its entries indexed by `Fin`. -/
private noncomputable def blockEquiv {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Matrix ι κ ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card (ι × κ))) :=
  frobeniusEuclidean.trans (.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (ι × κ)))

/-- The feasible matrices have nonnegative entries and support
cardinality at most `budget`. -/
private def sparseFeasible {ι κ : Type*} [Fintype ι] [Fintype κ] (budget : ℝ) :
    Set (Matrix ι κ ℝ) :=
  (Ici (0 : ℝ)).matrix ∩ {M | (hammingNorm (fun ij : ι × κ ↦ M ij.1 ij.2) : ℝ) ≤ budget}

/-- The absolute value of any matrix entry is bounded by the Frobenius norm. -/
private lemma norm_entry_le_frobenius {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (i : ι) (j : κ) : ‖A i j‖ ≤ ‖A‖ := by
  simpa only [Matrix.frobeniusEuclidean_apply, LinearIsometryEquiv.norm_map] using
    PiLp.norm_apply_le (Matrix.frobeniusEuclidean A) (i, j)

/-- A coordinate family of bounded support vanishes off some
finite set of the prescribed size. -/
private lemma hammingNormLe_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) (budget : ℝ) :
    (hammingNorm x : ℝ) ≤ budget ↔
      ∃ T : Finset ι, (T.card : ℝ) ≤ budget ∧ ∀ i ∉ T, x i = 0 := by
  classical
  -- Use the actual support in one direction and cardinality monotonicity in the other.
  constructor
  · intro hb
    refine ⟨Finset.univ.filter (fun i ↦ x i ≠ 0), hb, ?_⟩
    intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi
  · rintro ⟨T, hT, hz⟩
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hT
    intro i hi
    by_contra hOutside
    exact (Finset.mem_filter.mp hi).2 (hz i hOutside)

/-- Finitely many continuous real coordinates satisfy the
support-budget constraint on a closed set. -/
private lemma isClosed_hammingNormLe {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    (x : ι → E → ℝ) (hx : ∀ i, Continuous (x i)) (budget : ℝ) :
    IsClosed {p | (hammingNorm (fun i ↦ x i p) : ℝ) ≤ budget} := by
  exact (hammingNorm_lowerSemicontinuous.comp (continuous_pi hx)).isClosed_preimage budget

/-- A nonempty closed set has a proper, lower semicontinuous,
nonnegative extended-real indicator. -/
private lemma closedIndicatorSpec {E : Type*} [TopologicalSpace E] {S : Set E}
    (hc : IsClosed S) (hn : S.Nonempty) :
    WithTop.IsProper S.indicatorTop ∧ LowerSemicontinuous S.indicatorTop ∧
      ∀ x, 0 ≤ S.indicatorTop x := by
  -- The only sublevels are the empty set, the feasible set, and the whole space.
  obtain ⟨x, hx⟩ := hn
  refine ⟨⟨x, ?_⟩, lowerSemicontinuous_iff_isClosed_preimage.mpr ?_, S.indicatorTop_nonneg⟩
  · rw [indicatorTop_of_mem _ _ hx]
    exact WithTop.coe_lt_top (0 : ℝ)
  · intro a
    by_cases ht : a = ⊤
    · subst a
      simpa only [Iic_top, preimage_univ] using (isClosed_univ : IsClosed (univ : Set E))
    by_cases h0 : 0 ≤ a
    · suffices heq : S.indicatorTop ⁻¹' Iic a = S by rwa [heq]
      ext p
      by_cases hp : p ∈ S
      · simp only [mem_preimage, mem_Iic, indicatorTop_of_mem _ _ hp, h0, hp]
      · simp only [mem_preimage, mem_Iic, indicatorTop_of_notMem _ _ hp, top_le_iff, ht, hp]
    · suffices heq : S.indicatorTop ⁻¹' Iic a = ∅ by
        rw [heq]
        exact isClosed_empty
      exact Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ h0 ((S.indicatorTop_nonneg p).trans hp)

/-- The feasible-set indicator in block coordinates. -/
private noncomputable def blockPenalty {ι κ : Type*} [Fintype ι] [Fintype κ]
    (budget : ℝ) (p : EuclideanSpace ℝ (Fin (Fintype.card (ι × κ)))) : WithTop ℝ :=
  (sparseFeasible budget).indicatorTop (blockEquiv.symm p : Matrix ι κ ℝ)

/-- The sparse block penalty is proper, lower semicontinuous,
and nonnegative for a nonnegative budget. -/
private lemma sparseBlockPenaltySpec {ι κ : Type*} [Fintype ι] [Fintype κ]
    {budget : ℝ} (hb : 0 ≤ budget) :
    WithTop.IsProper (blockPenalty (ι := ι) (κ := κ) budget) ∧
      LowerSemicontinuous (blockPenalty (ι := ι) (κ := κ) budget) ∧
      ∀ p, 0 ≤ blockPenalty (ι := ι) (κ := κ) budget p := by
  let e : Matrix ι κ ℝ ≃ₗᵢ[ℝ] _ := blockEquiv
  let S := e.symm ⁻¹' sparseFeasible budget
  -- Entry evaluations of a decoded matrix are continuous by the Frobenius norm bound.
  have hentry (ij : ι × κ) : Continuous (fun p ↦ (e.symm p) ij.1 ij.2) := by
    refine (LipschitzWith.continuous (K := 1) ?_)
    refine lipschitzWith_iff_dist_le_mul.mpr fun p q ↦ ?_
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul, ← Matrix.sub_apply,
      ← map_sub, ← e.symm.norm_map (p - q)] using
      norm_entry_le_frobenius (e.symm (p - q)) ij.1 ij.2
  have hS : IsClosed S := by
    have hcone : IsClosed {p | ∀ i j, 0 ≤ (e.symm p) i j} := by
      simpa only [ofPred_forall] using (isClosed_iInter fun i : ι ↦ isClosed_iInter fun j : κ ↦
        isClosed_le continuous_const (hentry (i, j)))
    exact hcone.inter (isClosed_hammingNormLe _ hentry budget)
  have hzero : (0 : Matrix ι κ ℝ) ∈ sparseFeasible budget := by
    refine ⟨fun i j ↦ (show (0 : ℝ) ≤ 0 from le_rfl), ?_⟩
    simpa only [mem_ofPred_eq, Matrix.zero_apply, ← Pi.zero_def, hammingNorm_zero, Nat.cast_zero]
      using hb
  have h0 : 0 ∈ S := by
    simpa only [S, mem_preimage, map_zero] using hzero
  have heq : S.indicatorTop = blockPenalty (ι := ι) (κ := κ) budget := by
    funext p
    by_cases hp : p ∈ S
    · exact (indicatorTop_of_mem S p hp).trans (indicatorTop_of_mem _ _ hp).symm
    · exact (indicatorTop_of_notMem S p hp).trans (indicatorTop_of_notMem _ _ hp).symm
  rw [← heq]
  exact closedIndicatorSpec hS ⟨0, h0⟩

/-- A uniform positive lower bound and finite upper bound
on matrix norms give uniform positive intervals for their Gram moduli. -/
private lemma gramModuliBounded {ι κ : Type*} [Fintype ι] [Fintype κ] (M : ℕ → Matrix ι κ ℝ)
    {ε R : ℝ} (hε : 0 < ε) (hM : ∀ k, ε ≤ ‖M k‖ ∧ ‖M k‖ ≤ R) :
    NNReal.HasPositiveIntervalBounds (fun k ↦ ‖M k * (M k).transpose‖₊) := by
  -- Divide the squared norm floor by the row dimension plus one.
  let n : ℝ := Fintype.card ι
  have hn : 0 < n + 1 := by positivity
  let a : ℝ≥0 := ⟨ε ^ 2 / (n + 1), (div_pos (sq_pos_of_pos hε) hn).le⟩
  refine (NNReal.hasPositiveIntervalBounds_iff _).mpr ⟨a, ⟨R ^ 2, sq_nonneg R⟩,
    div_pos (sq_pos_of_pos hε) hn, fun k ↦ ?_⟩
  constructor
  · apply NNReal.coe_le_coe.mp
    refine (div_le_iff₀ hn).mpr ?_
    calc
      ε ^ 2 ≤ ‖M k‖ ^ 2 := pow_le_pow_left₀ hε.le (hM k).1 _
      _ ≤ ‖M k * (M k).transpose‖ * (n + 1) := by
        rw [mul_comm]
        exact Matrix.frobenius_norm_sq_le_card_succ_mul_gram (M k)
  · apply NNReal.coe_le_coe.mp
    calc
      ‖M k * (M k).transpose‖ ≤ ‖M k‖ ^ 2 := Matrix.frobenius_norm_gram_le_sq (M k)
      _ ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM k).2 _

/-- Isometric linear coordinates carry a gradient to the
gradient of the pullback along the inverse coordinates. -/
private lemma gradient_comp_symm {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℝ] F) {f : E → ℝ} {g x : E} (hf : HasGradientAt f g x) :
    HasGradientAt (f ∘ e.symm) (e g) (e x) := by
  -- The chain rule precomposes the derivative by the inverse isometry.
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  have hpair : InnerProductSpace.toDual ℝ F (e g) =
      (InnerProductSpace.toDual ℝ E g).comp
        e.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    ext b
    simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [← e.apply_symm_apply b, e.inner_map_map, e.symm_apply_apply]
  rw [hpair]
  have hAt : HasFDerivAt f (InnerProductSpace.toDual ℝ E g) (e.symm (e x)) := by simpa only [e.symm_apply_apply] using hf
  exact hAt.comp (e x) e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt

variable {rows rank cols : Type*} [Fintype rows] [Fintype rank] [Fintype cols]

/-- Decode the two Euclidean blocks into a pair of factors. -/
private noncomputable def blocksDecode :
    EuclideanSpace ℝ (Fin (Fintype.card (rows × rank))) ×
      EuclideanSpace ℝ (Fin (Fintype.card (rank × cols))) →
      Matrix rows rank ℝ × Matrix rank cols ℝ :=
  Prod.map blockEquiv.symm blockEquiv.symm

/-- Encode a pair of factors in the Euclidean blocks of PALM. -/
private noncomputable def blocksEncode : Matrix rows rank ℝ × Matrix rank cols ℝ →
    EuclideanSpace ℝ (Fin (Fintype.card (rows × rank))) ×
      EuclideanSpace ℝ (Fin (Fintype.card (rank × cols))) :=
  Prod.map blockEquiv blockEquiv

/-- Decoding recovers the original factors. -/
private lemma blocksDecode_encode (p : Matrix rows rank ℝ × Matrix rank cols ℝ) :
    blocksDecode (blocksEncode p) = p := by
  -- Cancel the two coordinate maps separately.
  rcases p with ⟨X, Y⟩
  exact Prod.ext (blockEquiv.symm_apply_apply X) (blockEquiv.symm_apply_apply Y)

/-- The coupling in block coordinates is the decoded matrix loss. -/
private noncomputable def encodedLoss (A : Matrix rows cols ℝ) (p :
    EuclideanSpace ℝ (Fin (Fintype.card (rows × rank))) ×
      EuclideanSpace ℝ (Fin (Fintype.card (rank × cols)))) : ℝ :=
  loss A (blocksDecode p).1 (blocksDecode p).2

/-- Matrix entries in the finite Euclidean block coordinates. -/
private lemma blockEquiv_symm_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : EuclideanSpace ℝ (Fin (Fintype.card (ι × κ)))) (i : ι) (j : κ) :
    blockEquiv.symm p i j = p (Fintype.equivFin (ι × κ) (i, j)) := by
  -- Undo the reindexing and read the entry of the Frobenius coordinate vector.
  simp only [blockEquiv, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    Matrix.frobeniusEuclidean_symm_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
    LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_symm]

/-- The coupling is smooth jointly in both blocks. -/
private lemma encodedLoss_contDiff (A : Matrix rows cols ℝ) (order : WithTop ℕ∞) :
    ContDiff ℝ order (encodedLoss (rank := rank) A) := by
  classical
  -- In the entry coordinates the loss is a finite sum of squared polynomial residuals.
  unfold encodedLoss
  simp only [blocksDecode, Prod.map_fst, Prod.map_snd, loss_def, Matrix.frobenius_norm_sq_eq_sum_sq,
    Matrix.mul_apply, Matrix.sub_apply, blockEquiv_symm_apply]
  have hProj (i : Fin (Fintype.card (rows × rank))) :
      ContDiff ℝ order (fun p : EuclideanSpace ℝ (Fin (Fintype.card (rows × rank))) ↦ p i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hProj' (i : Fin (Fintype.card (rank × cols))) :
      ContDiff ℝ order (fun p : EuclideanSpace ℝ (Fin (Fintype.card (rank × cols))) ↦ p i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  fun_prop (disch := assumption)

/-- The encoded gradient in the left block is the matrix
gradient expressed in the same coordinates as the iterate. -/
private lemma encodedLeftGradient (A : Matrix rows cols ℝ)
    (x : EuclideanSpace ℝ (Fin (Fintype.card (rows × rank))))
    (y : EuclideanSpace ℝ (Fin (Fintype.card (rank × cols)))) :
    gradient (fun a ↦ encodedLoss (rank := rank) A (a, y)) x =
      blockEquiv (leftGradient A (blockEquiv.symm x) (blockEquiv.symm y)) := by
  -- Transport the gradient of the frozen matrix slice to finite coordinates.
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (rows × rank))
  have h := gradient_comp_symm e
    (hasLeftGradient A (blockEquiv.symm y) (e.symm x))
  rw [e.apply_symm_apply] at h
  exact h.gradient

/-- The encoded gradient in the right block is the matrix
gradient expressed in the same coordinates as the iterate. -/
private lemma encodedRightGradient (A : Matrix rows cols ℝ)
    (x : EuclideanSpace ℝ (Fin (Fintype.card (rows × rank))))
    (y : EuclideanSpace ℝ (Fin (Fintype.card (rank × cols)))) :
    gradient (fun b ↦ encodedLoss (rank := rank) A (x, b)) y =
      blockEquiv (rightGradient A (blockEquiv.symm x) (blockEquiv.symm y)) := by
  -- Transport the gradient of the frozen matrix slice to finite coordinates.
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (rank × cols))
  have h := gradient_comp_symm e
    (hasRightGradient A (blockEquiv.symm x) (e.symm y))
  rw [e.apply_symm_apply] at h
  exact h.gradient

/-- Proximal minimizers transfer along a linear isometric equivalence. -/
private lemma mem_prox_comp_symm {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) {σ : E → WithTop ℝ}
    {t : ℝ} {x u : E} (hu : u ∈ Moreau.prox σ t x) :
    e u ∈ Moreau.prox (σ ∘ e.symm) t (e x) := by
  -- Reindex the comparison with every candidate and preserve the quadratic norm term.
  simp only [Moreau.mem_prox_iff, isMinOn_univ_iff] at hu ⊢
  intro q
  obtain ⟨v, rfl⟩ := e.surjective q
  simpa only [Moreau.objective_apply, Function.comp_apply, e.symm_apply_apply, ← map_sub,
    e.norm_map] using hu v

/-- A thresholding step gives an encoded proximal minimizer
at the corresponding gradient-shifted input. -/
private lemma encodedSparseProx {ι κ : Type*} [Fintype ι] [Fintype κ]
    {budget t : ℝ} (hb : 0 ≤ budget) (ht : 0 < t) {X G Y : Matrix ι κ ℝ}
    (h : Y ∈ Matrix.hardThresholding (Nat.floor budget) (X - t⁻¹ • G).projNonneg) :
    blockEquiv Y ∈ Moreau.prox (blockPenalty (ι := ι) (κ := κ) budget) t
      (blockEquiv X - t⁻¹ • blockEquiv G) := by
  -- Identify the matrix prox and move it along the isometry.
  let input := X - t⁻¹ • G
  have hprox : Y ∈ Moreau.prox (sparseFeasible budget).indicatorTop t input := by
    rw [sparseFeasible, funext (Set.indicatorTop_inter_eq_add _ _),
      Matrix.proxNonnegSparse_eq_hardThreshold budget hb input t ht]
    exact h
  let e : Matrix ι κ ℝ ≃ₗᵢ[ℝ] _ := blockEquiv
  have hInput : e input = e X - t⁻¹ • e G := by
    simp only [input, map_sub, map_smul]
  have hEncoded := mem_prox_comp_symm e hprox
  rw [hInput] at hEncoded
  exact hEncoded

/-- The modulus of the left slice at the decoded right block. -/
private noncomputable def leftModulus (y : EuclideanSpace ℝ (Fin (Fintype.card (rank × cols)))) :
    ℝ≥0 :=
  let Y : Matrix rank cols ℝ := blockEquiv.symm y
  ‖Y * Y.transpose‖₊

/-- The modulus of the right slice at the decoded left block. -/
private noncomputable def rightModulus (x : EuclideanSpace ℝ (Fin (Fintype.card (rows × rank)))) :
    ℝ≥0 :=
  let X : Matrix rows rank ℝ := blockEquiv.symm x
  ‖X * X.transpose‖₊

/-- The left modulus at the encoding of a matrix is its Gram norm. -/
private lemma leftModulus_encode (Y : Matrix rank cols ℝ) :
    leftModulus (rank := rank) (cols := cols) (blockEquiv Y) = ‖Y * Y.transpose‖₊ := by
  -- Decode the factor before taking its Gram norm.
  simp only [leftModulus, LinearIsometryEquiv.symm_apply_apply]

/-- The right modulus at the encoding of a matrix is its Gram norm. -/
private lemma rightModulus_encode (X : Matrix rows rank ℝ) :
    rightModulus (rows := rows) (rank := rank) (blockEquiv X) = ‖X * X.transpose‖₊ := by
  -- Decode the factor before taking its Gram norm.
  simp only [rightModulus, LinearIsometryEquiv.symm_apply_apply]

/-- The encoded trajectory is a PALM run with the prescribed
block penalties and Gram moduli. -/
private lemma isPALMRunOfSparseRun (A : Matrix rows cols ℝ) (α β γ₁ γ₂ : ℝ)
    {z : ℕ → Matrix rows rank ℝ × Matrix rank cols ℝ}
    (hz : IsSparseRun A α β γ₁ γ₂ z) :
    PALM.IsRun (blockPenalty (ι := rows) (κ := rank) α)
      (blockPenalty (ι := rank) (κ := cols) β) (encodedLoss (rank := rank) A)
      (leftModulus (rank := rank) (cols := cols)) (rightModulus (rows := rows) (rank := rank))
      γ₁ γ₂ (blocksEncode (z 0)) (blocksEncode ∘ z) := by
  -- Check each proximal update in order, using the new first block in the second update.
  refine (PALM.isRun_iff_step ..).mpr ⟨rfl, fun k ↦ (PALM.mem_step_iff ..).mpr ?_⟩
  obtain ⟨⟨hα, _, hc, hX⟩, ⟨hβ, _, hd, hY⟩⟩ :=
    (NMF.mem_sparseStep_iff_hardThresholding A α β γ₁ γ₂ _ _).mp (((isSparseRun_iff ..).mp hz).2 k)
  simp only [Function.comp_apply, blocksEncode, Prod.map_fst, Prod.map_snd,
    leftModulus_encode, rightModulus_encode, coe_nnnorm, encodedLeftGradient, encodedRightGradient,
    LinearIsometryEquiv.symm_apply_apply]
  exact ⟨⟨hc, encodedSparseProx hα hc hX⟩, ⟨hd, encodedSparseProx hβ hd hY⟩⟩

/-- Both frozen slices have Lipschitz gradients with the
Gram moduli used in the iteration. -/
private lemma encodedSliceLipschitz (A : Matrix rows cols ℝ) :
    ReasLib.SliceHasLipschitzGradient (fun y x ↦ encodedLoss (rank := rank) A (x, y))
        (leftModulus (rank := rank) (cols := cols)) ∧
      ReasLib.SliceHasLipschitzGradient (fun x y ↦ encodedLoss (rank := rank) A (x, y))
        (rightModulus (rows := rows) (rank := rank)) := by
  -- After decoding, differences of gradients are multiplication by the frozen Gram matrix.
  constructor
  · refine (ReasLib.sliceHasLipschitzGradient_iff ..).mpr fun y ↦ ⟨?_, ?_⟩
    · exact (encodedLoss_contDiff A 1).comp (contDiff_id.prodMk contDiff_const)
    · intro x₁ x₂
      let X₁ : Matrix rows rank ℝ := blockEquiv.symm x₁
      let X₂ : Matrix rows rank ℝ := blockEquiv.symm x₂
      let Y : Matrix rank cols ℝ := blockEquiv.symm y
      rw [encodedLeftGradient, encodedLeftGradient, ← map_sub, LinearIsometryEquiv.norm_map]
      calc
        ‖leftGradient A X₁ Y - leftGradient A X₂ Y‖ =
            ‖(X₁ - X₂) * (Y * Y.transpose)‖ := by
          simp only [leftGradient_def, ← Matrix.sub_mul, sub_sub_sub_cancel_right,
            Matrix.mul_assoc]
        _ ≤ ‖X₁ - X₂‖ * ‖Y * Y.transpose‖ := Matrix.frobenius_norm_mul _ _
        _ = _ := by
          simp only [X₁, X₂, Y, ← map_sub, LinearIsometryEquiv.norm_map, leftModulus,
            coe_nnnorm, mul_comm]
  · refine (ReasLib.sliceHasLipschitzGradient_iff ..).mpr fun x ↦ ⟨?_, ?_⟩
    · exact (encodedLoss_contDiff A 1).comp (contDiff_const.prodMk contDiff_id)
    · intro y₁ y₂
      let X : Matrix rows rank ℝ := blockEquiv.symm x
      let Y₁ : Matrix rank cols ℝ := blockEquiv.symm y₁
      let Y₂ : Matrix rank cols ℝ := blockEquiv.symm y₂
      rw [encodedRightGradient, encodedRightGradient, ← map_sub, LinearIsometryEquiv.norm_map]
      calc
        ‖rightGradient A X Y₁ - rightGradient A X Y₂‖ =
            ‖(X.transpose * X) * (Y₁ - Y₂)‖ := by
          simp only [rightGradient_def, ← Matrix.mul_sub, sub_sub_sub_cancel_right,
            Matrix.mul_assoc]
        _ ≤ ‖X.transpose * X‖ * ‖Y₁ - Y₂‖ := Matrix.frobenius_norm_mul _ _
        _ = _ := by
          rw [← Matrix.frobenius_norm_mul_transpose_eq_transpose_mul X]
          simp only [X, Y₁, Y₂, ← map_sub, LinearIsometryEquiv.norm_map, rightModulus,
            coe_nnnorm]

/-- Euclidean coordinates for the sum of the two blocks,
obtained by undoing the finite reindexings and joining the coordinates. -/
private noncomputable def joinedCoordinates :
    WithLp 2 (EuclideanSpace ℝ (Fin (Fintype.card (rows × rank))) ×
      EuclideanSpace ℝ (Fin (Fintype.card (rank × cols)))) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ ((rows × rank) ⊕ (rank × cols)) :=
  ((.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (rows × rank)).symm :
      EuclideanSpace ℝ (Fin (Fintype.card (rows × rank))) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (rows × rank)).withLpProdCongr 2
    (.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin (rank × cols)).symm)).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : (rows × rank) ⊕ (rank × cols) ↦ ℝ)).symm

/-- Splitting the joined vector gives the same factors as
decoding the two blocks separately. -/
private lemma joinedCoordinates_decode (p : WithLp 2
    (EuclideanSpace ℝ (Fin (Fintype.card (rows × rank))) ×
      EuclideanSpace ℝ (Fin (Fintype.card (rank × cols))))) :
    (factorEquiv (joinedCoordinates p).ofLp : Matrix rows rank ℝ × Matrix rank cols ℝ) =
      blocksDecode p.ofLp := by
  -- In each block both sides read the identical reindexed entry.
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_)
  · change joinedCoordinates p (.inl (i, j)) = blockEquiv.symm p.ofLp.1 i j
    rw [blockEquiv_symm_apply]
    rfl
  · change joinedCoordinates p (.inr (i, j)) = blockEquiv.symm p.ofLp.2 i j
    rw [blockEquiv_symm_apply]
    rfl

/-- The lifted PALM objective is the sparse factorization
objective in joined coordinates. -/
private lemma encodedSparseObjective_eq (A : Matrix rows cols ℝ) (α β : ℝ) :
    PALM.objective (blockPenalty (ι := rows) (κ := rank) α)
        (blockPenalty (ι := rank) (κ := cols) β) (encodedLoss (rank := rank) A) ∘ WithLp.ofLp =
      (fun p : EuclideanSpace ℝ ((rows × rank) ⊕ (rank × cols)) ↦
        constrainedObjective A α β (factorEquiv p.ofLp)) ∘ joinedCoordinates := by
  -- After the common decoding, the two penalties and the loss are the same terms.
  funext p
  simp only [Function.comp_apply, joinedCoordinates_decode]
  exact rfl

/-- The lifted block objective is KL whenever the joined
factorization objective is KL. -/
private lemma encodedSparseObjective_isKL (A : Matrix rows cols ℝ) (α β : ℝ)
    (hKL : KurdykaLojasiewicz.IsKL
      (fun p : EuclideanSpace ℝ ((rows × rank) ⊕ (rank × cols)) ↦
        constrainedObjective A α β (factorEquiv p.ofLp))) :
    KurdykaLojasiewicz.IsKL
      (PALM.objective (blockPenalty (ι := rows) (κ := rank) α)
        (blockPenalty (ι := rank) (κ := cols) β) (encodedLoss (rank := rank) A) ∘
        (WithLp.ofLp : WithLp 2 _ → _)) := by
  -- Apply the isometry invariance to the exact comparison of the two objectives.
  rw [encodedSparseObjective_eq A α β]
  exact (KurdykaLojasiewicz.isKL_comp_linearIsometryEquiv_iff
    (joinedCoordinates (rows := rows) (rank := rank) (cols := cols)) _).mpr hKL

/-- A sparse run uses nonnegative budgets and overrelaxed coefficients. -/
private lemma sparseRun_parameters {A : Matrix rows cols ℝ} {α β γ₁ γ₂ : ℝ}
    {z : ℕ → Matrix rows rank ℝ × Matrix rank cols ℝ} (hz : IsSparseRun A α β γ₁ γ₂ z) :
    0 ≤ α ∧ 0 ≤ β ∧ 1 < γ₁ ∧ 1 < γ₂ := by
  -- These are the fixed parameter tests of any legal step, including the first.
  obtain ⟨⟨hα, hγ₁, _, _⟩, ⟨hβ, hγ₂, _, _⟩⟩ :=
    (NMF.mem_sparseStep_iff_hardThresholding A α β γ₁ γ₂ _ _).mp (((isSparseRun_iff ..).mp hz).2 0)
  exact ⟨hα, hβ, hγ₁, hγ₂⟩

/-- A bounded sparse run has finite length and converges to
a critical point when its constrained objective has the KL property. -/
private lemma sparseRunConvergenceOfKL (A : Matrix rows cols ℝ) (α β γ₁ γ₂ : ℝ)
    (z : ℕ → Matrix rows rank ℝ × Matrix rank cols ℝ)
    (hRun : IsSparseRun A α β γ₁ γ₂ z) (hBounded : Bornology.IsBounded (range z))
    (hAway : ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, ε ≤ ‖(z k).1‖ ∧ ε ≤ ‖(z k).2‖)
    (hKL : KurdykaLojasiewicz.IsKL
      (fun p : EuclideanSpace ℝ ((rows × rank) ⊕ (rank × cols)) ↦
        constrainedObjective A α β (factorEquiv p.ofLp))) :
    Summable (fun k ↦ ‖(z (k + 2)).1 - (z (k + 1)).1‖ + ‖(z (k + 2)).2 - (z (k + 1)).2‖) ∧
      ∃ limit, Tendsto z atTop (𝓝 limit) ∧
        WithLp.toLp 2 (factorEquiv.symm limit) ∈ Subdifferential.criticalSet
          (fun p : EuclideanSpace ℝ ((rows × rank) ⊕ (rank × cols)) ↦
            WithBot.some (constrainedObjective A α β (factorEquiv p.ofLp))) := by
  -- The block penalties and the loss are nonnegative, and the penalties are proper and closed.
  obtain ⟨hα, hβ, hγ₁, hγ₂⟩ := sparseRun_parameters hRun
  obtain ⟨hfProper, hfLsc, hfNonneg⟩ := sparseBlockPenaltySpec (ι := rows) (κ := rank) hα
  obtain ⟨hgProper, hgLsc, hgNonneg⟩ := sparseBlockPenaltySpec (ι := rank) (κ := cols) hβ
  let f := blockPenalty (ι := rows) (κ := rank) α
  let g := blockPenalty (ι := rank) (κ := cols) β
  let H := encodedLoss (rank := rank) A
  let w := blocksEncode ∘ z
  have hBelow : BddBelow (range (PALM.objective f g H)) := by
    refine ⟨0, forall_mem_range.mpr fun ⟨x, y⟩ ↦ ?_⟩
    rw [PALM.objective_apply]
    refine add_nonneg (add_nonneg (hfNonneg x) (hgNonneg y)) (WithTop.coe_le_coe.mpr ?_)
    simp only [H, encodedLoss, loss_def]
    positivity
  -- The factor norm bounds give positive modulus intervals and bounded encoded iterates.
  obtain ⟨ε, hε, hNorms⟩ := hAway
  obtain ⟨R, hR⟩ := hBounded.exists_norm_le
  have hUpper k := hR (z k) (mem_range_self k)
  have hModuliX : NNReal.HasPositiveIntervalBounds
      (fun k ↦ leftModulus (rank := rank) (cols := cols) (w k).2) := by
    simpa only [w, Function.comp_apply, blocksEncode, Prod.map_snd, leftModulus_encode] using
      gramModuliBounded (fun k ↦ (z k).2) hε
        (fun k ↦ ⟨(hNorms k).2, (le_max_right _ _).trans (hUpper k)⟩)
  have hModuliY : NNReal.HasPositiveIntervalBounds
      (fun k ↦ rightModulus (rows := rows) (rank := rank) (w k).1) := by
    simpa only [w, Function.comp_apply, blocksEncode, Prod.map_fst, rightModulus_encode] using
      gramModuliBounded (fun k ↦ (z k).1) hε
        (fun k ↦ ⟨(hNorms k).1, (le_max_left _ _).trans (hUpper k)⟩)
  have hwBounded : Bornology.IsBounded (range w) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨R, forall_mem_range.mpr fun k ↦ ?_⟩
    simpa only [w, Function.comp_apply, blocksEncode, Prod.norm_def, Prod.map_fst,
      Prod.map_snd, LinearIsometryEquiv.norm_map] using hUpper k
  -- Lift the coupling and the objective to the Hilbert product for PALM convergence.
  have hJoint : ReasLib.HasLipschitzGradientOnBounded (H ∘ (WithLp.ofLp : WithLp 2 _ → _)) := by
    let forget := WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin (Fintype.card (rows × rank))))
      (EuclideanSpace ℝ (Fin (Fintype.card (rank × cols))))
    exact ReasLib.HasLipschitzGradientOnBounded.of_contDiff
      ((encodedLoss_contDiff A 2).comp forget.contDiff)
  have hKL' : KurdykaLojasiewicz.IsKL
      (PALM.objective f g H ∘ (WithLp.ofLp : WithLp 2 _ → _)) :=
    encodedSparseObjective_isKL A α β hKL
  obtain ⟨hSliceX, hSliceY⟩ := encodedSliceLipschitz (rank := rank) A
  have hPALM := isPALMRunOfSparseRun A α β γ₁ γ₂ hRun
  have hfBelow : BddBelow (range f) := ⟨0, forall_mem_range.mpr hfNonneg⟩
  have hgBelow : BddBelow (range g) := ⟨0, forall_mem_range.mpr hgNonneg⟩
  have hH : ContDiff ℝ 1 H := encodedLoss_contDiff A 1
  constructor
  · -- Each matrix increment is at most the lifted product increment by isometry.
    have hLength := PALM.summable_step_norm hfProper hfLsc hgProper hgLsc hH hBelow hfBelow
      hgBelow hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂ hPALM hwBounded hKL'
    refine (hLength.mul_left 2).of_nonneg_of_le (fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun k ↦ ?_)
    let step := WithLp.toLp 2 (w (k + 2) - w (k + 1))
    have hStep := add_le_add (WithLp.norm_fst_le _ step) (WithLp.norm_snd_le _ step)
    simpa only [step, WithLp.toLp_fst, WithLp.toLp_snd, Prod.fst_sub, Prod.snd_sub, w,
      Function.comp_apply, blocksEncode, Prod.map_fst, Prod.map_snd, ← map_sub,
      LinearIsometryEquiv.norm_map, two_mul] using hStep
  · -- Decode the PALM limit and transport its zero subgradient to joined coordinates.
    obtain ⟨p, hp, hCrit⟩ := PALM.tendsto_critical hfProper hfLsc hgProper hgLsc hH hBelow hfBelow
      hgBelow hSliceX hSliceY hModuliX hModuliY hJoint hγ₁ hγ₂ hPALM hwBounded hKL'
    have hDecode : Continuous (blocksDecode : _ → Matrix rows rank ℝ × Matrix rank cols ℝ) :=
      (blockEquiv.symm.continuous.comp continuous_fst).prodMk
        (blockEquiv.symm.continuous.comp continuous_snd)
    refine ⟨blocksDecode p, ?_, ?_⟩
    · simpa only [Function.comp_def, w, blocksDecode_encode] using
        (hDecode.tendsto p).comp hp
    · have hDecodeEq := joinedCoordinates_decode (WithLp.toLp 2 p)
      have hPoint : WithLp.toLp 2 (factorEquiv.symm (blocksDecode p)) =
          joinedCoordinates (WithLp.toLp 2 p) := by
        rw [← WithLp.ofLp_toLp 2 p, ← hDecodeEq, Equiv.symm_apply_apply, WithLp.toLp_ofLp]
      rw [hPoint]
      refine Subdifferential.mem_criticalSet_iff.mpr ?_
      have hSubgrad := Subdifferential.mem_criticalSet_iff.mp hCrit
      have hLifted : 0 ∈ Subdifferential.limiting
          (WithBot.some ∘ (PALM.objective f g H ∘ WithLp.ofLp)) (WithLp.toLp 2 p) := hSubgrad
      dsimp only [f, g, H] at hLifted
      rw [encodedSparseObjective_eq A α β] at hLifted
      simpa only [map_zero] using
        (Subdifferential.mem_limiting_comp_linearIsometryEquiv_iff
          (joinedCoordinates (rows := rows) (rank := rank) (cols := cols))
          (σ := fun point ↦ WithBot.some (constrainedObjective A α β (factorEquiv point.ofLp)))
          (v := 0) (x := WithLp.toLp 2 p)).mp hLifted

/-- Feasibility means positivity on an admissible support
and vanishing elsewhere. -/
private lemma mem_sparseFeasible_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (budget : ℝ) :
    X ∈ sparseFeasible budget ↔ ∃ T : Finset (ι × κ), (T.card : ℝ) ≤ budget ∧
      (∀ ij ∈ T, 0 < X ij.1 ij.2) ∧ (∀ ij ∉ T, X ij.1 ij.2 = 0) := by
  classical
  simp only [sparseFeasible, mem_inter_iff, Set.mem_matrix, mem_Ici, mem_ofPred_eq]
  constructor
  · -- Use the actual nonzero support; nonnegative entries there are strictly positive.
    rintro ⟨hNonneg, hCount⟩
    let T := Finset.univ.filter (fun ij : ι × κ ↦ X ij.1 ij.2 ≠ 0)
    have hMem (ij : ι × κ) : ij ∈ T ↔ X ij.1 ij.2 ≠ 0 := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨T, hCount, fun ij h ↦ lt_of_le_of_ne (hNonneg ij.1 ij.2) ((hMem ij).mp h).symm, ?_⟩
    exact fun ij h ↦ not_ne_iff.mp (fun hn ↦ h ((hMem ij).mpr hn))
  · -- The support bounds the nonzero count and gives nonnegativity everywhere.
    rintro ⟨T, hCount, hPos, hZero⟩
    refine ⟨fun i j ↦ ?_, (hammingNormLe_iff (fun ij : ι × κ ↦ X ij.1 ij.2) budget).mpr
      ⟨T, hCount, hZero⟩⟩
    by_cases h : (i, j) ∈ T
    · exact (hPos (i, j) h).le
    · exact (hZero (i, j) h).ge

/-- Each point of the finite block graph is feasible and
has value zero. -/
private lemma mem_blockPenaltyGraph_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (budget : ℝ) (point : Option (Fin (Fintype.card (ι × κ))) → ℝ) :
    point ∈ Function.finiteGraph (blockPenalty (ι := ι) (κ := κ) budget ∘ WithLp.toLp 2) ↔
      point none = 0 ∧ ∃ T : Finset (ι × κ), (T.card : ℝ) ≤ budget ∧
        (∀ ij ∈ T, 0 < point (some (Fintype.equivFin (ι × κ) ij))) ∧
        (∀ ij ∉ T, point (some (Fintype.equivFin (ι × κ) ij)) = 0) := by
  -- The indicator contributes a real graph value only on the feasible set.
  let X : Matrix ι κ ℝ := blockEquiv.symm (WithLp.toLp 2 (point ∘ some))
  have hGraph : point ∈ Function.finiteGraph
      (blockPenalty (ι := ι) (κ := κ) budget ∘ WithLp.toLp 2) ↔
      point none = 0 ∧ X ∈ sparseFeasible budget := by
    rw [Function.mem_finiteGraph, Function.comp_apply, blockPenalty]
    by_cases h : X ∈ sparseFeasible budget
    · rw [indicatorTop_of_mem _ _ h]
      simp only [← WithTop.coe_zero, WithTop.coe_inj, h, and_true, eq_comm]
    · rw [indicatorTop_of_notMem _ _ h]
      simp only [WithTop.top_ne_coe, h, and_false]
  rw [hGraph, mem_sparseFeasible_iff]
  simp only [X, blockEquiv_symm_apply, Function.comp_apply, Prod.mk.eta]

/-- The block penalty is semialgebraic in its raw finite
entry coordinates. -/
private lemma blockPenaltyIsSemialgebraic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (budget : ℝ) :
    Function.isSemialgebraic (blockPenalty (ι := ι) (κ := κ) budget ∘ WithLp.toLp 2) := by
  classical
  -- Give one piece per admissible support, using zero equations off the support
  -- and strict sign tests on it. Fix the output coordinate at zero.
  let Supports := {T : Finset (ι × κ) // (T.card : ℝ) ≤ budget}
  let pieces := Fintype.equivFin Supports
  let tests := Fintype.equivFin (Option (ι × κ))
  let coord := fun ij : ι × κ ↦ some (Fintype.equivFin (ι × κ) ij)
  let eqPoly (T : Supports) : Option (ι × κ) → MvPolynomial (Option (Fin (Fintype.card (ι × κ)))) ℝ
    | none => MvPolynomial.X none
    | some ij => if ij ∈ T.val then 0 else MvPolynomial.X (coord ij)
  let ltPoly (T : Supports) : Option (ι × κ) → MvPolynomial (Option (Fin (Fintype.card (ι × κ)))) ℝ
    | none => MvPolynomial.C (-1)
    | some ij => if ij ∈ T.val then -MvPolynomial.X (coord ij) else MvPolynomial.C (-1)
  refine Function.isSemialgebraic_iff.mpr (Set.isSemialgebraic_iff.mpr ⟨_, _,
    fun p t ↦ eqPoly (pieces.symm p) (tests.symm t),
    fun p t ↦ ltPoly (pieces.symm p) (tests.symm t), ?_⟩)
  -- Evaluate the tests at a graph point, and read back feasibility from the tests.
  intro point
  rw [mem_blockPenaltyGraph_iff]
  constructor
  · rintro ⟨hValue, T, hBudget, hPos, hZero⟩
    refine ⟨pieces ⟨T, hBudget⟩, fun test ↦ ?_⟩
    simp only [Equiv.symm_apply_apply]
    cases tests.symm test with
    | none => simpa only [eqPoly, ltPoly, MvPolynomial.eval_X, MvPolynomial.eval_C,
        neg_lt_zero, zero_lt_one, and_true] using hValue
    | some ij =>
      by_cases h : ij ∈ T
      · simpa only [eqPoly, ltPoly, ite_eq_left h, map_zero, map_neg, MvPolynomial.eval_X,
          neg_lt_zero, true_and, coord] using hPos ij h
      · simpa only [eqPoly, ltPoly, ite_eq_right h, MvPolynomial.eval_X, MvPolynomial.eval_C,
          neg_lt_zero, zero_lt_one, and_true, coord] using hZero ij h
  · rintro ⟨piece, hTests⟩
    let T := pieces.symm piece
    have hEval (test : Option (ι × κ)) : MvPolynomial.eval point (eqPoly T test) = 0 ∧
        MvPolynomial.eval point (ltPoly T test) < 0 := by
      simpa only [T, Equiv.symm_apply_apply] using hTests (tests test)
    refine ⟨?_, T.val, T.property, ?_, ?_⟩
    · simpa only [eqPoly, MvPolynomial.eval_X] using (hEval none).1
    · intro ij h
      simpa only [ltPoly, ite_eq_left h, map_neg, MvPolynomial.eval_X, neg_lt_zero, coord]
        using (hEval (some ij)).2
    · intro ij h
      simpa only [eqPoly, ite_eq_right h, MvPolynomial.eval_X, coord] using (hEval (some ij)).1

/-- The loss in the two native PALM blocks is semialgebraic
by relabeling the graph in entry coordinates. -/
private lemma encodedLossIsSemialgebraic (A : Matrix rows cols ℝ) :
    Function.isSemialgebraic
      (fun z : Fin (Fintype.card (rows × rank)) ⊕ Fin (Fintype.card (rank × cols)) → ℝ ↦
        (encodedLoss (rank := rank) A
          (WithLp.toLp 2 (z ∘ Sum.inl), WithLp.toLp 2 (z ∘ Sum.inr)) : WithTop ℝ)) := by
  let e := (Fintype.equivFin (rows × rank)).sumCongr (Fintype.equivFin (rank × cols))
  let lossEntries := fun z : (rows × rank) ⊕ (rank × cols) → ℝ ↦
    (loss A (Matrix.of (fun i j ↦ z (.inl (i, j))))
      (Matrix.of (fun i j ↦ z (.inr (i, j)))) : WithTop ℝ)
  let lossFin := fun z : Fin (Fintype.card (rows × rank)) ⊕ Fin (Fintype.card (rank × cols)) → ℝ ↦
    (encodedLoss (rank := rank) A (WithLp.toLp 2 (z ∘ Sum.inl), WithLp.toLp 2 (z ∘ Sum.inr)) :
      WithTop ℝ)
  -- The decoded blocks read the same entries as the relabeled coordinate function.
  have hInputs (z : Fin (Fintype.card (rows × rank)) ⊕ Fin (Fintype.card (rank × cols)) → ℝ) :
      lossFin z = lossEntries (z ∘ e) := by
    have hFactors : blocksDecode (WithLp.toLp 2 (z ∘ Sum.inl), WithLp.toLp 2 (z ∘ Sum.inr)) =
        (Matrix.of (fun (i : rows) (j : rank) ↦ (z ∘ e) (.inl (i, j))),
          Matrix.of (fun (i : rank) (j : cols) ↦ (z ∘ e) (.inr (i, j)))) := by
      refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_)
      · simp only [blocksDecode, Prod.map_fst, blockEquiv_symm_apply,
          Matrix.of_apply, Function.comp_apply]
        rfl
      · simp only [blocksDecode, Prod.map_snd, blockEquiv_symm_apply,
          Matrix.of_apply, Function.comp_apply]
        rfl
    simp only [lossFin, encodedLoss, hFactors, lossEntries]
  -- The Option extension reindexes inputs and leaves the output coordinate alone.
  have hGraph : Function.finiteGraph lossFin =
      (fun point ↦ point ∘ Equiv.optionCongr e) ⁻¹' Function.finiteGraph lossEntries := by
    ext point
    rw [Set.mem_preimage, Function.mem_finiteGraph, Function.mem_finiteGraph, hInputs]
    rfl
  refine Function.isSemialgebraic_iff.mpr ?_
  rw [hGraph]
  exact (Set.isSemialgebraic_preimage_iff (Equiv.optionCongr e) _).mpr (loss_isSemialgebraic A)

set_option maxHeartbeats 800000 in
/-- The constrained loss in joint Euclidean coordinates is KL
for nonnegative budgets. -/
private lemma sparseObjectiveKL (A : Matrix rows cols ℝ) (α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    KurdykaLojasiewicz.IsKL (fun p : EuclideanSpace ℝ ((rows × rank) ⊕ (rank × cols)) ↦
      constrainedObjective A α β (factorEquiv p.ofLp)) := by
  -- Apply the PALM criterion to the two block graphs and the loss graph.
  obtain ⟨hf, hfLower, _⟩ := sparseBlockPenaltySpec (ι := rows) (κ := rank) hα
  obtain ⟨hg, hgLower, _⟩ := sparseBlockPenaltySpec (ι := rank) (κ := cols) hβ
  have hSmooth := encodedLoss_contDiff (rank := rank) A 1
  have hfGraph := blockPenaltyIsSemialgebraic (ι := rows) (κ := rank) α
  have hgGraph := blockPenaltyIsSemialgebraic (ι := rank) (κ := cols) β
  have hLossGraph := encodedLossIsSemialgebraic (rank := rank) A
  apply (KurdykaLojasiewicz.isKL_comp_linearIsometryEquiv_iff
    (joinedCoordinates (rows := rows) (rank := rank) (cols := cols)) _).mp
  rw [← encodedSparseObjective_eq (rank := rank) A α β]
  exact PALM.isKL_of_semialgebraic
    (blockPenalty (ι := rows) (κ := rank) α) (blockPenalty (ι := rank) (κ := cols) β)
    (encodedLoss (rank := rank) A) hf hfLower hg hgLower hSmooth hfGraph hgGraph hLossGraph

end NMF

/-- A bounded PALM-Sparse NMF run with both factor norms uniformly bounded
away from zero has summable Frobenius step lengths, starting with the step from `z 1` to `z 2`. -/
theorem NMF.summable_sparse_steps {rows : Type u} {rank : Type v} {cols : Type w}
    [Fintype rows] [Fintype rank] [Fintype cols]
    (data : Matrix rows cols ℝ) (α β γ₁ γ₂ : ℝ)
    (z : ℕ → Matrix rows rank ℝ × Matrix rank cols ℝ)
    (hRun : NMF.IsSparseRun data α β γ₁ γ₂ z) (hBounded : Bornology.IsBounded (Set.range z))
    (hAway : ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, ε ≤ ‖(z k).1‖ ∧ ε ≤ ‖(z k).2‖) :
    Summable (fun k : ℕ ↦ ‖(z (k + 2)).1 - (z (k + 1)).1‖ +
      ‖(z (k + 2)).2 - (z (k + 1)).2‖) := by
  -- Apply the finite-length conclusion of the common sparse PALM specialization.
  obtain ⟨hα, hβ, _, _⟩ := sparseRun_parameters hRun
  exact (sparseRunConvergenceOfKL data α β γ₁ γ₂ z hRun hBounded hAway
    (sparseObjectiveKL data α β hα hβ)).1

/-- A bounded PALM-Sparse NMF run with both factor norms uniformly bounded
away from zero converges to a limiting critical point of the constrained sparse NMF objective. -/
theorem NMF.tendsto_sparse_critical {rows : Type u} {rank : Type v} {cols : Type w}
    [Fintype rows] [Fintype rank] [Fintype cols]
    (data : Matrix rows cols ℝ) (α β γ₁ γ₂ : ℝ)
    (z : ℕ → Matrix rows rank ℝ × Matrix rank cols ℝ)
    (hRun : NMF.IsSparseRun data α β γ₁ γ₂ z) (hBounded : Bornology.IsBounded (Set.range z))
    (hAway : ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, ε ≤ min ‖(z k).1‖ ‖(z k).2‖) :
    ∃ limit, Filter.Tendsto z Filter.atTop (𝓝 limit) ∧
      WithLp.toLp 2 (NMF.factorEquiv.symm limit) ∈ Subdifferential.criticalSet
        (fun point : EuclideanSpace ℝ ((rows × rank) ⊕ (rank × cols)) ↦
          WithBot.some (NMF.constrainedObjective data α β (NMF.factorEquiv point.ofLp))) := by
  -- Separate the two norm floors and apply the convergence conclusion of the specialization.
  obtain ⟨ε, hε, hFloor⟩ := hAway
  obtain ⟨hα, hβ, _, _⟩ := sparseRun_parameters hRun
  exact (sparseRunConvergenceOfKL data α β γ₁ γ₂ z hRun hBounded
    ⟨ε, hε, fun k ↦ le_min_iff.mp (hFloor k)⟩ (sparseObjectiveKL data α β hα hβ)).2
