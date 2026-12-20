/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.SymmetricFrobenius
public import ReasLib.Analysis.Matrix.SpectralBounds
import ReasLib.LinearAlgebra.Matrix.PosSemidef.Trace

/-!
# The symmetric Schatten one unit ball

The Schatten one norm of a real symmetric matrix is the trace of its
absolute value. Its unit ball consists of differences of positive
semidefinite matrices whose traces sum to at most one. The module proves
closedness and boundedness for the set of such pairs.

The maximum trace pairing with a symmetric matrix over this unit ball
equals its spectral radius. In positive dimension, a suitably signed
rank-one eigenprojector attains the maximum.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 7.
-/

public section

open Matrix
open scoped BigOperators MatrixOrder RealSymmetricMatrixSpace

noncomputable section

namespace RealSymmetricMatrixSpace

variable {n : ℕ}

/-- The trace of the absolute value of a real symmetric matrix equals the sum of the
absolute values of its eigenvalues, counted with multiplicity. -/
theorem trace_abs_eq_sum_abs_eigenvalues
    (U : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    Matrix.trace (RealSymmetricMatrixSpace.abs U).val =
      ∑ i : Fin n, |(mem_iff_isSymm.mp U.property).isHermitian_of_real.eigenvalues i| := by
  have hU := (mem_iff_isSymm.mp U.property).isHermitian_of_real
  rw [RealSymmetricMatrixSpace.coe_abs, CFC.abs_eq_cfc_norm U.val (ha := hU.isSelfAdjoint),
    hU.cfc_eq]
  simpa using hU.trace_cfc_eq_sum_map_eigenvalues (fun x : ℝ ↦ ‖x‖)

/-- The positive part of a symmetric matrix is again a symmetric matrix. -/
private theorem posPart_mem_symm
    (U : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    U.val⁺ ∈ selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) := by
  -- Positive semidefinite matrices are Hermitian, hence symmetric over `ℝ`.
  rw [RealSymmetricMatrixSpace.mem_iff_isSymm]
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg U.val)).isHermitian

/-- The negative part of a symmetric matrix is again a symmetric matrix. -/
private theorem negPart_mem_symm
    (U : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    U.val⁻ ∈ selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) := by
  -- The same Hermitian-to-symmetric bridge packages the negative part back into `𝕊^n`.
  rw [RealSymmetricMatrixSpace.mem_iff_isSymm]
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg U.val)).isHermitian

/-- The positive and negative parts of `U` are positive semidefinite, have difference
`U`, and have traces summing to the trace of `|U|`. -/
theorem exists_psd_split_trace_eq_trace_abs
    (U : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∃ P N : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ),
      P.val.PosSemidef ∧ N.val.PosSemidef ∧ U = P - N ∧
      Matrix.trace P.val + Matrix.trace N.val =
        Matrix.trace (RealSymmetricMatrixSpace.abs U).val := by
  let P : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
    ⟨U.val⁺, posPart_mem_symm (n := n) U⟩
  let N : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
    ⟨U.val⁻, negPart_mem_symm (n := n) U⟩
  have hself : IsSelfAdjoint U.val := ((mem_iff_isSymm.mp U.property).isHermitian_of_real).isSelfAdjoint
  have hPpsd : P.val.PosSemidef := by
    -- The positive part is positive semidefinite by construction.
    exact Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg U.val)
  have hNpsd : N.val.PosSemidef := by
    -- The negative part is positive semidefinite as well.
    exact Matrix.nonneg_iff_posSemidef.mp (CFC.negPart_nonneg U.val)
  have hsub : U = P - N := by
    -- The Jordan decomposition `U = U⁺ - U⁻` becomes the split in the real symmetric submodule.
    ext i j
    simpa [P, N] using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j)
      (CFC.posPart_sub_negPart U.val (ha := hself)).symm
  have htrace :
      Matrix.trace P.val + Matrix.trace N.val =
        Matrix.trace (RealSymmetricMatrixSpace.abs U).val := by
    -- The textbook identity `|U| = U⁺ + U⁻` transfers directly to the trace budget.
    calc
      Matrix.trace P.val + Matrix.trace N.val
          = Matrix.trace (P.val + N.val) := by
              rw [Matrix.trace_add]
      _ = Matrix.trace (RealSymmetricMatrixSpace.abs U).val := by
            simpa [P, N, RealSymmetricMatrixSpace.coe_abs] using
              congrArg Matrix.trace (CFC.posPart_add_negPart U.val (ha := hself))
  exact ⟨P, N, hPpsd, hNpsd, hsub, htrace⟩

/-- A real symmetric matrix in the Schatten one unit ball is a difference of positive
semidefinite matrices whose traces sum to at most one. -/
theorem exists_psd_trace_split_of_mem_schattenOneUnitBall
    {U : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)}
    (hU : U ∈ symmetricSchattenOneUnitBall n) :
    ∃ P N : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ),
      P.val.PosSemidef ∧ N.val.PosSemidef ∧ U = P - N ∧
      Matrix.trace P.val + Matrix.trace N.val ≤ 1 := by
  rw [mem_symmetricSchattenOneUnitBall_iff] at hU
  rcases exists_psd_split_trace_eq_trace_abs (n := n) U with
    ⟨P, N, hP, hN, hsub, htrace⟩
  refine ⟨P, N, hP, hN, hsub, ?_⟩
  -- The split inherits the defining trace budget of the Schatten one unit ball.
  calc
    Matrix.trace P.val + Matrix.trace N.val
        = Matrix.trace (RealSymmetricMatrixSpace.abs U).val := htrace
    _ = ∑ i : Fin n, |(mem_iff_isSymm.mp U.property).isHermitian_of_real.eigenvalues i| := trace_abs_eq_sum_abs_eigenvalues (n := n) U
    _ ≤ 1 := hU

/-- If `|U| ≤ P + N` in semidefinite order, the trace of `|U|` is at most the sum
of the traces of `P` and `N`. -/
theorem trace_abs_le_trace_add_of_le
    {U P N : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)}
    (hbound : (RealSymmetricMatrixSpace.abs U).val ≤ P.val + N.val) :
    Matrix.trace (RealSymmetricMatrixSpace.abs U).val ≤ Matrix.trace P.val + Matrix.trace N.val := by
  calc
    Matrix.trace (RealSymmetricMatrixSpace.abs U).val
        ≤ Matrix.trace (P.val + N.val) := by
            -- The ambient trace is already packaged as a positive linear map, so it preserves the
            -- matrix order on Hermitian matrices.
            exact (Matrix.tracePositiveLinearMap (Fin n) ℝ ℝ).monotone' hbound
    _ = Matrix.trace P.val + Matrix.trace N.val := by
          rw [Matrix.trace_add]

/-- For any positive semidefinite split `U = P - N`, the trace of `|U|` is at most
the sum of the traces of `P` and `N`. -/
theorem trace_abs_le_trace_add_of_psd_split
    {U P N : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)}
    (hP : P.val.PosSemidef) (hN : N.val.PosSemidef) (hsub : U = P - N) :
    Matrix.trace (RealSymmetricMatrixSpace.abs U).val ≤ Matrix.trace P.val + Matrix.trace N.val := by
  let e : Matrix (Fin n) (Fin n) ℝ := (mem_iff_isSymm.mp U.property).isHermitian_of_real.eigenvectorUnitary
  let A : Matrix (Fin n) (Fin n) ℝ := star e * P.val * e
  let B : Matrix (Fin n) (Fin n) ℝ := star e * N.val * e
  have hdiag : star e * U.val * e = Matrix.diagonal ((mem_iff_isSymm.mp U.property).isHermitian_of_real.eigenvalues) := by
    -- Diagonalize `U` in its orthonormal eigenbasis so the split comparison reduces to scalar
    -- inequalities on diagonal entries.
    simpa [Unitary.conjStarAlgAut_apply, e] using
      ((mem_iff_isSymm.mp U.property).isHermitian_of_real).conjStarAlgAut_star_eigenvectorUnitary
  have hApsd : A.PosSemidef := by
    -- Conjugating a positive-semidefinite matrix by the eigenbasis stays positive semidefinite.
    exact Matrix.PosSemidef.conjTranspose_mul_mul_same hP e
  have hBpsd : B.PosSemidef := by
    -- The same conjugation preserves positivity for the negative slack.
    exact Matrix.PosSemidef.conjTranspose_mul_mul_same hN e
  have hdiag_sub : Matrix.diagonal ((mem_iff_isSymm.mp U.property).isHermitian_of_real.eigenvalues) = A - B := by
    -- Transport the split `U = P - N` into the eigenbasis of `U`.
    calc
      Matrix.diagonal ((mem_iff_isSymm.mp U.property).isHermitian_of_real.eigenvalues) = star e * U.val * e := hdiag.symm
      _ = star e * ((P.val - N.val) * e) := by
            simpa [hsub, Matrix.mul_assoc]
      _ = star e * (P.val * e) - star e * (N.val * e) := by
            rw [Matrix.sub_mul, Matrix.mul_sub]
      _ = A - B := by
            simp [A, B, Matrix.mul_assoc]
  have hdiag_entries (i : Fin n) : (mem_iff_isSymm.mp U.property).isHermitian_of_real.eigenvalues i = A i i - B i i := by
    -- Each eigenvalue is the difference of two nonnegative diagonal entries.
    simpa [A, B] using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hdiag_sub
  have hentry_bound (i : Fin n) : |(mem_iff_isSymm.mp U.property).isHermitian_of_real.eigenvalues i| ≤ A i i + B i i := by
    have hAi : 0 ≤ A i i := Matrix.PosSemidef.diag_nonneg hApsd
    have hBi : 0 ≤ B i i := Matrix.PosSemidef.diag_nonneg hBpsd
    -- Take absolute values entrywise and use that both conjugated slacks have nonnegative
    -- diagonal entries.
    calc
      |(mem_iff_isSymm.mp U.property).isHermitian_of_real.eigenvalues i| = |A i i - B i i| := by
        rw [hdiag_entries i]
      _ ≤ |A i i| + |B i i| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le (A i i) (-B i i)
      _ = A i i + B i i := by
        rw [abs_of_nonneg hAi, abs_of_nonneg hBi]
  have hunitary : e * star e = 1 :=
    Unitary.coe_mul_star_self
      (mem_iff_isSymm.mp U.property).isHermitian_of_real.eigenvectorUnitary
  have htraceA : Matrix.trace A = Matrix.trace P.val := by
    -- Trace is invariant under the unitary conjugation defining `A`.
    simpa [A, Matrix.mul_assoc, hunitary] using
      Matrix.trace_mul_cycle (star e) P.val e
  have htraceB : Matrix.trace B = Matrix.trace N.val := by
    -- And likewise for `B`.
    simpa [B, Matrix.mul_assoc, hunitary] using
      Matrix.trace_mul_cycle (star e) N.val e
  -- Summing the scalar bounds in the eigenbasis gives the trace budget bound.
  calc
    Matrix.trace (RealSymmetricMatrixSpace.abs U).val = ∑ i : Fin n, |(mem_iff_isSymm.mp U.property).isHermitian_of_real.eigenvalues i| :=
      trace_abs_eq_sum_abs_eigenvalues (n := n) U
    _ ≤ ∑ i : Fin n, (A i i + B i i) := by
          exact Finset.sum_le_sum fun i _ ↦ hentry_bound i
    _ = Matrix.trace A + Matrix.trace B := by
          simp [Matrix.trace, Finset.sum_add_distrib]
    _ = Matrix.trace P.val + Matrix.trace N.val := by
          rw [htraceA, htraceB]

/-- A real symmetric matrix belongs to the Schatten one unit ball exactly when it is a
difference of positive semidefinite matrices whose traces sum to at most one. -/
theorem mem_schattenOneUnitBall_iff_exists_psd_trace_split
    (U : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    U ∈ symmetricSchattenOneUnitBall n ↔
      ∃ P N : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ),
        P.val.PosSemidef ∧ N.val.PosSemidef ∧ U = P - N ∧
        Matrix.trace P.val + Matrix.trace N.val ≤ 1 := by
  constructor
  · -- The positive/negative-part decomposition supplies the positive semidefinite split.
    exact exists_psd_trace_split_of_mem_schattenOneUnitBall (n := n)
  · rintro ⟨P, N, hP, hN, hsub, hbudget⟩
    rw [mem_symmetricSchattenOneUnitBall_iff]
    -- The converse direction is exactly the eigenbasis trace bound for arbitrary PSD splits.
    calc
      ∑ i : Fin n, |(mem_iff_isSymm.mp U.property).isHermitian_of_real.eigenvalues i| = Matrix.trace (RealSymmetricMatrixSpace.abs U).val := by
            symm
            exact trace_abs_eq_sum_abs_eigenvalues (n := n) U
      _ ≤ Matrix.trace P.val + Matrix.trace N.val :=
            trace_abs_le_trace_add_of_psd_split (n := n) hP hN hsub
      _ ≤ 1 := hbudget

/-- A positive-semidefinite symmetric matrix with trace at most `1`
lies in the Schatten one unit ball. -/
theorem mem_schattenOneUnitBall_of_posSemidef_trace_le_one
    {P : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)}
    (hP : P.val.PosSemidef) (htrace : Matrix.trace P.val ≤ 1) :
    P ∈ symmetricSchattenOneUnitBall n := by
  rw [mem_symmetricSchattenOneUnitBall_iff]
  have hPnonneg : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ P.val := Matrix.nonneg_iff_posSemidef.mpr hP
  have habs : (RealSymmetricMatrixSpace.abs P).val = P.val :=
    (RealSymmetricMatrixSpace.coe_abs P).trans (CFC.abs_of_nonneg P.val (ha := hPnonneg))
  -- Rewrite the eigenvalue `ℓ₁` sum as the trace of `|P|`, then simplify with positivity.
  calc
    ∑ i : Fin n, |(mem_iff_isSymm.mp P.property).isHermitian_of_real.eigenvalues i| = Matrix.trace (RealSymmetricMatrixSpace.abs P).val := by
          symm
          exact trace_abs_eq_sum_abs_eigenvalues (n := n) P
    _ = Matrix.trace P.val := by
          rw [habs]
    _ ≤ 1 := htrace

/-- Pairs of real symmetric positive semidefinite matrices with total trace at most one. -/
@[expose] def psdSplitTraceBudget :
    Set (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ×
      selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  {z |
    z.1.val.PosSemidef ∧
      z.2.val.PosSemidef ∧
        Matrix.trace z.1.val + Matrix.trace z.2.val ≤ 1}

/-- The PSD split-budget set is the intersection of the two PSD-cone
preimages and the trace-budget halfspace. -/
theorem psdSplitTraceBudget_eq_inter :
    psdSplitTraceBudget (n := n) =
      (Prod.fst ⁻¹' positiveSemidefiniteCone n) ∩
        ((Prod.snd ⁻¹' positiveSemidefiniteCone n) ∩
          {z |
            Matrix.trace z.1.val + Matrix.trace z.2.val ≤ 1}) := by
  ext z
  simp [psdSplitTraceBudget, Set.mem_preimage, Set.mem_inter_iff,
    mem_positiveSemidefiniteCone_iff]

/-- The positive semidefinite split-budget set is closed in the product Frobenius topology. -/
theorem isClosed_psdSplitTraceBudget :
    IsClosed (psdSplitTraceBudget (n := n)) := by
  have hval : Continuous fun X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) =>
      X.val :=
    (Submodule.subtype (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))).continuous_of_finiteDimensional
  -- Transport cone closedness from the ambient subtype topology to the Frobenius topology.
  have hcone : IsClosed (positiveSemidefiniteCone n) := by
    have hforget : @Continuous _ _ symmetricMatrixTopologicalSpace instTopologicalSpaceSubtype
        (id : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) → _) :=
      continuous_induced_rng.mpr hval
    exact @IsClosed.preimage _ _ symmetricMatrixTopologicalSpace instTopologicalSpaceSubtype
      id hforget _ (positiveSemidefiniteCone_isClosed n)
  have htrace : Continuous fun X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) =>
      Matrix.trace X.val :=
    (Matrix.traceLinearMap (n := Fin n) (α := ℝ) (R := ℝ)).continuous_of_finiteDimensional.comp
      hval
  let traceSum :
      (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ×
        selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) → ℝ :=
    fun z ↦ Matrix.trace z.1.val + Matrix.trace z.2.val
  have htraceSum : Continuous traceSum :=
    (htrace.comp continuous_fst).add (htrace.comp continuous_snd)
  rw [psdSplitTraceBudget_eq_inter (n := n)]
  exact (hcone.preimage continuous_fst).inter
    ((hcone.preimage continuous_snd).inter (isClosed_le htraceSum continuous_const))

/-- Every PSD split-budget point lies in the product of the Frobenius
closed unit balls. -/
theorem psdSplitTraceBudget_subset_closedBallProd :
    psdSplitTraceBudget (n := n) ⊆
      Metric.closedBall (0 : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) 1 ×ˢ
        Metric.closedBall (0 : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) 1 := by
  intro z hz
  rcases hz with ⟨hP, hN, hbudget⟩
  have htraceP_nonneg : 0 ≤ Matrix.trace z.1.val := Matrix.PosSemidef.trace_nonneg hP
  have htraceN_nonneg : 0 ≤ Matrix.trace z.2.val := Matrix.PosSemidef.trace_nonneg hN
  have htraceP_le : Matrix.trace z.1.val ≤ 1 := by
    nlinarith
  have htraceN_le : Matrix.trace z.2.val ≤ 1 := by
    nlinarith
  have hnormP : ‖z.1‖ ≤ 1 := (norm_le_trace_of_posSemidef (n := n) hP).trans htraceP_le
  have hnormN : ‖z.2‖ ≤ 1 := (norm_le_trace_of_posSemidef (n := n) hN).trans htraceN_le
  constructor
  · -- The first PSD component lies in the Frobenius unit ball via the trace bound.
    simpa [Metric.mem_closedBall, dist_eq_norm] using hnormP
  · -- The second PSD component obeys the same Frobenius bound.
    simpa [Metric.mem_closedBall, dist_eq_norm] using hnormN

/-- The symmetric Schatten one unit ball is the image of the positive semidefinite
split-budget set under subtraction. -/
theorem schattenOneUnitBall_eq_image_psdSplitTraceBudget :
    symmetricSchattenOneUnitBall n =
      (fun z : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ×
        selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦ z.1 - z.2) '' psdSplitTraceBudget (n := n) := by
  ext U
  constructor
  · intro hU
    rcases (mem_schattenOneUnitBall_iff_exists_psd_trace_split (n := n) U).mp hU with
      ⟨P, N, hP, hN, hsub, hbudget⟩
    refine ⟨(P, N), ?_, ?_⟩
    · exact ⟨hP, hN, hbudget⟩
    · simpa [hsub]
  · rintro ⟨z, hz, rfl⟩
    rcases hz with ⟨hP, hN, hbudget⟩
    exact
      (mem_schattenOneUnitBall_iff_exists_psd_trace_split (n := n) (z.1 - z.2)).2
        ⟨z.1, z.2, hP, hN, rfl, hbudget⟩

/-- The `i`-th diagonal coordinate projector matrix. -/
private def coordinateProjectorMat
    (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (Pi.single i (1 : ℝ))

/-- The diagonal coordinate projector belongs to the symmetric carrier. -/
private theorem coordinateProjectorMat_mem_symm
    (i : Fin n) :
    coordinateProjectorMat (n := n) i ∈ selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [RealSymmetricMatrixSpace.mem_iff_isSymm, Matrix.IsSymm]
  ext j k
  by_cases hjk : j = k
  · subst hjk
    simp [coordinateProjectorMat]
  · simp [coordinateProjectorMat, hjk, eq_comm]

/-- The `i`-th coordinate projector viewed inside the real symmetric submodule. -/
private def coordinateProjector
    (i : Fin n) :
    selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨coordinateProjectorMat (n := n) i, coordinateProjectorMat_mem_symm (n := n) i⟩

/-- Coercing the coordinate projector back to matrices gives the canonical
single-entry diagonal matrix. -/
private theorem coordinateProjector_eq_diagonal_single
    (i : Fin n) :
    (coordinateProjector (n := n) i).val =
      Matrix.diagonal (Pi.single i (1 : ℝ)) := by
  -- The intrinsic projector was defined from this diagonal matrix, so the coercion is exact.
  rfl

/-- The coordinate projector is positive semidefinite. -/
private theorem coordinateProjector_posSemidef
    (i : Fin n) :
    (coordinateProjector (n := n) i).val.PosSemidef := by
  rw [coordinateProjector_eq_diagonal_single (n := n) i]
  exact Matrix.PosSemidef.diagonal <| by
    intro j
    by_cases hji : j = i
    · simp [hji]
    · simp [hji]

/-- The coordinate projector has trace `1`. -/
private theorem coordinateProjector_trace_eq_one
    (i : Fin n) :
    Matrix.trace (coordinateProjector (n := n) i).val = 1 := by
  simp [coordinateProjector, coordinateProjectorMat]

/-- Tracing a diagonal matrix against the `i`-th coordinate projector picks
out the `i`-th diagonal entry. -/
private theorem trace_diagonal_mul_coordinateProjectorMat
    (f : Fin n → ℝ) (i : Fin n) :
    Matrix.trace (Matrix.diagonal f * coordinateProjectorMat (n := n) i) = f i := by
  -- The product stays diagonal, and only the `i`-th single entry survives in the trace.
  rw [coordinateProjectorMat, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  classical
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- Conjugating the coordinate projector by the eigenbasis of `X` stays in
the symmetric carrier. -/
private theorem eigenProjector_mem_symm
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (i : Fin n) :
    (((mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        (coordinateProjector (n := n) i).val *
        star (((mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))) ∈ selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hpsd :
      ((((mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          (coordinateProjector (n := n) i).val *
          star (((mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))) : Matrix (Fin n) (Fin n) ℝ).PosSemidef := by
    exact (coordinateProjector_posSemidef (n := n) i).mul_mul_conjTranspose_same
        (((mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))
  rw [RealSymmetricMatrixSpace.mem_iff_isSymm]
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using hpsd.isHermitian

/-- The projector onto the `i`-th eigendirection of `X`. -/
private def eigenProjector
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (i : Fin n) :
    selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨((mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (coordinateProjector (n := n) i).val *
      star (((mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)),
    eigenProjector_mem_symm (n := n) X i⟩

/-- The projector onto a chosen eigenvector is positive semidefinite. -/
private theorem eigenProjector_posSemidef
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (i : Fin n) :
    (eigenProjector (n := n) X i).val.PosSemidef := by
  exact (coordinateProjector_posSemidef (n := n) i).mul_mul_conjTranspose_same
      (((mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))

/-- The projector onto a chosen eigenvector has unit trace. -/
private theorem eigenProjector_trace_eq_one
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (i : Fin n) :
    Matrix.trace (eigenProjector (n := n) X i).val = 1 := by
  let e : Matrix (Fin n) (Fin n) ℝ := (mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvectorUnitary
  have hstar_mul : star e * e = 1 :=
    Unitary.coe_star_mul_self
      (mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvectorUnitary
  -- Cycle the trace once to cancel the unitary change of basis.
  calc
    Matrix.trace (eigenProjector (n := n) X i).val
        = Matrix.trace
            (e * (coordinateProjector (n := n) i).val *
              star e) := by
              rfl
    _ = Matrix.trace
          (star e * e *
            (coordinateProjector (n := n) i).val) := by
            simpa [Matrix.mul_assoc] using
              Matrix.trace_mul_cycle
                e
                (coordinateProjector (n := n) i).val
                (star e)
    _ = Matrix.trace (coordinateProjector (n := n) i).val := by
          simp [hstar_mul]
    _ = 1 := coordinateProjector_trace_eq_one (n := n) i

/-- Trace pairing with the projector onto the chosen `i`-th eigenvector of `X`
recovers the `i`-th eigenvalue. -/
private theorem trace_mul_eigenProjector_eq_eigenvalue
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (i : Fin n) :
    Matrix.trace (X.val * (eigenProjector (n := n) X i).val) =
      (mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i := by
  let e : Matrix (Fin n) (Fin n) ℝ := (mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvectorUnitary
  have hdiag :
      star e * X.val * e = Matrix.diagonal ((mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues) := by
    -- Diagonalize `X` in its orthonormal eigenbasis.
    simpa [Unitary.conjStarAlgAut_apply, e] using
      ((mem_iff_isSymm.mp X.property).isHermitian_of_real).conjStarAlgAut_star_eigenvectorUnitary
  -- Cycle the trace into the eigenbasis of `X`, then evaluate the diagonal-single projector term.
  calc
    Matrix.trace (X.val * (eigenProjector (n := n) X i).val)
        = Matrix.trace
            ((X.val * e) *
              (coordinateProjector (n := n) i).val * star e) := by
              simp [eigenProjector, e, Matrix.mul_assoc]
    _ = Matrix.trace
          (star e * (X.val * e) *
            (coordinateProjector (n := n) i).val) := by
            simpa [Matrix.mul_assoc] using
              Matrix.trace_mul_cycle
                (X.val * e)
                (coordinateProjector (n := n) i).val
                (star e)
    _ = Matrix.trace
          ((star e * X.val * e) *
            (coordinateProjector (n := n) i).val) := by
            simp [Matrix.mul_assoc]
    _ = Matrix.trace
          (Matrix.diagonal ((mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues) * Matrix.diagonal (Pi.single i (1 : ℝ))) := by
          rw [hdiag, coordinateProjector_eq_diagonal_single]
    _ = (mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i := by
          simpa [coordinateProjectorMat] using
            trace_diagonal_mul_coordinateProjectorMat (n := n) ((mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues) i

/-- The spectral radius gives the canonical semidefinite slacks
`ρ(X) I - X` and `ρ(X) I + X`. -/
private theorem spectralRadius_sub_add_posSemidef
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ((spectralRadius ℝ X.val).toReal • (1 : Matrix (Fin n) (Fin n) ℝ) - X.val).PosSemidef ∧
      ((spectralRadius ℝ X.val).toReal • (1 : Matrix (Fin n) (Fin n) ℝ) + X.val).PosSemidef := by
  have hX := (mem_iff_isSymm.mp X.property).isHermitian_of_real
  obtain ⟨_, hlower, hupper⟩ := hX.toReal_spectralRadius_le_iff_order_bounds.mp le_rfl
  refine ⟨Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hupper), ?_⟩
  exact Matrix.nonneg_iff_posSemidef.mp (by
    simpa only [sub_neg_eq_add, add_comm] using sub_nonneg.mpr hlower)

/-- If `U = P - N` for positive semidefinite matrices with total trace at most one,
then `trace (X * U)` is at most the real spectral radius of `X`. -/
theorem trace_mul_le_spectralRadius_of_psd_split
    {X U P N : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)}
    (hP : P.val.PosSemidef) (hN : N.val.PosSemidef)
    (hsub : U = P - N)
    (hbudget : Matrix.trace P.val + Matrix.trace N.val ≤ 1) :
    Matrix.trace (X.val * U.val) ≤ (spectralRadius ℝ X.val).toReal := by
  rcases spectralRadius_sub_add_posSemidef (n := n) X with ⟨hminus, hplus⟩
  have hρ_nonneg : 0 ≤ (spectralRadius ℝ X.val).toReal := ENNReal.toReal_nonneg
  have htraceScalarP :
      Matrix.trace (((spectralRadius ℝ X.val).toReal • (1 : Matrix (Fin n) (Fin n) ℝ)) * P.val) = (spectralRadius ℝ X.val).toReal * Matrix.trace P.val := by
    -- Multiplying by the scalar identity matrix scales the trace by `(spectralRadius ℝ X.val).toReal`.
    calc
      Matrix.trace (((spectralRadius ℝ X.val).toReal • (1 : Matrix (Fin n) (Fin n) ℝ)) * P.val)
          = Matrix.trace ((spectralRadius ℝ X.val).toReal • ((1 : Matrix (Fin n) (Fin n) ℝ) * P.val)) := by
              rw [smul_mul_assoc]
      _ = (spectralRadius ℝ X.val).toReal * Matrix.trace P.val := by
            simp
  have htraceScalarN :
      Matrix.trace (((spectralRadius ℝ X.val).toReal • (1 : Matrix (Fin n) (Fin n) ℝ)) * N.val) = (spectralRadius ℝ X.val).toReal * Matrix.trace N.val := by
    -- The same scalar-trace normalization applies to the `N` slack.
    calc
      Matrix.trace (((spectralRadius ℝ X.val).toReal • (1 : Matrix (Fin n) (Fin n) ℝ)) * N.val)
          = Matrix.trace ((spectralRadius ℝ X.val).toReal • ((1 : Matrix (Fin n) (Fin n) ℝ) * N.val)) := by
              rw [smul_mul_assoc]
      _ = (spectralRadius ℝ X.val).toReal * Matrix.trace N.val := by
            simp
  have hPineq :
      0 ≤ (spectralRadius ℝ X.val).toReal * Matrix.trace P.val - Matrix.trace (X.val * P.val) := by
    -- Positivity of `ρI - X` against `P` isolates the positive trace slack for the `P` term.
    have hnonneg :
        0 ≤ Matrix.trace (((spectralRadius ℝ X.val).toReal • (1 : Matrix (Fin n) (Fin n) ℝ) - X.val) * P.val) :=
      Matrix.PosSemidef.trace_mul_nonneg hminus hP
    rwa [sub_mul, Matrix.trace_sub, htraceScalarP] at hnonneg
  have hNineq :
      0 ≤ (spectralRadius ℝ X.val).toReal * Matrix.trace N.val + Matrix.trace (X.val * N.val) := by
    -- Positivity of `ρI + X` against `N` isolates the positive trace slack for the `N` term.
    have hnonneg :
        0 ≤ Matrix.trace (((spectralRadius ℝ X.val).toReal • (1 : Matrix (Fin n) (Fin n) ℝ) + X.val) * N.val) :=
      Matrix.PosSemidef.trace_mul_nonneg hplus hN
    rwa [add_mul, Matrix.trace_add, htraceScalarN] at hnonneg
  have htraceU :
      Matrix.trace (X.val * U.val) =
        Matrix.trace (X.val * P.val) - Matrix.trace (X.val * N.val) := by
    -- Normalize `U = P - N` at the matrix level before expanding trace linearity.
    calc
      Matrix.trace (X.val * U.val)
          = Matrix.trace (X.val * (P.val - N.val)) := by
              rw [hsub, Submodule.coe_sub]
      _ = Matrix.trace (X.val * P.val) - Matrix.trace (X.val * N.val) := by
            rw [Matrix.mul_sub, Matrix.trace_sub]
  -- The two nonnegative trace slacks and the trace budget now yield the required bound.
  nlinarith [hPineq, hNineq, hbudget, hρ_nonneg, htraceU]

/-- The trace pairing of a real symmetric matrix `X` with any matrix in the symmetric
Schatten one unit ball is bounded above by the real spectral radius of `X`. -/
theorem trace_mul_le_spectralRadius_of_mem_schattenOneUnitBall
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ))
    {U : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)}
    (hU : U ∈ symmetricSchattenOneUnitBall n) :
    Matrix.trace (X.val * U.val) ≤ (spectralRadius ℝ X.val).toReal := by
  rcases exists_psd_trace_split_of_mem_schattenOneUnitBall hU with
    ⟨P, N, hP, hN, hsub, hbudget⟩
  exact trace_mul_le_spectralRadius_of_psd_split (n := n) hP hN hsub hbudget

/-- When `n > 0`, one eigenvalue index maximizes the absolute eigenvalue
score on `Fin n`. -/
private theorem existsAbsEigenvalueMaximizer
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (hn : 0 < n) :
    ∃ i : Fin n, IsMaxOn (fun j : Fin n ↦ |(mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues j|) Set.univ i := by
  -- Choose a maximizing eigenvalue index on the finite set `Fin n`, then rewrite it on `Set.univ`.
  obtain ⟨i, -, hi⟩ :=
    Finset.univ.exists_max_image
      (fun j : Fin n ↦ |(mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues j|)
      ⟨(⟨0, hn⟩ : Fin n), by simp⟩
  refine ⟨i, ?_⟩
  rw [isMaxOn_univ_iff]
  intro j
  exact hi j (by simp)

/-- A maximizer of the absolute eigenvalue family realizes the spectral
radius. -/
private theorem spectralRadiusEqAbsEigenvalueOfIsMaxOn
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) {i : Fin n}
    (hi : IsMaxOn (fun j : Fin n ↦ |(mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues j|) Set.univ i) :
    (spectralRadius ℝ X.val).toReal = |(mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i| := by
  have hi_le : |(mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i| ≤ (spectralRadius ℝ X.val).toReal := by
    -- Every single absolute eigenvalue lies below the supremum formula for `(spectralRadius ℝ X.val).toReal`.
    rw [Matrix.IsHermitian.toReal_spectralRadius_eq_iSup_abs_eigenvalues
      ((mem_iff_isSymm.mp X.property).isHermitian_of_real)]
    exact Finite.le_ciSup (fun j : Fin n ↦ |(mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues j|) i
  have hρ_le : (spectralRadius ℝ X.val).toReal ≤ |(mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i| := by
    -- The maximizing index bounds the whole eigenvalue family from above, hence bounds the
    -- conditional supremum as well.
    rw [Matrix.IsHermitian.toReal_spectralRadius_eq_iSup_abs_eigenvalues
      ((mem_iff_isSymm.mp X.property).isHermitian_of_real)]
    rw [isMaxOn_univ_iff] at hi
    exact csSup_le ⟨_, ⟨i, rfl⟩⟩ (by
      rintro _ ⟨j, rfl⟩
      exact hi j)
  exact le_antisymm hρ_le hi_le

/-- If a chosen nonnegative eigenvalue realizes the real spectral radius, its eigenvector
projector lies in the Schatten one unit ball and attains that radius under trace pairing. -/
private theorem positiveEigenprojectorAttainsSpectralRadius
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (i : Fin n)
    (hρi : (spectralRadius ℝ X.val).toReal = |(mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i|)
    (hi_nonneg : 0 ≤ (mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i) :
    eigenProjector (n := n) X i ∈ symmetricSchattenOneUnitBall n ∧
      Matrix.trace (X.val * (eigenProjector (n := n) X i).val) = (spectralRadius ℝ X.val).toReal := by
  have hmem :
      eigenProjector (n := n) X i ∈ symmetricSchattenOneUnitBall n := by
    -- The eigenvector projector is positive semidefinite with trace one.
    refine mem_schattenOneUnitBall_of_posSemidef_trace_le_one
      (n := n)
      (eigenProjector_posSemidef (n := n) X i) ?_
    simp [eigenProjector_trace_eq_one (n := n) X i]
  refine ⟨hmem, ?_⟩
  -- Evaluate the trace pairing on the eigenvector projector and rewrite through the chosen
  -- nonnegative eigenvalue.
  calc
    Matrix.trace (X.val * (eigenProjector (n := n) X i).val)
        = (mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i := trace_mul_eigenProjector_eq_eigenvalue (n := n) X i
    _ = |(mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i| := by
          symm
          exact abs_of_nonneg hi_nonneg
    _ = (spectralRadius ℝ X.val).toReal := hρi.symm

/-- If the absolute value of a chosen nonpositive eigenvalue realizes the real spectral
radius, the negative of its eigenvector projector lies in the Schatten one unit ball
and attains that radius under trace pairing. -/
private theorem negativeEigenprojectorAttainsSpectralRadius
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) (i : Fin n)
    (hρi : (spectralRadius ℝ X.val).toReal = |(mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i|)
    (hi_nonpos : (mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i ≤ 0) :
    (-eigenProjector (n := n) X i) ∈ symmetricSchattenOneUnitBall n ∧
      Matrix.trace (X.val * (-eigenProjector (n := n) X i).val) = (spectralRadius ℝ X.val).toReal := by
  have hmem :
      (-eigenProjector (n := n) X i) ∈ symmetricSchattenOneUnitBall n := by
    rw [mem_schattenOneUnitBall_iff_exists_psd_trace_split]
    refine ⟨0, eigenProjector (n := n) X i, ?_, eigenProjector_posSemidef (n := n) X i, ?_, ?_⟩
    · simpa using (show (((0 : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ)).PosSemidef from Matrix.PosSemidef.zero)
    · simp
    · simp [eigenProjector_trace_eq_one (n := n) X i]
  refine ⟨hmem, ?_⟩
  -- The trace pairing against the negated projector flips the eigenvalue sign and therefore
  -- recovers its absolute value.
  calc
    Matrix.trace (X.val * (-eigenProjector (n := n) X i).val)
        = -Matrix.trace (X.val * (eigenProjector (n := n) X i).val) := by
            simp
    _ = -(mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i := by
          rw [trace_mul_eigenProjector_eq_eigenvalue (n := n) X i]
    _ = |(mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i| := by
          symm
          exact abs_of_nonpos hi_nonpos
    _ = (spectralRadius ℝ X.val).toReal := hρi.symm

/-- The trace pairing against `X` attains its real spectral radius on the symmetric
Schatten one unit ball. A signed projector onto a chosen eigenvector attains it in
positive dimension, and zero attains it in dimension zero. -/
theorem exists_mem_schattenOneUnitBall_trace_mul_eq_spectralRadius
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∃ U ∈ symmetricSchattenOneUnitBall n,
      Matrix.trace (X.val * U.val) = (spectralRadius ℝ X.val).toReal := by
  by_cases hn : n = 0
  · -- In dimension zero, the zero matrix attains the spectral radius.
    subst hn
    refine ⟨0, ?_, ?_⟩
    · rw [mem_symmetricSchattenOneUnitBall_iff]
      simp
    · have hρ : (spectralRadius ℝ X.val).toReal = 0 := by
        -- The supremum over the empty eigenvalue index type is zero.
        rw [Matrix.IsHermitian.toReal_spectralRadius_eq_iSup_abs_eigenvalues
          ((mem_iff_isSymm.mp X.property).isHermitian_of_real)]
        rw [iSup_of_empty']
        simp
      rw [hρ]
      simp
  · -- In positive dimension, choose a maximizing eigenvalue and close by the corresponding sign
    -- branch of the eigenvector projector witness.
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    rcases existsAbsEigenvalueMaximizer (n := n) X hn_pos with ⟨i, hmax⟩
    have hρi : (spectralRadius ℝ X.val).toReal = |(mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i| :=
      spectralRadiusEqAbsEigenvalueOfIsMaxOn (n := n) X hmax
    by_cases hi_nonneg : 0 ≤ (mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i
    · -- A nonnegative maximizing eigenvalue gives the projector as the witness.
      rcases positiveEigenprojectorAttainsSpectralRadius (n := n) X i hρi hi_nonneg with
        ⟨hU, htrace⟩
      exact ⟨eigenProjector (n := n) X i, hU, htrace⟩
    · -- Otherwise the maximizing eigenvalue is nonpositive, and the negated projector attains
      -- the same absolute eigenvalue.
      have hi_nonpos : (mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i ≤ 0 := le_of_not_ge hi_nonneg
      rcases negativeEigenprojectorAttainsSpectralRadius (n := n) X i hρi hi_nonpos with
        ⟨hU, htrace⟩
      exact ⟨-eigenProjector (n := n) X i, hU, htrace⟩

/-- The greatest value of the trace pairing `U ↦ trace (X * U)` on the symmetric
Schatten one unit ball is the real spectral radius of `X`. -/
theorem isGreatest_traceImage_schattenOneUnitBall
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    IsGreatest
      ((fun U : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ) ↦
        Matrix.trace (X.val * U.val)) '' symmetricSchattenOneUnitBall n)
      (spectralRadius ℝ X.val).toReal := by
  constructor
  · obtain ⟨U, hU, htrace⟩ := exists_mem_schattenOneUnitBall_trace_mul_eq_spectralRadius X
    exact ⟨U, hU, htrace⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact trace_mul_le_spectralRadius_of_mem_schattenOneUnitBall X hU

end RealSymmetricMatrixSpace
