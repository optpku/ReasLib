module

public import ReasLib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator MatrixOrder

variable {n : ℕ}

/-- For a Hermitian positive semidefinite real square matrix of positive dimension, bounding
its L2 operator norm by `L` is equivalent to bounding its largest decreasing eigenvalue by `L`. -/
lemma Matrix.nnnorm_le_iff_topEigenvalue_le_of_posSemidef
    {A : Matrix (Fin n) (Fin n) ℝ} {L : NNReal} (hn : 0 < n) (hAherm : A.IsHermitian)
    (hApos : A.PosSemidef) :
    ‖A‖₊ ≤ L ↔ hAherm.eigenvalues₀ ⟨0, by simpa using hn⟩ ≤ (L : ℝ) := by
  let i0 : Fin (Fintype.card (Fin n)) := ⟨0, by simpa using hn⟩
  have hnormEq : ‖A‖ = hAherm.eigenvalues₀ i0 := by
    have hpositive : A.toEuclideanLin.IsPositive := (Matrix.isPositive_toEuclideanLin_iff).2 hApos
    have hk : 0 < Fintype.card (Fin n) := by
      simpa [finrank_euclideanSpace] using hn
    have hi0Eq : (⟨0, hk⟩ : Fin (Fintype.card (Fin n))) = i0 := by
      ext
      rfl
    have hsymmEq :
        hpositive.isSymmetric = Matrix.isSymmetric_toEuclideanLin_iff.mpr hAherm := by
      apply Subsingleton.elim
    calc
      ‖A‖ = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ := by
        rw [Matrix.cstar_norm_def]
      _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := by
        rfl
      _ = hpositive.isSymmetric.eigenvalues finrank_euclideanSpace ⟨0, hk⟩ := by
        exact hpositive.norm_eq_eigenvalues_zero finrank_euclideanSpace hk
      _ = hAherm.eigenvalues₀ i0 := by
        rw [hi0Eq, Matrix.IsHermitian.eigenvalues₀, hsymmEq]
  constructor
  · intro hnorm
    rw [← hnormEq]
    exact NNReal.coe_le_coe.mp hnorm
  · intro htop
    exact NNReal.coe_le_coe.mpr (hnormEq.trans_le htop)

/-- For a Hermitian positive semidefinite real square matrix of positive dimension, the
nonnegative operator norm bound is equivalent to the top ordered eigenvalue bound. -/
lemma hessianMatrix_nnnorm_le_iff_topEigenvalue_le
    {A : Matrix (Fin n) (Fin n) ℝ} {L : NNReal} (hn : 0 < n) (hAherm : A.IsHermitian)
    (hApos : A.PosSemidef) :
    ‖A‖₊ ≤ L ↔ hAherm.eigenvalues₀ ⟨0, by simpa using hn⟩ ≤ (L : ℝ) := by
  exact Matrix.nnnorm_le_iff_topEigenvalue_le_of_posSemidef hn hAherm hApos
