/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import ReasLib.LinearAlgebra.Matrix.Conjugation

/-!
# Jacobi's formula along a matrix curve

Differentiate the determinant one row at a time. Applying Cramer's rule to the
transpose sums the row contributions into a trace, even at singular matrices.
The parameter field may differ from the ring of entries.
-/

public section

namespace Matrix

open scoped Matrix.Norms.Elementwise

variable {n 𝕜 R : Type*} [Fintype n] [DecidableEq n]
  [NontriviallyNormedField 𝕜] [NormedCommRing R] [NormedAlgebra 𝕜 R]

/-- The determinant, viewed as a continuous multilinear map of the rows. -/
noncomputable def detRowContinuousMultilinear (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (R : Type*) [NormedCommRing R] [NormedAlgebra 𝕜 R] (n : Type*) [Fintype n] [DecidableEq n] :
    ContinuousMultilinearMap 𝕜 (fun _ : n => n → R) R :=
  ⟨(detRowAlternating (n := n) (R := R)).toMultilinearMap.restrictScalars 𝕜,
    continuous_id.matrix_det⟩

open scoped ContDiff in
/-- Smoothness of the determinant does not require invertibility. -/
theorem contDiff_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing R] [NormedAlgebra 𝕜 R]
    {n : ℕ∞ω} : ContDiff 𝕜 n (det : Matrix ι ι R → R) :=
  (detRowContinuousMultilinear 𝕜 R ι).contDiff

/-- Evaluate the Fréchet derivative on a direction, including at singular matrices. -/
theorem fderiv_det_apply_eq_trace (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 R] (A B : Matrix n n R) :
    fderiv 𝕜 det A B = trace (adjugate A * B) := by
  have h := (detRowContinuousMultilinear 𝕜 R n).hasFDerivAt A
  rw [show fderiv 𝕜 det A = _ from h.fderiv, trace_mul_comm]
  symm
  rw [trace]
  erw [ContinuousMultilinearMap.linearDeriv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (B * A.adjugate) i i = (A.updateRow i (B i)).det
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  simp only [mulVec, dotProduct, mul_apply, transpose_apply, mul_comm]

/-- The derivative of the determinant is the trace pairing with the adjugate. -/
theorem _root_.HasDerivAt.matrix_det {G : 𝕜 → Matrix n n R} {B : Matrix n n R} {t : 𝕜}
    (h : HasDerivAt G B t) :
    HasDerivAt (fun s => (G s).det) (trace (adjugate (G t) * B)) t := by
  rw [← fderiv_det_apply_eq_trace 𝕜]
  exact ((contDiff_det (𝕜 := 𝕜) (n := 1)).differentiable (by simp) (G t)).hasFDerivAt.comp_hasDerivAt t h

/-- Jacobi's formula at the identity. -/
theorem _root_.HasDerivAt.matrix_det_one {G : 𝕜 → Matrix n n R} {B : Matrix n n R} {t : 𝕜}
    (h : HasDerivAt G B t) (he : G t = 1) :
    HasDerivAt (fun s => (G s).det) (trace B) t := by
  simpa only [he, adjugate_one, one_mul] using h.matrix_det

/-- Jacobi's formula in logarithmic derivative form for an invertible matrix. -/
theorem _root_.HasDerivAt.matrix_det_of_isUnit {G : 𝕜 → Matrix n n R}
    {B : Matrix n n R} {t : 𝕜} (h : HasDerivAt G B t) (hu : IsUnit (G t).det) :
    HasDerivAt (fun s => (G s).det) ((G t).det * trace ((G t)⁻¹ * B)) t := by
  simpa only [adjugate_eq_det_smul_inv hu, smul_mul, trace_smul, smul_eq_mul] using h.matrix_det

end Matrix
