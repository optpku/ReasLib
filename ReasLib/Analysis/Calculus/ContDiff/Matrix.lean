/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.DeterminantDerivative
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Smooth matrix operations

Work with entrywise smoothness for products and cofactors. Inversion is
analytic on the units, using the operator norm to sum the Neumann series.
The same criterion then applies to families specified by their entries.
-/

public section

namespace Matrix

open scoped ContDiff

section

variable {l m n 𝕜 R : Type*} [Fintype l] [Fintype m] [Fintype n]
  [NontriviallyNormedField 𝕜] [NormedCommRing R] [NormedAlgebra 𝕜 R] {k : ℕ∞ω}

open scoped Matrix.Norms.Elementwise

/-- Rectangular matrix multiplication is smooth in both variables. -/
theorem contDiff_mul : ContDiff 𝕜 k (fun p : Matrix l m R × Matrix m n R => p.1 * p.2) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  simp only [mul_apply]
  refine ContDiff.sum fun r _ => ?_
  exact (contDiff_pi.mp (contDiff_pi.mp contDiff_fst i) r).mul
    (contDiff_pi.mp (contDiff_pi.mp contDiff_snd r) j)

/-- Each cofactor is the determinant of a matrix with one fixed row. -/
theorem contDiff_adjugate [DecidableEq n] :
    ContDiff 𝕜 k (adjugate : Matrix n n R → Matrix n n R) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  simp_rw [adjugate_apply]
  refine contDiff_det.comp (f := fun A : Matrix n n R => A.updateRow j (Pi.single i 1)) ?_
  refine contDiff_pi.mpr fun r => ?_
  by_cases h : r = j
  · simp only [h, updateRow_self]
    exact contDiff_const
  · simp only [updateRow_ne h]
    exact contDiff_pi.mp contDiff_id r

end

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {k : ℕ∞ω}

open scoped Matrix.Norms.L2Operator in
/-- Inversion is analytic at any real or complex square matrix of nonzero determinant. -/
theorem analyticAt_inv_of_det_ne_zero {A : Matrix n n 𝕜} (h : A.det ≠ 0) :
    AnalyticAt 𝕜 (fun B => B⁻¹) A := by
  simpa [nonsing_inv_eq_ringInverse] using!
    analyticAt_inverse (𝕜 := 𝕜) (A.nonsingInvUnit h.isUnit)

section Derivative

open scoped Matrix.Norms.Operator

/-- Differentiate inversion along a curve through any unit. -/
theorem _root_.HasDerivAt.matrix_inv {G : 𝕜 → Matrix n n 𝕜} {B : Matrix n n 𝕜} {t : 𝕜}
    (h : HasDerivAt G B t) (hu : IsUnit (G t)) :
    HasDerivAt (fun s => (G s)⁻¹) (-((G t)⁻¹ * B * (G t)⁻¹)) t := by
  simpa [Function.comp_def, ContinuousLinearMap.mulLeftRight_apply,
    nonsing_inv_eq_ringInverse] using! (hasFDerivAt_ringInverse hu.unit).comp_hasDerivAt t h

/-- Entrywise form of the inverse variation formula. -/
theorem hasDerivAt_inv_entry {G : 𝕜 → Matrix n n 𝕜} {B : Matrix n n 𝕜} {t : 𝕜}
    (h : ∀ i j, HasDerivAt (fun s => G s i j) (B i j) t) (hu : (G t).det ≠ 0) (i j : n) :
    HasDerivAt (fun s => (G s)⁻¹ i j) (-((G t)⁻¹ * B * (G t)⁻¹) i j) t := by
  have hd : HasDerivAt G B t := hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (h i)
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (hd.matrix_inv (G t |>.isUnit_iff_isUnit_det.mpr
    hu.isUnit)) i) j

end Derivative

open scoped Matrix.Norms.Elementwise

/-- The same inversion theorem for the entrywise norm. -/
theorem contDiffAt_inv_of_det_ne_zero {A : Matrix n n 𝕜} (h : A.det ≠ 0) :
    ContDiffAt 𝕜 k (fun B => B⁻¹) A := by
  open Matrix.Norms.L2Operator in
    let e : (n → n → 𝕜) ≃L[𝕜] Matrix n n 𝕜 := .refl ..
    let x : n → n → 𝕜 := A
    have hi : ContDiffAt 𝕜 k (fun B => B⁻¹) (e x) := (analyticAt_inv_of_det_ne_zero h).contDiffAt
    exact e.symm.contDiff.contDiffAt.comp x (hi.comp x e.contDiff.contDiffAt)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {A : X → Matrix n n 𝕜} {x : X} {s : Set X}

/-- Smooth entries of an invertible matrix give smooth entries of its inverse. -/
lemma contDiffAt_inv_entry (h : ∀ i j, ContDiffAt 𝕜 k (fun y => A y i j) x)
    (hu : (A x).det ≠ 0) (i j : n) :
    ContDiffAt 𝕜 k (fun y => (A y)⁻¹ i j) x := by
  have hA : ContDiffAt 𝕜 k A x := contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (h i)
  exact contDiffAt_pi.mp (contDiffAt_pi.mp ((contDiffAt_inv_of_det_ne_zero hu).comp x hA) i) j

/-- Entrywise inversion within an arbitrary subset of the parameter space. -/
lemma contDiffWithinAt_inv_entry (h : ∀ i j, ContDiffWithinAt 𝕜 k (fun y => A y i j) s x)
    (hu : (A x).det ≠ 0) (i j : n) :
    ContDiffWithinAt 𝕜 k (fun y => (A y)⁻¹ i j) s x := by
  have hA : ContDiffWithinAt 𝕜 k A s x :=
    contDiffWithinAt_pi.mpr fun i => contDiffWithinAt_pi.mpr (h i)
  have hi := (contDiffAt_inv_of_det_ne_zero hu).comp_contDiffWithinAt x hA
  exact contDiffWithinAt_pi.mp (contDiffWithinAt_pi.mp hi i) j

/-- Entrywise inversion on a set needs no extension to a globally invertible family. -/
lemma contDiffOn_inv_entry (h : ∀ i j, ContDiffOn 𝕜 k (fun y => A y i j) s)
    (hu : ∀ x ∈ s, (A x).det ≠ 0) (i j : n) :
    ContDiffOn 𝕜 k (fun y => (A y)⁻¹ i j) s := by
  exact fun x hx => contDiffWithinAt_inv_entry (A := A) (fun i j => h i j x hx) (hu x hx) i j

end Matrix
