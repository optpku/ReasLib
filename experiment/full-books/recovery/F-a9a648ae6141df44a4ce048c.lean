import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a9a648ae6141df44a4ce048c

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name








-- Declarations for this item will be appended below by the statement pipeline.

open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace

noncomputable section

section SymmetricMatrices

open Matrix
open Matrix.IsHermitian

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "𝕊" => symmetricMatrices n
local notation "euclideanSubdifferentialAt" =>
  fun f x ↦ euclideanSubdifferential (fun y ↦ (f y : EReal)) x

/- Proposition 3.4 is `source-facing` in the chapter spectral-subdifferential API. The ambient
owner object for the matrix variable is the canonical submodule `symmetricMatrices n = 𝕊^n` from
Definition 1.30, while the spectral owner data comes from mathlib's
`Matrix.IsHermitian.eigenvalues`. The public declarations below keep the book's
maximum-eigenvalue function and rank-one symmetric matrix as the source-facing views derived from
those owners. -/

-- Semantic recall: current mathlib search exposes Rayleigh/eigenvector and symmetric-projection
-- lemmas, but not this subdifferential statement directly, so the chapter-local source-facing API
-- remains the correct owner surface here.

recall euclideanSubdifferential

-- Proof sketch: the project owner criterion `mem_symmetricMatrices_iff` identifies membership in
-- `𝕊^n` with symmetry. The transpose of `vvᵀ` is again `vvᵀ` by `transpose_vecMulVec`.
/-  The real rank-one matrix `vvᵀ` belongs to the symmetric-matrix space `𝕊^n`. -/

private theorem recovered_0 (v : E) :
    vecMulVec v v ∈ symmetricMatrices n := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4.0.rankOneMatrix_mem_symmetricMatrices")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4.0.rankOneMatrix_mem_symmetricMatrices") (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4.0.rankOneMatrix_mem_symmetricMatrices") <;> assumption

#print axioms recovered_0
abbrev rankOneMatrix_mem_symmetricMatrices := @recovered_0

def recovered_1 (v : E) : 𝕊 :=
  ⟨vecMulVec v v, rankOneMatrix_mem_symmetricMatrices v⟩

/-  Coercing `symmetricRankOne v` to a matrix recovers the rank-one matrix `vvᵀ`. -/

example : @recovered_1 = @_root_.symmetricRankOne := rfl
#print axioms recovered_1

@[simp] theorem recovered_2 (v : E) :
    ((symmetricRankOne v : 𝕊) : Matrix (Fin n) (Fin n) ℝ) = vecMulVec v v := by
  first
  | exact _root_.coe_symmetricRankOne
  | exact _root_.coe_symmetricRankOne (v := v)
  | solve | apply _root_.coe_symmetricRankOne <;> assumption

#print axioms recovered_2
section

variable [NeZero n]

/-  `symmetricMaxEigenvalue X` is the largest eigenvalue of the symmetric matrix `X`, using the
canonical descending ordering of the Hermitian spectrum. -/

noncomputable def recovered_3 (X : 𝕊) : ℝ :=
  X.property.isHermitian.eigenvalues₀ 0

/-  `symmetricMaxEigenvalue` is the `0`-th entry of the canonical Hermitian eigenvalue list. -/

example : @recovered_3 = @_root_.symmetricMaxEigenvalue := rfl
#print axioms recovered_3

@[simp] theorem recovered_4 (X : 𝕊) :
    symmetricMaxEigenvalue X = X.property.isHermitian.eigenvalues₀ 0 := by
  first
  | exact _root_.symmetricMaxEigenvalue_eq_eigenvalues
  | exact _root_.symmetricMaxEigenvalue_eq_eigenvalues (X := X)
  | solve | apply _root_.symmetricMaxEigenvalue_eq_eigenvalues <;> assumption

#print axioms recovered_4
omit [NeZero n] in
/-  Helper for Proposition 3.4: the Riesz pairing with the rank-one matrix `vvᵀ` equals the
corresponding quadratic-form difference. -/

private lemma recovered_5 (v : E) (X Y : 𝕊) :
    ((InnerProductSpace.toDualMap ℝ 𝕊 (symmetricRankOne v) : Module.Dual ℝ 𝕊) (Y - X) : ℝ) =
      dotProduct v ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) -
        dotProduct v ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4.0.symmetricRankOneDualPairing_sub_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4.0.symmetricRankOneDualPairing_sub_eq") (v := v) (X := X) (Y := Y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4.0.symmetricRankOneDualPairing_sub_eq") <;> assumption

#print axioms recovered_5

private lemma recovered_6
    (X : 𝕊) (v : E) (hv_norm : ‖v‖ = 1)
    (hv_eigen : X *ᵥ v = symmetricMaxEigenvalue X • v) :
    dotProduct v ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) = symmetricMaxEigenvalue X := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4.0.quadraticForm_eq_symmetricMaxEigenvalue_of_eigenvector")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4.0.quadraticForm_eq_symmetricMaxEigenvalue_of_eigenvector") (X := X) (v := v) (hv_norm := hv_norm) (hv_eigen := hv_eigen)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4.0.quadraticForm_eq_symmetricMaxEigenvalue_of_eigenvector") <;> assumption

#print axioms recovered_6

private lemma recovered_7
    (Y : 𝕊) (u : E) (hu_norm : ‖u‖ = 1) :
    dotProduct u ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) ≤ symmetricMaxEigenvalue Y := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4.0.quadraticForm_le_symmetricMaxEigenvalue_of_unit")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4.0.quadraticForm_le_symmetricMaxEigenvalue_of_unit") (Y := Y) (u := u) (hu_norm := hu_norm)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4.0.quadraticForm_le_symmetricMaxEigenvalue_of_unit") <;> assumption

#print axioms recovered_7

theorem recovered_8
    (X : 𝕊) (v : E) (hv_norm : ‖v‖ = 1)
    (hv_eigen : X *ᵥ v = symmetricMaxEigenvalue X • v) :
    symmetricRankOne v ∈ euclideanSubdifferentialAt symmetricMaxEigenvalue X := by
  first
  | exact _root_.symmetricRankOne_mem_euclideanSubdifferentialAt_symmetricMaxEigenvalue
  | exact _root_.symmetricRankOne_mem_euclideanSubdifferentialAt_symmetricMaxEigenvalue (X := X) (v := v) (hv_norm := hv_norm) (hv_eigen := hv_eigen)
  | solve | apply _root_.symmetricRankOne_mem_euclideanSubdifferentialAt_symmetricMaxEigenvalue <;> assumption

#print axioms recovered_8
end

end SymmetricMatrices


end


end Recovery_F_a9a648ae6141df44a4ce048c
