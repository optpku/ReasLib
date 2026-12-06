/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Matrix.CirculantApproximation

/-!
# Circulant approximation of a real matrix

The generating coefficients are the Frobenius inner products with the powers
of the circulant right shift, divided by the matrix dimension. Viewed over
`ℂ`, the resulting circulant minimizes Frobenius distance to the input
over all complex circulant matrices.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius BigOperators

namespace Matrix

/-- The circulant approximation of a real square matrix. -/
@[expose]
def bestCirculantApproximation {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.circulant (Matrix.circulantFrobeniusCoeffs A)

/- vogel | Chap05.Prop_5_20 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Prop_5_20.Approximation
Proposition 5.20 together with Definition 5.19 gives optimality of the explicit
real circulant approximation after complexification.
-/
#check (_root_.Matrix.circulantFrobeniusApproximation_isBest :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
    Matrix.IsBestCirculantApproximation (A.map Complex.ofReal)
      ((Matrix.circulantFrobeniusApproximation A).map Complex.ofReal))

#check (_root_.Matrix.circulantFrobeniusCoeffs :
  ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ)

#check (_root_.Matrix.circulantFrobeniusCoeffs_apply :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n),
    Matrix.circulantFrobeniusCoeffs A j =
      (1 / (n : ℝ)) * inner ℝ A (Matrix.circulantRightShift n ^ (j : ℕ)))

#check (_root_.Matrix.circulantFrobeniusApproximation :
  ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.Matrix.circulantFrobeniusApproximation_eq_circulant_coeffs :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
    Matrix.bestCirculantApproximation A =
      Matrix.circulant (fun j : Fin n ↦
        (1 / (n : ℝ)) * inner ℝ A (Matrix.circulantRightShift n ^ (j : ℕ))))

#check (_root_.Matrix.circulantFrobeniusApproximation_mem_circulantMatrices :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
    (Matrix.bestCirculantApproximation A).map Complex.ofReal ∈ Matrix.circulantMatrices n)

#check (_root_.Matrix.circulantFrobeniusApproximation_isMinOn :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
    IsMinOn (Matrix.circulantApproximationObjective (A.map Complex.ofReal))
      (Matrix.circulantMatrices n) ((Matrix.bestCirculantApproximation A).map Complex.ofReal))

#check (_root_.Matrix.map_circulantRightShift_pow Complex.ofRealHom :
  ∀ {n : ℕ} (j : ℕ),
    ((Matrix.circulantRightShift (α := ℝ) n) ^ j).map Complex.ofReal =
      (Matrix.circulantRightShift (α := ℂ) n) ^ j)

#check (_root_.Matrix.frobenius_inner_map_ofReal :
  ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ),
    inner ℂ (A.map Complex.ofReal) (B.map Complex.ofReal) = Complex.ofReal (inner ℝ A B))

#check (_root_.Matrix.inner_complexified_circulantRightShift_powers :
  ∀ {n : ℕ} (j k : Fin n),
    inner ℂ (((Matrix.circulantRightShift (α := ℝ) n) ^ (j : ℕ)).map Complex.ofReal)
      (((Matrix.circulantRightShift (α := ℝ) n) ^ (k : ℕ)).map Complex.ofReal) =
        if j = k then (n : ℂ) else 0)

#check (_root_.Matrix.sum_smul_circulant_single_one_eq :
  ∀ {n : ℕ} (c : Fin n → ℂ),
    ∑ j : Fin n, c j • Matrix.circulant (Pi.single j (1 : ℂ)) = Matrix.circulant c)

#check (_root_.Matrix.circulantRightShift_pow_eq_circulant_single_one :
  ∀ {n : ℕ} (j : Fin n),
    (Matrix.circulantRightShift (α := ℂ) n) ^ (j : ℕ) = Matrix.circulant (Pi.single j (1 : ℂ)))

#check (_root_.Matrix.circulant_eq_sum_circulantRightShift_pow :
  ∀ {n : ℕ} (c : Fin n → ℂ),
    Matrix.circulant c =
      ∑ j : Fin n, c j • (Matrix.circulantRightShift (α := ℂ) n ^ (j : ℕ)))

end Matrix
