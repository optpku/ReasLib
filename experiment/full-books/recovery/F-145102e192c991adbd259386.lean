import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_1
import ReasLib.Analysis.Matrix.Spectrum
import ReasLib.Analysis.Matrix.Symmetric
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_145102e192c991adbd259386



                                                                               

open Matrix

noncomputable section

section

variable {n : ℕ}

                                            
                                                                                              
                       

theorem Matrix.IsSymm.recovered_0 {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    X.IsHermitian := by
  first
  | exact _root_.Matrix.IsSymm.isHermitian_of_real
  | exact _root_.Matrix.IsSymm.isHermitian_of_real (X := X) (hX := hX)
  | solve | apply _root_.Matrix.IsSymm.isHermitian_of_real <;> assumption
  | solve | symm; apply _root_.Matrix.IsSymm.isHermitian_of_real <;> assumption

#print axioms Matrix.IsSymm.recovered_0

theorem recovered_1
    (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsSymm) :
    ∃ U : Matrix.orthogonalGroup (Fin n) ℝ,
      X = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal (hX.isHermitian_of_real.eigenvalues) *
        (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  first
  | exact _root_.symmetric_matrix_exists_orthogonal_diagonalization
  | exact _root_.symmetric_matrix_exists_orthogonal_diagonalization (X := X) (hX := hX)
  | solve | apply _root_.symmetric_matrix_exists_orthogonal_diagonalization <;> assumption
  | solve | symm; apply _root_.symmetric_matrix_exists_orthogonal_diagonalization <;> assumption

#print axioms recovered_1
end


end


end Recovery_F_145102e192c991adbd259386
