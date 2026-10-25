import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_12
import ReasLib.Analysis.Matrix.Spectahedron
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c4f7e8dcfcab34bcfb7bc047



                                                                               

section

variable {n : ℕ}

                                                                                             
                                    

def recovered_0 (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  Matrix.PosSemidef ∩ {X | Matrix.trace X = 1}


example : @recovered_0 = (by first | exact @_root_.spectahedron | (apply _root_.spectahedron <;> assumption) | (intros; apply _root_.spectahedron <;> assumption)) := rfl
#print axioms recovered_0

                                                                                           
                                                                                   
                                                                                               

theorem recovered_1 (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ γ[n] ↔ X.PosSemidef ∧ Matrix.trace X = 1 := by
  first
  | exact _root_.mem_spectahedron_iff
  | exact _root_.mem_spectahedron_iff (X := X)
  | solve | apply _root_.mem_spectahedron_iff <;> assumption
  | solve | symm; apply _root_.mem_spectahedron_iff <;> assumption

#print axioms recovered_1
end



end Recovery_F_c4f7e8dcfcab34bcfb7bc047
