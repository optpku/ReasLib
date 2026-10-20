import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_30
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Group.Submodule
import ReasLib.Analysis.Convex.SpectralSubdifferential
import ReasLib.Analysis.Matrix.Spectrum
import ReasLib.Analysis.Matrix.Symmetric
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a9a648ae6141df44a4ce048c








                                                                               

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

                                                                                                 
                                                                                       
                                                                                  

private theorem recovered_0 (v : E) :
    vecMulVec v v ∈ symmetricMatrices n := by
  first
  | exact _root_.rankOneMatrix_mem_symmetricMatrices
  | exact _root_.rankOneMatrix_mem_symmetricMatrices (v := v)
  | solve | apply _root_.rankOneMatrix_mem_symmetricMatrices <;> assumption
  | solve | symm; apply _root_.rankOneMatrix_mem_symmetricMatrices <;> assumption

#print axioms recovered_0
alias «rankOneMatrix_mem_symmetricMatrices» := recovered_0

def recovered_1 (v : E) : 𝕊 :=
  ⟨vecMulVec v v, rankOneMatrix_mem_symmetricMatrices v⟩

                                                                                    

example : @recovered_1 = (by first | exact @_root_.symmetricRankOne | (apply _root_.symmetricRankOne <;> assumption) | (intros; apply _root_.symmetricRankOne <;> assumption)) := rfl
#print axioms recovered_1
abbrev symmetricRankOne (v : E) : 𝕊 :=
  ⟨vecMulVec v v, rankOneMatrix_mem_symmetricMatrices v⟩

                                                                                    

@[simp] theorem recovered_2 (v : E) :
    ((symmetricRankOne v : 𝕊) : Matrix (Fin n) (Fin n) ℝ) = vecMulVec v v := by
  first
  | exact _root_.coe_symmetricRankOne
  | exact _root_.coe_symmetricRankOne (v := v)
  | solve | apply _root_.coe_symmetricRankOne <;> assumption
  | solve | symm; apply _root_.coe_symmetricRankOne <;> assumption

#print axioms recovered_2
alias «coe_symmetricRankOne» := recovered_2
section

variable [NeZero n]

                                                                                               
                                                           

noncomputable def recovered_3 (X : 𝕊) : ℝ :=
  X.property.isHermitian.eigenvalues₀ 0

                                                                                               

example : @recovered_3 = (by first | exact @_root_.symmetricMaxEigenvalue | (apply _root_.symmetricMaxEigenvalue <;> assumption) | (intros; apply _root_.symmetricMaxEigenvalue <;> assumption)) := rfl
#print axioms recovered_3
noncomputable abbrev symmetricMaxEigenvalue (X : 𝕊) : ℝ :=
  X.property.isHermitian.eigenvalues₀ 0

                                                                                               

@[simp] theorem recovered_4 (X : 𝕊) :
    symmetricMaxEigenvalue X = X.property.isHermitian.eigenvalues₀ 0 := by
  first
  | exact _root_.symmetricMaxEigenvalue_eq_eigenvalues
  | exact _root_.symmetricMaxEigenvalue_eq_eigenvalues (X := X)
  | solve | apply _root_.symmetricMaxEigenvalue_eq_eigenvalues <;> assumption
  | solve | symm; apply _root_.symmetricMaxEigenvalue_eq_eigenvalues <;> assumption

#print axioms recovered_4
alias «symmetricMaxEigenvalue_eq_eigenvalues» := recovered_4
omit [NeZero n] in
                                                                                           
                                           

private lemma recovered_5 (v : E) (X Y : 𝕊) :
    ((InnerProductSpace.toDualMap ℝ 𝕊 (symmetricRankOne v) : Module.Dual ℝ 𝕊) (Y - X) : ℝ) =
      dotProduct v ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) -
        dotProduct v ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) := by
  first
  | exact _root_.symmetricRankOneDualPairing_sub_eq
  | exact _root_.symmetricRankOneDualPairing_sub_eq (v := v) (X := X) (Y := Y)
  | solve | apply _root_.symmetricRankOneDualPairing_sub_eq <;> assumption
  | solve | symm; apply _root_.symmetricRankOneDualPairing_sub_eq <;> assumption

#print axioms recovered_5
alias «symmetricRankOneDualPairing_sub_eq» := recovered_5

private lemma recovered_6
    (X : 𝕊) (v : E) (hv_norm : ‖v‖ = 1)
    (hv_eigen : X *ᵥ v = symmetricMaxEigenvalue X • v) :
    dotProduct v ((X : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) = symmetricMaxEigenvalue X := by
                                                                                           
  have hdotself : dotProduct v v = ‖v‖ ^ 2 := by
    have hinner : inner ℝ v v = dotProduct v v :=
      EuclideanSpace.inner_eq_star_dotProduct v v
    rw [← hinner]
    exact real_inner_self_eq_norm_sq v
  have hdotself_one : dotProduct v v = 1 := by
    nlinarith [hdotself, hv_norm]
  have hpair := congrArg (fun w ↦ dotProduct v w) hv_eigen
  simpa [hdotself_one] using hpair
#print axioms recovered_6
alias «quadraticForm_eq_symmetricMaxEigenvalue_of_eigenvector» := recovered_6

private lemma recovered_7
    (Y : 𝕊) (u : E) (hu_norm : ‖u‖ = 1) :
    dotProduct u ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) ≤ symmetricMaxEigenvalue Y := by
  first
  | exact _root_.quadraticForm_le_symmetricMaxEigenvalue_of_unit
  | exact _root_.quadraticForm_le_symmetricMaxEigenvalue_of_unit (Y := Y) (u := u) (hu_norm := hu_norm)
  | solve | apply _root_.quadraticForm_le_symmetricMaxEigenvalue_of_unit <;> assumption
  | solve | symm; apply _root_.quadraticForm_le_symmetricMaxEigenvalue_of_unit <;> assumption

#print axioms recovered_7
alias «quadraticForm_le_symmetricMaxEigenvalue_of_unit» := recovered_7

theorem recovered_8
    (X : 𝕊) (v : E) (hv_norm : ‖v‖ = 1)
    (hv_eigen : X *ᵥ v = symmetricMaxEigenvalue X • v) :
    symmetricRankOne v ∈ euclideanSubdifferentialAt symmetricMaxEigenvalue X := by
  first
  | exact _root_.symmetricRankOne_mem_euclideanSubdifferentialAt_symmetricMaxEigenvalue
  | exact _root_.symmetricRankOne_mem_euclideanSubdifferentialAt_symmetricMaxEigenvalue (X := X) (v := v) (hv_norm := hv_norm) (hv_eigen := hv_eigen)
  | solve | apply _root_.symmetricRankOne_mem_euclideanSubdifferentialAt_symmetricMaxEigenvalue <;> assumption
  | solve | symm; apply _root_.symmetricRankOne_mem_euclideanSubdifferentialAt_symmetricMaxEigenvalue <;> assumption

#print axioms recovered_8
alias «symmetricRankOne_mem_euclideanSubdifferentialAt_symmetricMaxEigenvalue» := recovered_8
end

end SymmetricMatrices


end


end Recovery_F_a9a648ae6141df44a4ce048c
