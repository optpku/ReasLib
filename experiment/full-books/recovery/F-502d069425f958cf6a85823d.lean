import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_19
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_502d069425f958cf6a85823d

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





                                                                               

open scoped BigOperators Matrix Matrix.Norms.Frobenius

                                                                                       
                                                               
                                                                                              
                                                                                                
                                                                                         
                                                                  
                                                                                           
                                                                                              
                                                                                       
                                     

section

open Matrix InnerProductSpace
open WithLp (toLp)

variable {m n : ℕ}

local notation "Em" => EuclideanSpace ℝ (Fin m)
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "𝕊" => symmetricMatrices n


private noncomputable def recovered_0 (A : Fin m → 𝕊) : Em →ₗ[ℝ] 𝕊 where
  toFun x := ∑ i, x i • A i
  map_add' x y := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp [Finset.smul_sum, smul_smul]

                                                                                              

example : @recovered_0 = (by first | exact @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSymmetricMatrixLinear") | (apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSymmetricMatrixLinear") <;> assumption) | (intros; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSymmetricMatrixLinear") <;> assumption)) := rfl
#print axioms recovered_0
private noncomputable abbrev affineSymmetricMatrixLinear (A : Fin m → 𝕊) : Em →ₗ[ℝ] 𝕊 where
  toFun x := ∑ i, x i • A i
  map_add' x y := by
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp [Finset.smul_sum, smul_smul]

                                                                                              

noncomputable def recovered_1 (A0 : 𝕊) (A : Fin m → 𝕊) : Em →ᵃ[ℝ] 𝕊 :=
  AffineMap.const ℝ Em A0 + (affineSymmetricMatrixLinear A).toAffineMap

                                                                                 
                     

example : @recovered_1 = (by first | exact @_root_.affineSymmetricMatrixMap | (apply _root_.affineSymmetricMatrixMap <;> assumption) | (intros; apply _root_.affineSymmetricMatrixMap <;> assumption)) := rfl
#print axioms recovered_1
noncomputable abbrev affineSymmetricMatrixMap (A0 : 𝕊) (A : Fin m → 𝕊) : Em →ᵃ[ℝ] 𝕊 :=
  AffineMap.const ℝ Em A0 + (affineSymmetricMatrixLinear A).toAffineMap

                                                                                 
                     

@[simp] theorem recovered_2 (A0 : 𝕊) (A : Fin m → 𝕊) (x : Em) :
    affineSymmetricMatrixMap A0 A x = A0 + ∑ i, x i • A i := by
  first
  | exact _root_.affineSymmetricMatrixMap_apply
  | exact _root_.affineSymmetricMatrixMap_apply (A0 := A0) (A := A) (x := x)
  | solve | apply _root_.affineSymmetricMatrixMap_apply <;> assumption
  | solve | symm; apply _root_.affineSymmetricMatrixMap_apply <;> assumption

#print axioms recovered_2
alias «affineSymmetricMatrixMap_apply» := recovered_2

noncomputable def recovered_3 (A : Fin m → 𝕊) (y : En) : Em :=
  toLp 2 (fun i ↦ dotProduct y (((A i : 𝕊) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y))

                                                                                        
             

example : @recovered_3 = (by first | exact @_root_.affineSpectralSubgradientVector | (apply _root_.affineSpectralSubgradientVector <;> assumption) | (intros; apply _root_.affineSpectralSubgradientVector <;> assumption)) := rfl
#print axioms recovered_3
noncomputable abbrev affineSpectralSubgradientVector (A : Fin m → 𝕊) (y : En) : Em :=
  toLp 2 (fun i ↦ dotProduct y (((A i : 𝕊) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y))

                                                                                        
             

@[simp] theorem recovered_4
    (A : Fin m → 𝕊) (y : En) (i : Fin m) :
    affineSpectralSubgradientVector A y i =
      dotProduct y (((A i : 𝕊) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) := by
  first
  | exact _root_.affineSpectralSubgradientVector_apply
  | exact _root_.affineSpectralSubgradientVector_apply (A := A) (y := y) (i := i)
  | solve | apply _root_.affineSpectralSubgradientVector_apply <;> assumption
  | solve | symm; apply _root_.affineSpectralSubgradientVector_apply <;> assumption

#print axioms recovered_4
alias «affineSpectralSubgradientVector_apply» := recovered_4
section

variable [NeZero n]

                                                                                                   
                             

noncomputable def recovered_5
    (A0 : 𝕊) (A : Fin m → 𝕊) : Em → ℝ :=
  fun x ↦ symmetricMaxEigenvalue (affineSymmetricMatrixMap A0 A x)

                                                                           
                                                            
                                                                                

example : @recovered_5 = (by first | exact @_root_.affineSymmetricMaxEigenvalue | (apply _root_.affineSymmetricMaxEigenvalue <;> assumption) | (intros; apply _root_.affineSymmetricMaxEigenvalue <;> assumption)) := rfl
#print axioms recovered_5
noncomputable abbrev affineSymmetricMaxEigenvalue
    (A0 : 𝕊) (A : Fin m → 𝕊) : Em → ℝ :=
  fun x ↦ symmetricMaxEigenvalue (affineSymmetricMatrixMap A0 A x)

                                                                           
                                                            
                                                                                

@[simp] theorem recovered_6
    (A0 : 𝕊) (A : Fin m → 𝕊) (x : Em) :
    affineSymmetricMaxEigenvalue A0 A x =
      symmetricMaxEigenvalue (A0 + ∑ i, x i • A i) := by
  first
  | exact _root_.affineSymmetricMaxEigenvalue_apply
  | exact _root_.affineSymmetricMaxEigenvalue_apply (A0 := A0) (A := A) (x := x)
  | solve | apply _root_.affineSymmetricMaxEigenvalue_apply <;> assumption
  | solve | symm; apply _root_.affineSymmetricMaxEigenvalue_apply <;> assumption

#print axioms recovered_6
alias «affineSymmetricMaxEigenvalue_apply» := recovered_6
omit [NeZero n] in
                                                                                              
                                        

private lemma recovered_7
    (y : En) (X : 𝕊) :
    ((toDualMap ℝ 𝕊 (symmetricRankOne y) : Module.Dual ℝ 𝕊) X : ℝ) =
      dotProduct y (((X : 𝕊) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.symmetricRankOneDualPairing_eq_quadraticForm")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.symmetricRankOneDualPairing_eq_quadraticForm") (y := y) (X := X)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.symmetricRankOneDualPairing_eq_quadraticForm") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.symmetricRankOneDualPairing_eq_quadraticForm") <;> assumption

#print axioms recovered_7
alias «symmetricRankOneDualPairing_eq_quadraticForm» := recovered_7
omit [NeZero n] in
                                                                                               
                                                                                 

private lemma recovered_8
    (A : Fin m → 𝕊) (x : Em) (y : En) :
    ((toDualMap ℝ 𝕊 (symmetricRankOne y) : Module.Dual ℝ 𝕊)
        (affineSymmetricMatrixLinear A x) : ℝ) =
      ∑ i, x i * dotProduct y (((A i : 𝕊) : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.rankOnePairing_affineSymmetricMatrixLinear")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.rankOnePairing_affineSymmetricMatrixLinear") (A := A) (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.rankOnePairing_affineSymmetricMatrixLinear") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.rankOnePairing_affineSymmetricMatrixLinear") <;> assumption

#print axioms recovered_8
alias «rankOnePairing_affineSymmetricMatrixLinear» := recovered_8
omit [NeZero n] in
                                                                                    
                                                                                                
                       

private lemma recovered_9
    (A : Fin m → 𝕊) (y : En) :
    (affineSymmetricMatrixLinear A).dualMap
        (toDualMap ℝ 𝕊 (symmetricRankOne y) : Module.Dual ℝ 𝕊) =
      toDualMap ℝ Em (affineSpectralSubgradientVector A y) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSymmetricMatrixLinear_dualMap_rankOne_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSymmetricMatrixLinear_dualMap_rankOne_eq") (A := A) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSymmetricMatrixLinear_dualMap_rankOne_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSymmetricMatrixLinear_dualMap_rankOne_eq") <;> assumption

#print axioms recovered_9
alias «affineSymmetricMatrixLinear_dualMap_rankOne_eq» := recovered_9
omit [NeZero n] in
                                                                         
                    

private lemma recovered_10
    (A0 : 𝕊) (A : Fin m → 𝕊) :
    (affineSymmetricMatrixMap A0 A).linear = affineSymmetricMatrixLinear A := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSymmetricMatrixMap_linear_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSymmetricMatrixMap_linear_eq") (A0 := A0) (A := A)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSymmetricMatrixMap_linear_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSymmetricMatrixMap_linear_eq") <;> assumption

#print axioms recovered_10
alias «affineSymmetricMatrixMap_linear_eq» := recovered_10

private lemma recovered_11
    (X : 𝕊) (y : En) (hy_norm : ‖y‖ = 1)
    (hy_eigen : X *ᵥ y = symmetricMaxEigenvalue X • y) :
    ((toDualMap ℝ 𝕊 (symmetricRankOne y) : StrongDual ℝ 𝕊) : Module.Dual ℝ 𝕊) ∈
      subdifferential (fun Z : 𝕊 ↦ ((symmetricMaxEigenvalue Z : ℝ) : EReal)) X := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.rankOne_mem_ownerSubdifferential_symmetricMaxEigenvalue")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.rankOne_mem_ownerSubdifferential_symmetricMaxEigenvalue") (X := X) (y := y) (hy_norm := hy_norm) (hy_eigen := hy_eigen)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.rankOne_mem_ownerSubdifferential_symmetricMaxEigenvalue") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.rankOne_mem_ownerSubdifferential_symmetricMaxEigenvalue") <;> assumption

#print axioms recovered_11
alias «rankOne_mem_ownerSubdifferential_symmetricMaxEigenvalue» := recovered_11

private lemma recovered_12
    (A0 : 𝕊) (A : Fin m → 𝕊) (x : Em) (y : En) (hy_norm : ‖y‖ = 1)
    (hy_eigen :
      affineSymmetricMatrixMap A0 A x *ᵥ y =
        symmetricMaxEigenvalue (affineSymmetricMatrixMap A0 A x) • y) :
    affineSpectralSubgradientVector A y ∈
      euclideanSubdifferentialAt (affineSymmetricMaxEigenvalue A0 A) x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSpectralSubgradientVector_mem_subdifferential_via_pullback")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSpectralSubgradientVector_mem_subdifferential_via_pullback") (A0 := A0) (A := A) (x := x) (y := y) (hy_norm := hy_norm) (hy_eigen := hy_eigen)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSpectralSubgradientVector_mem_subdifferential_via_pullback") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_28.0.affineSpectralSubgradientVector_mem_subdifferential_via_pullback") <;> assumption

#print axioms recovered_12
alias «affineSpectralSubgradientVector_mem_subdifferential_via_pullback» := recovered_12

theorem recovered_13
    (A0 : 𝕊) (A : Fin m → 𝕊) (x : Em) (y : En) (hy_norm : ‖y‖ = 1)
    (hy_eigen :
      (A0 + ∑ i, x i • A i) *ᵥ y =
        symmetricMaxEigenvalue (A0 + ∑ i, x i • A i) • y) :
    affineSpectralSubgradientVector A y ∈
      euclideanSubdifferentialAt
        (fun z : Em ↦ symmetricMaxEigenvalue (A0 + ∑ i, z i • A i)) x := by
  first
  | exact _root_.affineSpectralSubgradientVector_mem_euclideanSubdifferentialAt
  | exact _root_.affineSpectralSubgradientVector_mem_euclideanSubdifferentialAt (A0 := A0) (A := A) (x := x) (y := y) (hy_norm := hy_norm) (hy_eigen := hy_eigen)
  | solve | apply _root_.affineSpectralSubgradientVector_mem_euclideanSubdifferentialAt <;> assumption
  | solve | symm; apply _root_.affineSpectralSubgradientVector_mem_euclideanSubdifferentialAt <;> assumption

#print axioms recovered_13
alias «affineSpectralSubgradientVector_mem_euclideanSubdifferentialAt_affineSymmetricMaxEigenvalue» := recovered_13
end
end



end Recovery_F_502d069425f958cf6a85823d
