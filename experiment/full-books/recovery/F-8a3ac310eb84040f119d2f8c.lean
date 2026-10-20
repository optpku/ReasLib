import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_7
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1
import ReasLib.Analysis.InnerProductSpace.UnitBall
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_8a3ac310eb84040f119d2f8c

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



                                                                               

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                           
                     

private def recovered_0 (x : E) : E :=
  (Real.sqrt (1 + ‖x‖ ^ (2 : ℕ)))⁻¹ • x

                                                                                                
                                                  

theorem recovered_owner_equation_0 (x : E) : recovered_0 (x := x) = ((_root_.OpenPartialHomeomorph.univUnitBall : E → E) x) := by rfl
#print axioms recovered_owner_equation_0
#print axioms recovered_0
private abbrev radialUnitBallMap (x : E) : E :=
  (Real.sqrt (1 + ‖x‖ ^ (2 : ℕ)))⁻¹ • x

                                                                                                
                                                  

private lemma recovered_1 (x : E) :
    HasFDerivAt
      (fun y : E ↦ Real.sqrt (1 + ‖y‖ ^ (2 : ℕ)))
      ((innerSL ℝ) (radialUnitBallMap x))
      x := by
  first
  | exact _root_.hasFDerivAt_sqrtOneAddSqNorm
  | exact _root_.hasFDerivAt_sqrtOneAddSqNorm (x := x)
  | solve | apply _root_.hasFDerivAt_sqrtOneAddSqNorm <;> assumption
  | solve | symm; apply _root_.hasFDerivAt_sqrtOneAddSqNorm <;> assumption

#print axioms recovered_1
alias «hasFDerivAt_sqrtOneAddSqNorm» := recovered_1

private lemma recovered_2 (x : E) :
    fderiv ℝ (fun y : E ↦ Real.sqrt (1 + ‖y‖ ^ (2 : ℕ))) x = (innerSL ℝ) (radialUnitBallMap x) := by
  first
  | exact _root_.fderiv_sqrtOneAddSqNorm_eq
  | exact _root_.fderiv_sqrtOneAddSqNorm_eq (x := x)
  | solve | apply _root_.fderiv_sqrtOneAddSqNorm_eq <;> assumption
  | solve | symm; apply _root_.fderiv_sqrtOneAddSqNorm_eq <;> assumption

#print axioms recovered_2
alias «fderiv_sqrtOneAddSqNorm_eq» := recovered_2

private lemma recovered_3 (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
  -- Differentiate the identity and then scale by the fixed direction `d`.
  simpa [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x

/-  Helper for Proposition 5.7: normalize the inverse-square-root line coefficient into the cubic
inverse form used by the radial derivative estimate. -/

#print axioms recovered_3
alias «hasDerivAt_affineLine» := recovered_3

private lemma recovered_4 (z d : E) :
    -(inner ℝ (radialUnitBallMap z) d) / Real.sqrt (1 + ‖z‖ ^ (2 : ℕ)) ^ (2 : ℕ) =
      -(((Real.sqrt (1 + ‖z‖ ^ (2 : ℕ)) ^ (3 : ℕ))⁻¹ : ℝ) * inner ℝ z d) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.InnerProductSpace.UnitBall.0.radialLineInvCoeff_eq")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.InnerProductSpace.UnitBall.0.radialLineInvCoeff_eq") (z := z) (d := d)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.InnerProductSpace.UnitBall.0.radialLineInvCoeff_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.InnerProductSpace.UnitBall.0.radialLineInvCoeff_eq") <;> assumption

#print axioms recovered_4
alias «radialLineInvCoeff_eq» := recovered_4

private lemma recovered_5 (x d : E) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ (Real.sqrt (1 + ‖x + s • d‖ ^ (2 : ℕ)))⁻¹)
      (-(((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)) ^ (3 : ℕ))⁻¹ : ℝ) *
        inner ℝ (x + t • d) d))
      t := by
  first
  | exact _root_.hasDerivAt_invSqrtOneAddSqNormAlongLine
  | exact _root_.hasDerivAt_invSqrtOneAddSqNormAlongLine (x := x) (d := d) (t := t)
  | solve | apply _root_.hasDerivAt_invSqrtOneAddSqNormAlongLine <;> assumption
  | solve | symm; apply _root_.hasDerivAt_invSqrtOneAddSqNormAlongLine <;> assumption

#print axioms recovered_5
alias «hasDerivAt_invSqrtOneAddSqNormAlongLine» := recovered_5

private lemma recovered_6 (x d : E) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ radialUnitBallMap (x + s • d))
      (((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)))⁻¹ : ℝ) • d -
        ((((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)))⁻¹) ^ (3 : ℕ) : ℝ) *
          inner ℝ (x + t • d) d) • (x + t • d))
      t := by
  first
  | exact _root_.OpenPartialHomeomorph.hasDerivAt_univUnitBallAlongLine
  | exact _root_.OpenPartialHomeomorph.hasDerivAt_univUnitBallAlongLine (x := x) (d := d) (t := t)
  | solve | apply _root_.OpenPartialHomeomorph.hasDerivAt_univUnitBallAlongLine <;> assumption
  | solve | symm; apply _root_.OpenPartialHomeomorph.hasDerivAt_univUnitBallAlongLine <;> assumption

#print axioms recovered_6
alias «hasDerivAt_radialUnitBallMapAlongLine» := recovered_6

private lemma recovered_7 (x d : E) (t : ℝ) :
    ‖(((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)))⁻¹ : ℝ) • d -
        ((((Real.sqrt (1 + ‖x + t • d‖ ^ (2 : ℕ)))⁻¹) ^ (3 : ℕ) : ℝ) *
          inner ℝ (x + t • d) d) • (x + t • d))‖ ≤ ‖d‖ := by
  first
  | exact _root_.OpenPartialHomeomorph.norm_deriv_univUnitBallAlongLine_le
  | exact _root_.OpenPartialHomeomorph.norm_deriv_univUnitBallAlongLine_le (x := x) (d := d) (t := t)
  | solve | apply _root_.OpenPartialHomeomorph.norm_deriv_univUnitBallAlongLine_le <;> assumption
  | solve | symm; apply _root_.OpenPartialHomeomorph.norm_deriv_univUnitBallAlongLine_le <;> assumption

#print axioms recovered_7
alias «norm_deriv_radialUnitBallMapAlongLine_le» := recovered_7

private lemma recovered_8 :
    LipschitzOnWith (1 : NNReal) (fun x : E ↦ radialUnitBallMap x) Set.univ := by
  first
  | exact _root_.OpenPartialHomeomorph.lipschitzOnWith_univUnitBall
  | solve | apply _root_.OpenPartialHomeomorph.lipschitzOnWith_univUnitBall <;> assumption
  | solve | symm; apply _root_.OpenPartialHomeomorph.lipschitzOnWith_univUnitBall <;> assumption

#print axioms recovered_8
alias «radialUnitBallMap_lipschitzOnWith» := recovered_8

theorem recovered_9 :
    is_l_smooth_on
      (fun x : E ↦ Real.sqrt (1 + ‖x‖ ^ (2 : ℕ)))
      Set.univ
      1 := by
  first
  | exact _root_.sqrt_one_add_sq_norm_is_l_smooth_innerProductSpace
  | solve | apply _root_.sqrt_one_add_sq_norm_is_l_smooth_innerProductSpace <;> assumption
  | solve | symm; apply _root_.sqrt_one_add_sq_norm_is_l_smooth_innerProductSpace <;> assumption

#print axioms recovered_9
alias «sqrt_one_add_sq_norm_is_l_smooth_innerProductSpace» := recovered_9
end

section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

  
                                                                                              
                                                                                            
                                                                                              
                                                                 
  

                                                                                                 
                                                                                                 
                                                                                                  
                                   
                                                                                                  
                                                                                            
                                                              

theorem recovered_10 :
    is_l_smooth_on
      (fun x : E ↦ Real.sqrt (1 + ‖x‖ ^ (2 : ℕ)))
      Set.univ
      1 := by
  first
  | exact _root_.sqrt_one_add_sq_norm_is_l_smooth_innerProductSpace
  | solve | apply _root_.sqrt_one_add_sq_norm_is_l_smooth_innerProductSpace <;> assumption
  | solve | symm; apply _root_.sqrt_one_add_sq_norm_is_l_smooth_innerProductSpace <;> assumption

#print axioms recovered_10
alias «sqrt_one_add_sq_norm_is_l_smooth» := recovered_10
end


end


end Recovery_F_8a3ac310eb84040f119d2f8c
