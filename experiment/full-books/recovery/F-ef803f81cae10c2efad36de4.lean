import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_16
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_19
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import ReasLib.Analysis.Convex.UnitBallBarrier
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ef803f81cae10c2efad36de4

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name








                                                                               

section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

  
                                                                                            
                                                                                          
                                                                                                  
                                                                                          
                                        
  

                                                                                          
                                                                                              
                                                                                             
                                                                     
                                                                                      

private theorem recovered_0 (x : E) :
    (negative_sqrt_one_sub_norm_sq_extension : E → EReal) x ≠ ⊥ := by
  first
  | exact _root_.negative_sqrt_one_sub_norm_sq_extension_ne_bot
  | exact _root_.negative_sqrt_one_sub_norm_sq_extension_ne_bot (x := x)
  | solve | apply _root_.negative_sqrt_one_sub_norm_sq_extension_ne_bot <;> assumption
  | solve | symm; apply _root_.negative_sqrt_one_sub_norm_sq_extension_ne_bot <;> assumption

#print axioms recovered_0
alias «negativeSqrtOneSubNormSqExtension_neBot» := recovered_0

private theorem recovered_1 {x : E} :
    x ∈ effective_domain (negative_sqrt_one_sub_norm_sq_extension : E → EReal) ↔
      x ∈ Metric.closedBall (0 : E) 1 := by
                                                                   
  rw [mem_effective_domain, mem_closedBall_zero_iff]
  by_cases hx : ‖x‖ ≤ 1
  · rw [negative_sqrt_one_sub_norm_sq_extension_of_norm_le_one hx]
    simpa [hx] using (EReal.coe_lt_top (-Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))))
  · rw [negative_sqrt_one_sub_norm_sq_extension_of_one_lt_norm (lt_of_not_ge hx)]
    simp [hx]
#print axioms recovered_1
alias «memEffectiveDomain_negativeSqrtOneSubNormSqExtension_iff» := recovered_1

private theorem recovered_2 :
    effective_domain (negative_sqrt_one_sub_norm_sq_extension : E → EReal) =
      Metric.closedBall (0 : E) 1 := by
                                                                          
  ext x
  exact memEffectiveDomain_negativeSqrtOneSubNormSqExtension_iff
#print axioms recovered_2
alias «effectiveDomain_negativeSqrtOneSubNormSqExtension» := recovered_2

private theorem recovered_3 :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun t : ℝ ↦ -Real.sqrt (1 - t) - t / 2) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.UnitBallBarrier.0.ballPenShiftedProfile_convexOn")
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.UnitBallBarrier.0.ballPenShiftedProfile_convexOn") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.UnitBallBarrier.0.ballPenShiftedProfile_convexOn") <;> assumption

#print axioms recovered_3
alias «ballPenShiftedProfile_convexOn» := recovered_3

private theorem recovered_4 :
    MonotoneOn (fun t : ℝ ↦ -Real.sqrt (1 - t) - t / 2) (Set.Icc (0 : ℝ) 1) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.UnitBallBarrier.0.ballPenShiftedProfile_monotoneOn")
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.UnitBallBarrier.0.ballPenShiftedProfile_monotoneOn") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.UnitBallBarrier.0.ballPenShiftedProfile_monotoneOn") <;> assumption

#print axioms recovered_4
alias «ballPenShiftedProfile_monotoneOn» := recovered_4

private theorem recovered_5 :
    StrongConvexOn (Metric.closedBall (0 : E) 1) 1
      (fun x : E ↦ -Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))) := by
  rw [strongConvexOn_iff_convex]
  let s : Set E := Metric.closedBall (0 : E) 1
  let shiftedBarrier : E → ℝ :=
    fun x : E ↦ -Real.sqrt (1 - ‖x‖ ^ (2 : ℕ)) - ‖x‖ ^ (2 : ℕ) / 2
  have hs : Convex ℝ s := convex_closedBall (0 : E) 1
  have hnormSq : ConvexOn ℝ s (fun x : E ↦ ‖x‖ ^ (2 : ℕ)) := by
                                                      
    exact (convexOn_norm hs).pow (fun x hx ↦ norm_nonneg x) 2
  have hnormSq_mem :
      ∀ {x : E}, x ∈ s → ‖x‖ ^ (2 : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rw [show s = Metric.closedBall (0 : E) 1 by rfl] at hx
    rw [mem_closedBall_zero_iff] at hx
    refine ⟨by positivity, ?_⟩
    have hmul : ‖x‖ * ‖x‖ ≤ 1 * 1 := by
      gcongr
    simpa [pow_two] using hmul
  have hshifted : ConvexOn ℝ s shiftedBarrier := by
    refine ⟨hs, ?_⟩
    intro x hx y hy a b ha hb hab
    have hxy_mem : a • x + b • y ∈ s := hs hx hy ha hb hab
    have hxIcc : ‖x‖ ^ (2 : ℕ) ∈ Set.Icc (0 : ℝ) 1 := hnormSq_mem hx
    have hyIcc : ‖y‖ ^ (2 : ℕ) ∈ Set.Icc (0 : ℝ) 1 := hnormSq_mem hy
    have hxyIcc : ‖a • x + b • y‖ ^ (2 : ℕ) ∈ Set.Icc (0 : ℝ) 1 := hnormSq_mem hxy_mem
    have hcomboIcc :
        a * ‖x‖ ^ (2 : ℕ) + b * ‖y‖ ^ (2 : ℕ) ∈ Set.Icc (0 : ℝ) 1 :=
      ballPenShiftedProfile_convexOn.1 hxIcc hyIcc ha hb hab
                                                                                                 
    calc
      shiftedBarrier (a • x + b • y)
          = -Real.sqrt (1 - ‖a • x + b • y‖ ^ (2 : ℕ)) -
              ‖a • x + b • y‖ ^ (2 : ℕ) / 2 := by
              rfl
      _ ≤ -Real.sqrt (1 - (a * ‖x‖ ^ (2 : ℕ) + b * ‖y‖ ^ (2 : ℕ))) -
            (a * ‖x‖ ^ (2 : ℕ) + b * ‖y‖ ^ (2 : ℕ)) / 2 := by
            exact ballPenShiftedProfile_monotoneOn hxyIcc hcomboIcc (hnormSq.2 hx hy ha hb hab)
      _ ≤ a * (-Real.sqrt (1 - ‖x‖ ^ (2 : ℕ)) - ‖x‖ ^ (2 : ℕ) / 2) +
            b * (-Real.sqrt (1 - ‖y‖ ^ (2 : ℕ)) - ‖y‖ ^ (2 : ℕ) / 2) := by
            exact ballPenShiftedProfile_convexOn.2 hxIcc hyIcc ha hb hab
      _ = a * shiftedBarrier x + b * shiftedBarrier y := by
            rfl
                                                                                     
  refine hshifted.congr ?_
  intro x hx
  simp [shiftedBarrier, sub_eq_add_neg, div_eq_mul_inv, mul_comm]
#print axioms recovered_5
alias «ballPenStrongConvexOnClosedBall» := recovered_5

theorem recovered_6 :
    is_strongly_convex_function (negative_sqrt_one_sub_norm_sq_extension : E → EReal) 1 := by
  first
  | exact _root_.negative_sqrt_one_sub_norm_sq_extension_is_strongly_convex_function
  | solve | apply _root_.negative_sqrt_one_sub_norm_sq_extension_is_strongly_convex_function <;> assumption
  | solve | symm; apply _root_.negative_sqrt_one_sub_norm_sq_extension_is_strongly_convex_function <;> assumption

#print axioms recovered_6
alias «negative_sqrt_one_sub_norm_sq_extension_is_strongly_convex_function» := recovered_6

@[simp] theorem recovered_7 {x : E} :
    x ∈ effective_domain (negative_sqrt_one_sub_norm_sq_extension : E → EReal) ↔
      x ∈ Metric.closedBall (0 : E) 1 := by
  first
  | exact _root_.mem_effective_domain_negative_sqrt_one_sub_norm_sq_extension
  | exact _root_.mem_effective_domain_negative_sqrt_one_sub_norm_sq_extension (x := x)
  | solve | apply _root_.mem_effective_domain_negative_sqrt_one_sub_norm_sq_extension <;> assumption
  | solve | symm; apply _root_.mem_effective_domain_negative_sqrt_one_sub_norm_sq_extension <;> assumption

#print axioms recovered_7
alias «mem_effective_domain_negative_sqrt_one_sub_norm_sq_extension» := recovered_7

theorem recovered_8 :
    effective_domain (negative_sqrt_one_sub_norm_sq_extension : E → EReal) =
      Metric.closedBall (0 : E) 1 := by
  first
  | exact _root_.effective_domain_negative_sqrt_one_sub_norm_sq_extension
  | solve | apply _root_.effective_domain_negative_sqrt_one_sub_norm_sq_extension <;> assumption
  | solve | symm; apply _root_.effective_domain_negative_sqrt_one_sub_norm_sq_extension <;> assumption

#print axioms recovered_8
alias «effective_domain_negative_sqrt_one_sub_norm_sq_extension» := recovered_8

theorem recovered_9 :
    StrongConvexOn (Metric.closedBall (0 : E) 1) 1
      (fun x : E ↦ -Real.sqrt (1 - ‖x‖ ^ (2 : ℕ))) := by
  first
  | exact _root_.negative_sqrt_one_sub_norm_sq_extension_strongConvexOn_closedBall
  | solve | apply _root_.negative_sqrt_one_sub_norm_sq_extension_strongConvexOn_closedBall <;> assumption
  | solve | symm; apply _root_.negative_sqrt_one_sub_norm_sq_extension_strongConvexOn_closedBall <;> assumption

#print axioms recovered_9
alias «negative_sqrt_one_sub_norm_sq_extension_strongConvexOn_closedBall» := recovered_9
end



end Recovery_F_ef803f81cae10c2efad36de4
