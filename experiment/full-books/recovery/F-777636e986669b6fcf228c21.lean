import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_8
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_7_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_9
import FirstOrderMethodsOptimization_Beck_2017.Chap05.ConjugateFunctionStrongDual
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Topology.Instances.EReal.Lemmas
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_777636e986669b6fcf228c21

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

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

recall effective_domain
recall IsProperExtendedRealFunction
recall is_convex_function
recall infimal_convolution
recall conjugate_function
recall is_l_smooth_on
recall conjugate_function_strongDual
recall infimal_convolution_eq_dual_conjugate_of_sum_conjugates

                                                                                               
                                                
                                                                                                
                        
                                                                                               
                                                                                          
                                                       
                                                                                              
                                                                                                   
                                                 

                                                                                                 
                                                                                               
                                                                                                  
        

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
                                                                                             
                                             

private lemma recovered_0
    (g : E → EReal) (hreal : ∀ x, ∃ r : ℝ, g x = (r : EReal)) :
    g = (fun x ↦ (g x).toReal).toEReal := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.erealFunction_eq_toEReal_toReal_of_realValued")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.erealFunction_eq_toEReal_toReal_of_realValued") (g := g) (hreal := hreal)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.erealFunction_eq_toEReal_toReal_of_realValued") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.erealFunction_eq_toEReal_toReal_of_realValued") <;> assumption

#print axioms recovered_0
omit [FiniteDimensional ℝ E] in
                                                                                               
                                                   

private lemma recovered_1
    (g : E → EReal) (hg_convex : is_convex_function g)
    (hreal : ∀ x, ∃ r : ℝ, g x = (r : EReal)) :
    ConvexOn ℝ Set.univ (fun x ↦ (g x).toReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.convexOn_toReal_of_isConvex_realValued")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.convexOn_toReal_of_isConvex_realValued") (g := g) (hg_convex := hg_convex) (hreal := hreal)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.convexOn_toReal_of_isConvex_realValued") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.convexOn_toReal_of_isConvex_realValued") <;> assumption

#print axioms recovered_1

private lemma recovered_2
    (g : E → EReal) (hg_convex : is_convex_function g)
    (hreal : ∀ x, ∃ r : ℝ, g x = (r : EReal)) :
    LowerSemicontinuous g := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.lowerSemicontinuous_of_isConvex_realValued")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.lowerSemicontinuous_of_isConvex_realValued") (g := g) (hg_convex := hg_convex) (hreal := hreal)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.lowerSemicontinuous_of_isConvex_realValued") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.lowerSemicontinuous_of_isConvex_realValued") <;> assumption

#print axioms recovered_2
omit [FiniteDimensional ℝ E] in
                                                                                           
                                                              

private lemma recovered_3
    (f ω : E → EReal) (hf_convex : is_convex_function f) (hω_convex : is_convex_function ω)
    (hf_ne_bot : ∀ x, f x ≠ ⊥) (hω_ne_bot : ∀ x, ω x ≠ ⊥) :
    is_convex_function (f □ ω) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.infimalConvolution_isConvex_ofConvexEReal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.infimalConvolution_isConvex_ofConvexEReal") (f := f) (ω := ω) (hf_convex := hf_convex) (hω_convex := hω_convex) (hf_ne_bot := hf_ne_bot) (hω_ne_bot := hω_ne_bot)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.infimalConvolution_isConvex_ofConvexEReal") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.infimalConvolution_isConvex_ofConvexEReal") <;> assumption

#print axioms recovered_3
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
                                                                                       

private lemma recovered_4
    (f ω : E → EReal) (h_infimal_real : ∀ x, ∃ r : ℝ, (f □ ω) x = (r : EReal)) :
    IsProperExtendedRealFunction (f □ ω) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.infimalConvolution_isProper_of_realValued")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.infimalConvolution_isProper_of_realValued") (f := f) (ω := ω) (h_infimal_real := h_infimal_real)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.infimalConvolution_isProper_of_realValued") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.infimalConvolution_isProper_of_realValued") <;> assumption

#print axioms recovered_4

private lemma recovered_5
    (f ω : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hω_proper : IsProperExtendedRealFunction ω) (hf_convex : is_convex_function f)
    (hω_convex : is_convex_function ω)
    (h_infimal_real : ∀ x, ∃ r : ℝ, (f □ ω) x = (r : EReal)) :
    IsProperExtendedRealFunction
      (fun y : StrongDual ℝ E ↦
        conjugate_function_strongDual f y + conjugate_function_strongDual ω y) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.sumConjugatesStrongDual_isProper")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.sumConjugatesStrongDual_isProper") (f := f) (ω := ω) (hf_proper := hf_proper) (hω_proper := hω_proper) (hf_convex := hf_convex) (hω_convex := hω_convex) (h_infimal_real := h_infimal_real)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.sumConjugatesStrongDual_isProper") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.sumConjugatesStrongDual_isProper") <;> assumption

#print axioms recovered_5
omit [FiniteDimensional ℝ E] in
                                                                                        
                                                    

private lemma recovered_6
    (f ω : E → EReal) (L : NNReal) (hL_pos : 0 < L) (hf_proper : IsProperExtendedRealFunction f)
    (hω_proper : IsProperExtendedRealFunction ω) (hf_convex : is_convex_function f)
    (hω_star_strong :
      StrongConvexOn
        (effective_domain (conjugate_function_strongDual ω))
        (1 / (L : ℝ))
        (fun y ↦ (conjugate_function_strongDual ω y).toReal)) :
    StrongConvexOn
      (effective_domain
        (fun y : StrongDual ℝ E ↦
          conjugate_function_strongDual f y + conjugate_function_strongDual ω y))
      (1 / (L : ℝ))
      (fun y ↦
        ((conjugate_function_strongDual f y + conjugate_function_strongDual ω y)).toReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.sumConjugatesStrongDual_strongConvexOn")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.sumConjugatesStrongDual_strongConvexOn") (f := f) (ω := ω) (L := L) (hL_pos := hL_pos) (hf_proper := hf_proper) (hω_proper := hω_proper) (hf_convex := hf_convex) (hω_star_strong := hω_star_strong)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.sumConjugatesStrongDual_strongConvexOn") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.sumConjugatesStrongDual_strongConvexOn") <;> assumption

#print axioms recovered_6

local instance recovered_7 :
    SeminormedAddCommGroup (StrongDual ℝ E) :=
  ContinuousLinearMap.toSeminormedAddCommGroup


example : @recovered_7 = (by first | exact @_root_.ContinuousLinearMap.toSeminormedAddCommGroup | (apply _root_.ContinuousLinearMap.toSeminormedAddCommGroup <;> assumption) | (intros; apply _root_.ContinuousLinearMap.toSeminormedAddCommGroup <;> assumption)) := rfl
#print axioms recovered_7

local instance recovered_8 : NormedSpace ℝ (StrongDual ℝ E) :=
  ContinuousLinearMap.toNormedSpace


example : @recovered_8 = (by first | exact @_root_.ContinuousLinearMap.toNormedSpace | (apply _root_.ContinuousLinearMap.toNormedSpace <;> assumption) | (intros; apply _root_.ContinuousLinearMap.toNormedSpace <;> assumption)) := rfl
#print axioms recovered_8
omit [FiniteDimensional ℝ E] in
                                                                                              
                                                                        

private lemma recovered_9
    (Φ : StrongDual ℝ (StrongDual ℝ E) → ℝ) (L : NNReal)
    (hΦ : is_l_smooth_on Φ Set.univ L) :
    is_l_smooth_on
      (fun x : E ↦ Φ (NormedSpace.inclusionInDoubleDual ℝ E x))
      Set.univ
      L := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.isLSmoothOn_precomposeInclusionInDoubleDual")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.isLSmoothOn_precomposeInclusionInDoubleDual") (Φ := Φ) (L := L) (hΦ := hΦ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.isLSmoothOn_precomposeInclusionInDoubleDual") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.isLSmoothOn_precomposeInclusionInDoubleDual") <;> assumption

#print axioms recovered_9

theorem recovered_10
    (f ω : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hω_proper : IsProperExtendedRealFunction ω) (hf_closed : LowerSemicontinuous f)
    (hω_closed : LowerSemicontinuous ω) (hf_convex : is_convex_function f)
    (hω_convex : is_convex_function ω)
    (h_infimal_real : ∀ x, ∃ r : ℝ, (f □ ω) x = (r : EReal)) :
    (infimal_convolution f ω : E → EReal) =
      conjugate_function (conjugate_function f + conjugate_function ω) ∘ Module.evalEquiv ℝ E := by
  first
  | exact _root_.infimal_convolution.eq_conjugate_sum
  | exact _root_.infimal_convolution.eq_conjugate_sum (f := f) (ω := ω) (hf_proper := hf_proper) (hω_proper := hω_proper) (hf_closed := hf_closed) (hω_closed := hω_closed) (hf_convex := hf_convex) (hω_convex := hω_convex) (h_infimal_real := h_infimal_real)
  | solve | apply _root_.infimal_convolution.eq_conjugate_sum <;> assumption
  | solve | symm; apply _root_.infimal_convolution.eq_conjugate_sum <;> assumption

#print axioms recovered_10

theorem recovered_11
    (f ω : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hω_proper : IsProperExtendedRealFunction ω) (hf_closed : LowerSemicontinuous f)
    (hω_closed : LowerSemicontinuous ω) (hf_convex : is_convex_function f)
    (hω_convex : is_convex_function ω)
    (h_infimal_real : ∀ x, ∃ r : ℝ, (f □ ω) x = (r : EReal)) (x : E) :
    (f □ ω) x =
      conjugate_function
        (conjugate_function f + conjugate_function ω)
        (Module.Dual.eval ℝ E x) := by
  first
  | exact _root_.infimal_convolution.eq_conjugate_sum_apply
  | exact _root_.infimal_convolution.eq_conjugate_sum_apply (f := f) (ω := ω) (hf_proper := hf_proper) (hω_proper := hω_proper) (hf_closed := hf_closed) (hω_closed := hω_closed) (hf_convex := hf_convex) (hω_convex := hω_convex) (h_infimal_real := h_infimal_real) (x := x)
  | solve | apply _root_.infimal_convolution.eq_conjugate_sum_apply <;> assumption
  | solve | symm; apply _root_.infimal_convolution.eq_conjugate_sum_apply <;> assumption

#print axioms recovered_11

private lemma recovered_12
    (f ω : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hω_proper : IsProperExtendedRealFunction ω) (hf_closed : LowerSemicontinuous f)
    (hω_closed : LowerSemicontinuous ω) (hf_convex : is_convex_function f)
    (hω_convex : is_convex_function ω)
    (h_infimal_real : ∀ x, ∃ r : ℝ, (f □ ω) x = (r : EReal)) :
    (fun x : E ↦
      (conjugate_function_strongDual
        (fun y : StrongDual ℝ E ↦
          conjugate_function_strongDual f y + conjugate_function_strongDual ω y)
        (NormedSpace.inclusionInDoubleDual ℝ E x)).toReal) =
      fun x ↦ ((f □ ω) x).toReal := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.conjugateSumStrongDual_eval_toReal_eq_infimalConvolution_toReal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.conjugateSumStrongDual_eval_toReal_eq_infimalConvolution_toReal") (f := f) (ω := ω) (hf_proper := hf_proper) (hω_proper := hω_proper) (hf_closed := hf_closed) (hω_closed := hω_closed) (hf_convex := hf_convex) (hω_convex := hω_convex) (h_infimal_real := h_infimal_real)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.conjugateSumStrongDual_eval_toReal_eq_infimalConvolution_toReal") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17.0.conjugateSumStrongDual_eval_toReal_eq_infimalConvolution_toReal") <;> assumption

#print axioms recovered_12

theorem recovered_13
    (f ω : E → EReal) (L : NNReal) (hL_pos : 0 < L) (hf_proper : IsProperExtendedRealFunction f)
    (hω_proper : IsProperExtendedRealFunction ω) (hf_closed : LowerSemicontinuous f)
    (hω_closed : LowerSemicontinuous ω) (hf_convex : is_convex_function f)
    (hω_convex : is_convex_function ω)
    (h_infimal_real : ∀ x, ∃ r : ℝ, (f □ ω) x = (r : EReal))
    (hω_star_strong :
      StrongConvexOn
        (effective_domain (conjugate_function_strongDual ω))
        (1 / (L : ℝ))
        (fun y ↦ (conjugate_function_strongDual ω y).toReal)) :
    is_l_smooth_on (fun x ↦ ((f □ ω) x).toReal) Set.univ L := by
  first
  | exact _root_.infimal_convolution_toReal_is_l_smooth_of_conjugate_strongConvex
  | exact _root_.infimal_convolution_toReal_is_l_smooth_of_conjugate_strongConvex (f := f) (ω := ω) (L := L) (hL_pos := hL_pos) (hf_proper := hf_proper) (hω_proper := hω_proper) (hf_closed := hf_closed) (hω_closed := hω_closed) (hf_convex := hf_convex) (hω_convex := hω_convex) (h_infimal_real := h_infimal_real) (hω_star_strong := hω_star_strong)
  | solve | apply _root_.infimal_convolution_toReal_is_l_smooth_of_conjugate_strongConvex <;> assumption
  | solve | symm; apply _root_.infimal_convolution_toReal_is_l_smooth_of_conjugate_strongConvex <;> assumption

#print axioms recovered_13
end


end


end Recovery_F_777636e986669b6fcf228c21
