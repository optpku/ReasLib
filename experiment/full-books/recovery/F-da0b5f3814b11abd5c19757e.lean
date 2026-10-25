import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import ReasLib.Analysis.Convex.Function
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_da0b5f3814b11abd5c19757e

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




                                                                               

universe u

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → EReal}

                                                                                               
                                    
recall is_convex_function

omit [AddCommMonoid E] [Module ℝ E] in
                                                                                   
                                                                              
                                              

private theorem recovered_0
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} =
      {p : E × ℝ | p.1 ∈ effective_domain f ∧ (f p.1).toReal ≤ p.2} := by
  first
  | exact _root_.realEpigraph_eq_toRealEpigraphOnEffectiveDomain
  | exact _root_.realEpigraph_eq_toRealEpigraphOnEffectiveDomain (h_ne_bot := h_ne_bot)
  | solve | apply _root_.realEpigraph_eq_toRealEpigraphOnEffectiveDomain <;> assumption
  | solve | symm; apply _root_.realEpigraph_eq_toRealEpigraphOnEffectiveDomain <;> assumption

#print axioms recovered_0
omit [AddCommMonoid E] [Module ℝ E] in
                                                                                               
                                                                              

private theorem recovered_1
    {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    (h_ne_bot : ∀ z ∈ effective_domain f, f z ≠ ⊥) {t : ℝ} :
    (t : EReal) * f x + (1 - t : EReal) * f y =
      ((t * (f x).toReal + (1 - t) * (f y).toReal : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Function.0.weightedValue_eq_coe_toRealCombo")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Function.0.weightedValue_eq_coe_toRealCombo") (x := x) (y := y) (hx := hx) (hy := hy) (h_ne_bot := h_ne_bot) (t := t)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Function.0.weightedValue_eq_coe_toRealCombo") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Function.0.weightedValue_eq_coe_toRealCombo") <;> assumption

#print axioms recovered_1

private theorem recovered_2
    [IsProperExtendedRealFunction f] :
    is_convex_function f ↔ ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Function.0.isConvexFunction_iff_convexOnToRealOfProper")
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Function.0.isConvexFunction_iff_convexOnToRealOfProper") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Function.0.isConvexFunction_iff_convexOnToRealOfProper") <;> assumption

#print axioms recovered_2

theorem recovered_3 [IsProperExtendedRealFunction f] :
    is_convex_function f ↔
      ∀ x ∈ effective_domain f, ∀ y ∈ effective_domain f, ∀ {t : ℝ},
        t ∈ Set.Icc (0 : ℝ) 1 →
        f (t • x + (1 - t) • y) ≤ (t : EReal) * f x + (1 - t : EReal) * f y := by
  first
  | exact _root_.is_convex_function_iff_segment_ineq
  | solve | apply _root_.is_convex_function_iff_segment_ineq <;> assumption
  | solve | symm; apply _root_.is_convex_function_iff_segment_ineq <;> assumption

#print axioms recovered_3
namespace is_convex_function

                                                                                
                                                                                                 
          

theorem recovered_4 [IsProperExtendedRealFunction f] (hf : is_convex_function f)
    {x y : E} (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f (t • x + (1 - t) • y) ≤ (t : EReal) * f x + (1 - t : EReal) * f y := by
  first
  | exact _root_.is_convex_function.segment_ineq
  | exact _root_.is_convex_function.segment_ineq (hf := hf) (x := x) (y := y) (hx := hx) (hy := hy) (t := t) (ht := ht)
  | solve | apply _root_.is_convex_function.segment_ineq <;> assumption
  | solve | symm; apply _root_.is_convex_function.segment_ineq <;> assumption

#print axioms is_convex_function.recovered_4
end is_convex_function

                                                                                               
                                                                                                
                                                                                   
                                                                               
                                                                                           
                                                                                                    
                                                 

theorem recovered_5
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    is_convex_function f ↔ ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) := by
  first
  | exact _root_.is_convex_function_iff_convexOn_toReal
  | exact _root_.is_convex_function_iff_convexOn_toReal (h_ne_bot := h_ne_bot)
  | solve | apply _root_.is_convex_function_iff_convexOn_toReal <;> assumption
  | solve | symm; apply _root_.is_convex_function_iff_convexOn_toReal <;> assumption

#print axioms recovered_5

theorem recovered_6 (f : E → EReal)
    [IsProperExtendedRealFunction f] :
    is_convex_function f ↔ ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) := by
  first
  | exact _root_.is_convex_function_iff_convexOn_toReal_of_proper
  | exact _root_.is_convex_function_iff_convexOn_toReal_of_proper (f := f)
  | solve | apply _root_.is_convex_function_iff_convexOn_toReal_of_proper <;> assumption
  | solve | symm; apply _root_.is_convex_function_iff_convexOn_toReal_of_proper <;> assumption

#print axioms recovered_6

theorem recovered_7 (hf : is_convex_function f)
    (h_ne_bot : ∀ x ∈ effective_domain f, f x ≠ ⊥) :
    ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) := by
  first
  | exact _root_.convexOn_toReal_of_is_convex_function
  | exact _root_.convexOn_toReal_of_is_convex_function (hf := hf) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.convexOn_toReal_of_is_convex_function <;> assumption
  | solve | symm; apply _root_.convexOn_toReal_of_is_convex_function <;> assumption

#print axioms recovered_7

theorem recovered_8 (f : E → EReal)
    [IsProperExtendedRealFunction f] (hf : is_convex_function f) :
    ConvexOn ℝ (effective_domain f) (fun x ↦ (f x).toReal) := by
  first
  | exact _root_.convexOn_toReal_of_is_convex_function_of_proper
  | exact _root_.convexOn_toReal_of_is_convex_function_of_proper (f := f) (hf := hf)
  | solve | apply _root_.convexOn_toReal_of_is_convex_function_of_proper <;> assumption
  | solve | symm; apply _root_.convexOn_toReal_of_is_convex_function_of_proper <;> assumption

#print axioms recovered_8

theorem recovered_9 (hf : is_convex_function f) :
    Convex ℝ (effective_domain f) := by
  first
  | exact _root_.effective_domain_convex_of_is_convex_function
  | exact _root_.effective_domain_convex_of_is_convex_function (hf := hf)
  | solve | apply _root_.effective_domain_convex_of_is_convex_function <;> assumption
  | solve | symm; apply _root_.effective_domain_convex_of_is_convex_function <;> assumption

#print axioms recovered_9

theorem recovered_10 (hf : is_convex_function f)
    {x y : E} (hx : x ∈ effective_domain f)
    (hy : y ∈ effective_domain f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t • x + (1 - t) • y ∈ effective_domain f := by
  first
  | exact _root_.combo_mem_effective_domain_of_is_convex_function
  | exact _root_.combo_mem_effective_domain_of_is_convex_function (hf := hf) (x := x) (y := y) (hx := hx) (hy := hy) (t := t) (ht := ht)
  | solve | apply _root_.combo_mem_effective_domain_of_is_convex_function <;> assumption
  | solve | symm; apply _root_.combo_mem_effective_domain_of_is_convex_function <;> assumption

#print axioms recovered_10
end



end Recovery_F_da0b5f3814b11abd5c19757e
