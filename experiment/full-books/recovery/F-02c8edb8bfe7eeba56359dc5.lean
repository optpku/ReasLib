import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_18
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_16
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_6
import ReasLib.Analysis.Convex.EffectiveDomain
import ReasLib.Analysis.Convex.Function
import ReasLib.Analysis.Convex.IntrinsicInterior
import ReasLib.Analysis.Convex.Subdifferential
import ReasLib.Analysis.Convex.SubdifferentialSum
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_02c8edb8bfe7eeba56359dc5

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name








                                                                               

open Bornology
open scoped BigOperators Pointwise

universe u v

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type v} [Fintype ι]

                                                                                        
                                                                                              
                                                                                                 
                                                                                              
                                                                                                 
                                                                                              
                                          
recall effective_domain
recall is_convex_function
recall subdifferential
recall intrinsicInterior

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] in
                                                                                               
                   

private theorem recovered_0
    (f : ι → E → EReal) (s : Finset ι)
    (h_ne_bot : ∀ i ∈ s, ∀ y : E, f i y ≠ ⊥) (x : E) :
    s.sum (fun i ↦ f i x) ≠ ⊥ := by
  first
  | exact _root_.finset_sum_ne_bot_of_forall_neBot
  | exact _root_.finset_sum_ne_bot_of_forall_neBot (f := f) (s := s) (h_ne_bot := h_ne_bot) (x := x)
  | solve | apply _root_.finset_sum_ne_bot_of_forall_neBot <;> assumption
  | solve | symm; apply _root_.finset_sum_ne_bot_of_forall_neBot <;> assumption

#print axioms recovered_0
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] in
                                                                                               
                                 

private theorem recovered_1
    (f : ι → E → EReal) (s : Finset ι)
    (h_ne_bot : ∀ i ∈ s, ∀ y : E, f i y ≠ ⊥) (x : E) :
    x ∈ effective_domain (fun y ↦ s.sum (fun i ↦ f i y)) ↔
      ∀ i ∈ s, x ∈ effective_domain (f i) := by
  first
  | exact _root_.mem_effectiveDomain_finset_sumOn_iff_forall
  | exact _root_.mem_effectiveDomain_finset_sumOn_iff_forall (f := f) (s := s) (h_ne_bot := h_ne_bot) (x := x)
  | solve | apply _root_.mem_effectiveDomain_finset_sumOn_iff_forall <;> assumption
  | solve | symm; apply _root_.mem_effectiveDomain_finset_sumOn_iff_forall <;> assumption

#print axioms recovered_1
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
                                                                                                
                                                               

private theorem recovered_2
    (f : ι → E → EReal) (h_ne_bot : ∀ i, ∀ y : E, f i y ≠ ⊥) :
    effective_domain (fun y ↦ ∑ i, f i y) = ⋂ i, effective_domain (f i) := by
  first
  | exact _root_.effectiveDomain_fintype_sum_eq_iInter_of_forall_neBot
  | exact _root_.effectiveDomain_fintype_sum_eq_iInter_of_forall_neBot (f := f) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.effectiveDomain_fintype_sum_eq_iInter_of_forall_neBot <;> assumption
  | solve | symm; apply _root_.effectiveDomain_fintype_sum_eq_iInter_of_forall_neBot <;> assumption

#print axioms recovered_2
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] in
                                                                                                
                                                                              

private theorem recovered_3
    (f : ι → E → EReal) (s : Finset ι)
    (h_ne_bot : ∀ i ∈ s, ∀ y : E, f i y ≠ ⊥) :
    effective_domain (fun y ↦ s.sum (fun i ↦ f i y)) = ⋂ i ∈ s, effective_domain (f i) := by
  first
  | exact _root_.effectiveDomain_finset_sumOn_eq_iInter_of_forall_neBot
  | exact _root_.effectiveDomain_finset_sumOn_eq_iInter_of_forall_neBot (f := f) (s := s) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.effectiveDomain_finset_sumOn_eq_iInter_of_forall_neBot <;> assumption
  | solve | symm; apply _root_.effectiveDomain_finset_sumOn_eq_iInter_of_forall_neBot <;> assumption

#print axioms recovered_3
omit [FiniteDimensional ℝ E] in
                                                                                                

private theorem recovered_4 (x : E) :
    ∂ (fun _ : E ↦ (0 : EReal))(x) = ({0} : Set (Module.Dual ℝ E)) := by
  first
  | exact _root_.subdifferential_zero
  | exact _root_.subdifferential_zero (x := x)
  | solve | apply _root_.subdifferential_zero <;> assumption
  | solve | symm; apply _root_.subdifferential_zero <;> assumption

#print axioms recovered_4
omit [FiniteDimensional ℝ E] in
                                                                                        
                

private theorem recovered_5
    {S T : Set E} {x : E}
    (hxS : x ∈ intrinsicInterior ℝ S)
    (hxT : x ∈ intrinsicInterior ℝ T) :
    x ∈ intrinsicInterior ℝ (S ∩ T) := by
  first
  | exact _root_.mem_intrinsicInterior_inter
  | exact _root_.mem_intrinsicInterior_inter (S := S) (T := T) (x := x) (hxS := hxS) (hxT := hxT)
  | solve | apply _root_.mem_intrinsicInterior_inter <;> assumption
  | solve | symm; apply _root_.mem_intrinsicInterior_inter <;> assumption

#print axioms recovered_5
omit [FiniteDimensional ℝ E] [Fintype ι] in
                                                                                                 
                                                               

private theorem recovered_6
    (S : ι → Set E) (s : Finset ι) {x : E}
    (hx : ∀ i ∈ s, x ∈ intrinsicInterior ℝ (S i)) :
    x ∈ intrinsicInterior ℝ (⋂ i ∈ s, S i) := by
  first
  | exact _root_.mem_intrinsicInterior_iInter_finset_of_forall
  | exact _root_.mem_intrinsicInterior_iInter_finset_of_forall (S := S) (s := s) (x := x) (hx := hx)
  | solve | apply _root_.mem_intrinsicInterior_iInter_finset_of_forall <;> assumption
  | solve | symm; apply _root_.mem_intrinsicInterior_iInter_finset_of_forall <;> assumption

#print axioms recovered_6
omit [FiniteDimensional ℝ E] in
                                                                                                 
          

private theorem recovered_7
    (h : E → EReal) (η : Module.Dual ℝ E) :
    effective_domain (fun z ↦ h z - (η z : EReal)) = effective_domain h := by
  first
  | exact _root_.effectiveDomain_sub_pairing_eq
  | exact _root_.effectiveDomain_sub_pairing_eq (h := h) (η := η)
  | solve | apply _root_.effectiveDomain_sub_pairing_eq <;> assumption
  | solve | symm; apply _root_.effectiveDomain_sub_pairing_eq <;> assumption

#print axioms recovered_7
omit [FiniteDimensional ℝ E] in
                                                                                             
                                                            

private theorem recovered_8
    (h : E → EReal) (η : Module.Dual ℝ E) :
    intrinsicInterior ℝ (effective_domain (fun z ↦ h z - (η z : EReal))) =
      intrinsicInterior ℝ (effective_domain h) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.intrinsicInterior_effectiveDomain_sub_pairing_eq")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.intrinsicInterior_effectiveDomain_sub_pairing_eq") (h := h) (η := η)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.intrinsicInterior_effectiveDomain_sub_pairing_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.intrinsicInterior_effectiveDomain_sub_pairing_eq") <;> assumption

#print axioms recovered_8
omit [FiniteDimensional ℝ E] in
                                                                                        
                  

private theorem recovered_9
    (h : E → EReal) (η : Module.Dual ℝ E)
    (h_ne_bot : ∀ z : E, h z ≠ ⊥) :
    ∀ z : E, (fun y ↦ h y - (η y : EReal)) z ≠ ⊥ := by
  first
  | exact _root_.sub_pairing_neBot
  | exact _root_.sub_pairing_neBot (h := h) (η := η) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.sub_pairing_neBot <;> assumption
  | solve | symm; apply _root_.sub_pairing_neBot <;> assumption

#print axioms recovered_9
omit [FiniteDimensional ℝ E] in
                                                                                             
                                               

private theorem recovered_10
    (h : E → EReal) (η : Module.Dual ℝ E)
    (hconvex : is_convex_function h) (h_ne_bot : ∀ z : E, h z ≠ ⊥) :
    is_convex_function (fun z ↦ h z - (η z : EReal)) := by
  first
  | exact _root_.is_convex_function_sub_pairing
  | exact _root_.is_convex_function_sub_pairing (h := h) (η := η) (hconvex := hconvex) (h_ne_bot := h_ne_bot)
  | solve | apply _root_.is_convex_function_sub_pairing <;> assumption
  | solve | symm; apply _root_.is_convex_function_sub_pairing <;> assumption

#print axioms recovered_10
omit [FiniteDimensional ℝ E] in
                                                                                              
                                                                                           
           

private theorem recovered_11
    (h : E → EReal) (η g : Module.Dual ℝ E) (x y : E)
    (hx : x ∈ effective_domain h) (hy : y ∈ effective_domain h) :
    h y - (η y : EReal) ≥ h x - (η x : EReal) + (g (y - x) : EReal) ↔
      h y ≥ h x + (((g + η) (y - x) : ℝ) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Subdifferential.0.subgradientInequality_sub_pairing_iff")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Subdifferential.0.subgradientInequality_sub_pairing_iff") (h := h) (η := η) (g := g) (x := x) (y := y) (hx := hx) (hy := hy)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Subdifferential.0.subgradientInequality_sub_pairing_iff") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.Subdifferential.0.subgradientInequality_sub_pairing_iff") <;> assumption

#print axioms recovered_11
omit [FiniteDimensional ℝ E] in
                                                                                                
                                                                   

private theorem recovered_12
    (h : E → EReal) (η g : Module.Dual ℝ E) (x : E) :
    g ∈ ∂ (fun z ↦ h z - (η z : EReal))(x) ↔ g + η ∈ ∂ h(x) := by
  first
  | exact _root_.mem_subdifferential_sub_pairing_iff
  | exact _root_.mem_subdifferential_sub_pairing_iff (h := h) (η := η) (g := g) (x := x)
  | solve | apply _root_.mem_subdifferential_sub_pairing_iff <;> assumption
  | solve | symm; apply _root_.mem_subdifferential_sub_pairing_iff <;> assumption

#print axioms recovered_12

private noncomputable def recovered_13
    (h₁ h₂ : E → EReal) : E → EReal :=
  fun d ↦ sInf (Set.range (fun u : E ↦ h₁ u + h₂ (u + d)))


example : @recovered_13 = (by first | exact @(recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue") | (apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue") <;> assumption) | (intros; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue") <;> assumption)) := rfl
#print axioms recovered_13
noncomputable abbrev zeroCaseValue := @recovered_13
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
                                                                                               
                                   

private theorem recovered_14
    (h₁ h₂ : E → EReal)
    {u d : E} (hu₁ : u ∈ effective_domain h₁) (hu₂ : u + d ∈ effective_domain h₂) :
    d ∈ effective_domain (zeroCaseValue h₁ h₂) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.mem_effectiveDomain_zeroCaseValue_of_mem_domains")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.mem_effectiveDomain_zeroCaseValue_of_mem_domains") (h₁ := h₁) (h₂ := h₂) (u := u) (d := d) (hu₁ := hu₁) (hu₂ := hu₂)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.mem_effectiveDomain_zeroCaseValue_of_mem_domains") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.mem_effectiveDomain_zeroCaseValue_of_mem_domains") <;> assumption

#print axioms recovered_14
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
                                                                                             
                                     

private theorem recovered_15
    (h₁ h₂ : E → EReal) (hbot : ∃ u : E, h₁ u = ⊥) :
    zeroCaseValue h₁ h₂ = fun _ : E ↦ (⊥ : EReal) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_eq_bot_of_exists_eq_bot_left")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_eq_bot_of_exists_eq_bot_left") (h₁ := h₁) (h₂ := h₂) (hbot := hbot)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_eq_bot_of_exists_eq_bot_left") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_eq_bot_of_exists_eq_bot_left") <;> assumption

#print axioms recovered_15
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
                                                                                              
                                     

private theorem recovered_16
    (h₁ h₂ : E → EReal) (hbot : ∃ v : E, h₂ v = ⊥) :
    zeroCaseValue h₁ h₂ = fun _ : E ↦ (⊥ : EReal) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_eq_bot_of_exists_eq_bot_right")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_eq_bot_of_exists_eq_bot_right") (h₁ := h₁) (h₂ := h₂) (hbot := hbot)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_eq_bot_of_exists_eq_bot_right") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_eq_bot_of_exists_eq_bot_right") <;> assumption

#print axioms recovered_16
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
                                                                                                  
                                                                                         

private theorem recovered_17
    (h₁ h₂ : E → EReal) (h_ne_bot₁ : ∀ y : E, h₁ y ≠ ⊥) (h_ne_bot₂ : ∀ y : E, h₂ y ≠ ⊥)
    {d : E} :
    d ∈ effective_domain (zeroCaseValue h₁ h₂) ↔
      ∃ u : E, u ∈ effective_domain h₁ ∧ u + d ∈ effective_domain h₂ := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.mem_effectiveDomain_zeroCaseValue_iff_exists")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.mem_effectiveDomain_zeroCaseValue_iff_exists") (h₁ := h₁) (h₂ := h₂) (h_ne_bot₁ := h_ne_bot₁) (h_ne_bot₂ := h_ne_bot₂) (d := d)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.mem_effectiveDomain_zeroCaseValue_iff_exists") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.mem_effectiveDomain_zeroCaseValue_iff_exists") <;> assumption

#print axioms recovered_17
omit [FiniteDimensional ℝ E] in
                                                                                            
                                              

private theorem recovered_18
    (h₁ h₂ : E → EReal) (h_ne_bot₁ : ∀ y : E, h₁ y ≠ ⊥) (h_ne_bot₂ : ∀ y : E, h₂ y ≠ ⊥)
    (hconvex₁ : is_convex_function h₁) (hconvex₂ : is_convex_function h₂) :
    is_convex_function (zeroCaseValue h₁ h₂) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_isConvex")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_isConvex") (h₁ := h₁) (h₂ := h₂) (h_ne_bot₁ := h_ne_bot₁) (h_ne_bot₂ := h_ne_bot₂) (hconvex₁ := hconvex₁) (hconvex₂ := hconvex₂)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_isConvex") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_isConvex") <;> assumption

#print axioms recovered_18
omit [FiniteDimensional ℝ E] in
                                                                                          
                                                                     

private theorem recovered_19
    (h₁ h₂ : E → EReal) (x : E)
    (hzero : (0 : Module.Dual ℝ E) ∈ ∂(h₁ + h₂)(x)) :
    zeroCaseValue h₁ h₂ (0 : E) = h₁ x + h₂ x := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_zero_eq_sumAtPoint")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_zero_eq_sumAtPoint") (h₁ := h₁) (h₂ := h₂) (x := x) (hzero := hzero)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_zero_eq_sumAtPoint") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zeroCaseValue_zero_eq_sumAtPoint") <;> assumption

#print axioms recovered_19

private theorem recovered_20
    (h₁ h₂ : E → EReal)
    (hqual :
      (intrinsicInterior ℝ (effective_domain h₁) ∩
        intrinsicInterior ℝ (effective_domain h₂)).Nonempty) :
    (0 : E) ∈ intrinsicInterior ℝ (effective_domain (zeroCaseValue h₁ h₂)) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zero_mem_intrinsicInterior_effectiveDomain_zeroCaseValue")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zero_mem_intrinsicInterior_effectiveDomain_zeroCaseValue") (h₁ := h₁) (h₂ := h₂) (hqual := hqual)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zero_mem_intrinsicInterior_effectiveDomain_zeroCaseValue") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.zero_mem_intrinsicInterior_effectiveDomain_zeroCaseValue") <;> assumption

#print axioms recovered_20
omit [FiniteDimensional ℝ E] in
                                                                                                 
                                                          

private theorem recovered_21
    (h₁ h₂ : E → EReal) (x : E) (η : Module.Dual ℝ E)
    (h_ne_bot₁ : ∀ y : E, h₁ y ≠ ⊥) (h_ne_bot₂ : ∀ y : E, h₂ y ≠ ⊥)
    (hx₁ : x ∈ effective_domain h₁) (hx₂ : x ∈ effective_domain h₂)
    (hvalue : zeroCaseValue h₁ h₂ (0 : E) = h₁ x + h₂ x)
    (hη : η ∈ subdifferential (zeroCaseValue h₁ h₂) (0 : E)) :
    -η ∈ ∂ h₁(x) ∧ η ∈ ∂ h₂(x) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.split_subgradients_of_mem_zeroCaseValue_subdifferential")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.split_subgradients_of_mem_zeroCaseValue_subdifferential") (h₁ := h₁) (h₂ := h₂) (x := x) (η := η) (h_ne_bot₁ := h_ne_bot₁) (h_ne_bot₂ := h_ne_bot₂) (hx₁ := hx₁) (hx₂ := hx₂) (hvalue := hvalue) (hη := hη)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.split_subgradients_of_mem_zeroCaseValue_subdifferential") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.split_subgradients_of_mem_zeroCaseValue_subdifferential") <;> assumption

#print axioms recovered_21

private theorem recovered_22
    (h₁ h₂ : E → EReal) (x : E)
    (h_ne_bot₁ : ∀ y : E, h₁ y ≠ ⊥) (h_ne_bot₂ : ∀ y : E, h₂ y ≠ ⊥)
    (hconvex₁ : is_convex_function h₁) (hconvex₂ : is_convex_function h₂)
    (hqual :
      (intrinsicInterior ℝ (effective_domain h₁) ∩
        intrinsicInterior ℝ (effective_domain h₂)).Nonempty)
    (hzero : (0 : Module.Dual ℝ E) ∈ ∂ (h₁ + h₂)(x)) :
    ∃ η : Module.Dual ℝ E, η ∈ ∂ h₁(x) ∧ -η ∈ ∂ h₂(x) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.exists_split_subgradients_of_zero_mem_sum_underQualification")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.exists_split_subgradients_of_zero_mem_sum_underQualification") (h₁ := h₁) (h₂ := h₂) (x := x) (h_ne_bot₁ := h_ne_bot₁) (h_ne_bot₂ := h_ne_bot₂) (hconvex₁ := hconvex₁) (hconvex₂ := hconvex₂) (hqual := hqual) (hzero := hzero)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.exists_split_subgradients_of_zero_mem_sum_underQualification") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.exists_split_subgradients_of_zero_mem_sum_underQualification") <;> assumption

#print axioms recovered_22

private theorem recovered_23
    (f₁ f₂ : E → EReal) (x : E) (g : Module.Dual ℝ E)
    (h_ne_bot₁ : ∀ y : E, f₁ y ≠ ⊥) (h_ne_bot₂ : ∀ y : E, f₂ y ≠ ⊥)
    (hconvex₁ : is_convex_function f₁) (hconvex₂ : is_convex_function f₂)
    (hqual :
      (intrinsicInterior ℝ (effective_domain f₁) ∩
        intrinsicInterior ℝ (effective_domain f₂)).Nonempty)
    (hg : g ∈ ∂ (f₁ + f₂)(x)) :
    g ∈ ∂ f₁(x) + ∂ f₂(x) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.mem_sum_subdifferential_of_mem_subdifferential_add_underQualification")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.mem_sum_subdifferential_of_mem_subdifferential_add_underQualification") (f₁ := f₁) (f₂ := f₂) (x := x) (g := g) (h_ne_bot₁ := h_ne_bot₁) (h_ne_bot₂ := h_ne_bot₂) (hconvex₁ := hconvex₁) (hconvex₂ := hconvex₂) (hqual := hqual) (hg := hg)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.mem_sum_subdifferential_of_mem_subdifferential_add_underQualification") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.SubdifferentialSum.0.mem_sum_subdifferential_of_mem_subdifferential_add_underQualification") <;> assumption

#print axioms recovered_23

private theorem recovered_24
    (f₁ f₂ : E → EReal) (x : E)
    (h_ne_bot₁ : ∀ y : E, f₁ y ≠ ⊥) (h_ne_bot₂ : ∀ y : E, f₂ y ≠ ⊥)
    (hconvex₁ : is_convex_function f₁) (hconvex₂ : is_convex_function f₂)
    (hqual :
      (intrinsicInterior ℝ (effective_domain f₁) ∩
        intrinsicInterior ℝ (effective_domain f₂)).Nonempty) :
    ∂ (f₁ + f₂)(x) = ∂ f₁(x) + ∂ f₂(x) := by
  first
  | exact _root_.Subdifferential.add_eq_of_intrinsicInterior
  | exact _root_.Subdifferential.add_eq_of_intrinsicInterior (f₁ := f₁) (f₂ := f₂) (x := x) (h_ne_bot₁ := h_ne_bot₁) (h_ne_bot₂ := h_ne_bot₂) (hconvex₁ := hconvex₁) (hconvex₂ := hconvex₂) (hqual := hqual)
  | solve | apply _root_.Subdifferential.add_eq_of_intrinsicInterior <;> assumption
  | solve | symm; apply _root_.Subdifferential.add_eq_of_intrinsicInterior <;> assumption

#print axioms recovered_24
omit [Fintype ι] in
                                                                                                  
                                                                                    

private theorem recovered_25
    (f : ι → E → EReal) (x : E) (s : Finset ι)
    (h_ne_bot : ∀ i ∈ s, ∀ y : E, f i y ≠ ⊥)
    (hconvex : ∀ i ∈ s, is_convex_function (f i))
    (hqual : (⋂ i ∈ s, intrinsicInterior ℝ (effective_domain (f i))).Nonempty) :
    ∂ (fun y ↦ s.sum (fun i ↦ f i y))(x) = s.sum (fun i ↦ ∂ (f i)(x)) := by
  first
  | exact _root_.Subdifferential.finset_sum_eq_of_intrinsicInterior
  | exact _root_.Subdifferential.finset_sum_eq_of_intrinsicInterior (f := f) (x := x) (s := s) (h_ne_bot := h_ne_bot) (hconvex := hconvex) (hqual := hqual)
  | solve | apply _root_.Subdifferential.finset_sum_eq_of_intrinsicInterior <;> assumption
  | solve | symm; apply _root_.Subdifferential.finset_sum_eq_of_intrinsicInterior <;> assumption

#print axioms recovered_25

theorem recovered_26
    (f : ι → E → EReal) (x : E)
    (h_ne_bot : ∀ i, ∀ y : E, f i y ≠ ⊥)
    (hconvex : ∀ i, is_convex_function (f i))
    (hqual : (⋂ i, intrinsicInterior ℝ (effective_domain (f i))).Nonempty) :
    ∂ (fun y ↦ ∑ i, f i y)(x) = ∑ i, ∂ (f i)(x) := by
  first
  | exact _root_.Subdifferential.sum_eq_of_intrinsicInterior
  | exact _root_.Subdifferential.sum_eq_of_intrinsicInterior (f := f) (x := x) (h_ne_bot := h_ne_bot) (hconvex := hconvex) (hqual := hqual)
  | solve | apply _root_.Subdifferential.sum_eq_of_intrinsicInterior <;> assumption
  | solve | symm; apply _root_.Subdifferential.sum_eq_of_intrinsicInterior <;> assumption

#print axioms recovered_26
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type v} [Fintype ι]
variable {κ : Type*}

recall strongDualSubdifferential
recall strongDualSubdifferential_eq_image_subdifferential

omit [FiniteDimensional ℝ E] in

private theorem recovered_27
    (e : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E) (s : Finset κ)
    (f : κ → Set (Module.Dual ℝ E)) :
    e '' s.sum f = s.sum (fun i ↦ e '' f i) := by
  first
  | exact _root_.Set.image_finsetSum
  | exact _root_.Set.image_finsetSum (e := e) (s := s) (f := f)
  | solve | apply _root_.Set.image_finsetSum <;> assumption
  | solve | symm; apply _root_.Set.image_finsetSum <;> assumption

#print axioms recovered_27

theorem recovered_28
    (f : ι → E → EReal) (x : E)
    (h_ne_bot : ∀ i, ∀ y : E, f i y ≠ ⊥)
    (hconvex : ∀ i, is_convex_function (f i))
    (hqual : (⋂ i, intrinsicInterior ℝ (effective_domain (f i))).Nonempty) :
    ∂ₛ (fun y ↦ ∑ i, f i y)(x) = ∑ i, ∂ₛ (f i)(x) := by
  first
  | exact _root_.StrongDualSubdifferential.sum_eq_of_intrinsicInterior
  | exact _root_.StrongDualSubdifferential.sum_eq_of_intrinsicInterior (f := f) (x := x) (h_ne_bot := h_ne_bot) (hconvex := hconvex) (hqual := hqual)
  | solve | apply _root_.StrongDualSubdifferential.sum_eq_of_intrinsicInterior <;> assumption
  | solve | symm; apply _root_.StrongDualSubdifferential.sum_eq_of_intrinsicInterior <;> assumption

#print axioms recovered_28
end



end Recovery_F_02c8edb8bfe7eeba56359dc5
