import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_30
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_8
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_8
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_14
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_18
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_30
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_35
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_2
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_2
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_8
import ReasLib.Analysis.Convex.EuclideanSubdifferentialGradient
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_66aaa48e8043057e1e81768e

















                                                                               

universe u

open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

recall effective_domain
recall is_convex_function
recall infimal_convolution

                                                                                                   
                                                                           
                                                                                               
                                                                                             
                                                                  
                                                                                             
                                                           

variable (f : E → EReal) (ω : E → ℝ) (L : NNReal)
variable (hf_proper : IsProperExtendedRealFunction f) (hf_closed : LowerSemicontinuous f)
variable (hf_convex : is_convex_function f)
variable (hω_convex : ConvexOn ℝ Set.univ ω) (hω_smooth : is_l_smooth_on ω Set.univ L)
variable (hreal : ∀ x, ∃ r : ℝ, (f □ ω.toEReal) x = (r : EReal))

include hf_proper hf_closed hf_convex hω_convex hω_smooth hreal

omit f ω L hf_proper hf_closed hf_convex hω_convex hω_smooth hreal in
                                                                                                

lemma recovered_0 (g : E → EReal) (c : ℝ) :
    (⨅ y, g y) + (c : EReal) = ⨅ y, g y + c := by
  first
  | exact _root_.iInf_add_real_eq_ereal
  | exact _root_.iInf_add_real_eq_ereal (g := g) (c := c)
  | solve | apply _root_.iInf_add_real_eq_ereal <;> assumption
  | solve | symm; apply _root_.iInf_add_real_eq_ereal <;> assumption

#print axioms recovered_0
omit f ω L hf_proper hf_closed hf_convex hω_convex hω_smooth hreal in
                                                                                          

lemma recovered_1
    {ω : E → ℝ}
    (hω_convex : ConvexOn ℝ Set.univ ω)
    (hω_smooth : is_l_smooth_on ω Set.univ 0) :
    ∃ b : E →L[ℝ] ℝ, ∀ x, ω x = b x + ω 0 := by
  first
  | exact _root_.convexOn_eq_affine_of_is_l_smooth_on_zero
  | exact _root_.convexOn_eq_affine_of_is_l_smooth_on_zero (ω := ω) (hω_convex := hω_convex) (hω_smooth := hω_smooth)
  | solve | apply _root_.convexOn_eq_affine_of_is_l_smooth_on_zero <;> assumption
  | solve | symm; apply _root_.convexOn_eq_affine_of_is_l_smooth_on_zero <;> assumption

#print axioms recovered_1
omit f ω L hf_proper hf_closed hf_convex hω_convex hω_smooth hreal in
                                                                                                
                  

lemma recovered_2
    {φ : E → ℝ}
    (hφ_convex : ConvexOn ℝ Set.univ φ)
    (hφ_diff : Differentiable ℝ φ) :
    ∀ x y : E, φ y ≥ φ x + inner ℝ (∇ φ x) (y - x) := by
  first
  | exact _root_.convexGradientFirstOrderLowerBoundLocal
  | exact _root_.convexGradientFirstOrderLowerBoundLocal (φ := φ) (hφ_convex := hφ_convex) (hφ_diff := hφ_diff)
  | solve | apply _root_.convexGradientFirstOrderLowerBoundLocal <;> assumption
  | solve | symm; apply _root_.convexGradientFirstOrderLowerBoundLocal <;> assumption

#print axioms recovered_2
omit L hf_proper hf_closed hf_convex hω_convex hω_smooth in
                                                                                            
                                                   

lemma recovered_3
    (b : E →L[ℝ] ℝ)
    (hω_affine : ∀ x, ω x = b x + ω 0) :
    ∀ x, ((f □ ω.toEReal) x).toReal = b x + ((f □ ω.toEReal) 0).toReal := by
  first
  | exact _root_.infimalConvolution_toReal_eq_affine_of_kernel_eq_affine
  | exact _root_.infimalConvolution_toReal_eq_affine_of_kernel_eq_affine (b := b) (hω_affine := hω_affine)
  | solve | apply _root_.infimalConvolution_toReal_eq_affine_of_kernel_eq_affine <;> assumption
  | solve | symm; apply _root_.infimalConvolution_toReal_eq_affine_of_kernel_eq_affine <;> assumption

#print axioms recovered_3
omit L hf_proper hf_closed hf_convex hω_smooth hreal in
                                                                                       
                                        

lemma recovered_4
    (x : E) :
    is_convex_function (fun v : E ↦ ω.toEReal (x - v)) := by
  first
  | exact _root_.sliceKernel_isConvexFunction
  | exact _root_.sliceKernel_isConvexFunction (x := x)
  | solve | apply _root_.sliceKernel_isConvexFunction <;> assumption
  | solve | symm; apply _root_.sliceKernel_isConvexFunction <;> assumption

#print axioms recovered_4
omit hf_proper hf_closed hf_convex hω_convex hreal in
                                                                                              

lemma recovered_5
    (x u : E) :
    HasGradientAt (fun v : E ↦ ω (x - v)) (-∇ ω (x - u)) u := by
  first
  | exact _root_.hasGradientAt_sliceKernel
  | exact _root_.hasGradientAt_sliceKernel (x := x) (u := u)
  | solve | apply _root_.hasGradientAt_sliceKernel <;> assumption
  | solve | symm; apply _root_.hasGradientAt_sliceKernel <;> assumption

#print axioms recovered_5
omit L hf_proper hf_closed hf_convex hω_convex hω_smooth hreal in
                                                                                          

lemma recovered_6
    (x u : E)
    (hu : IsMinOn (fun v : E ↦ f v + ω.toEReal (x - v)) Set.univ u) :
    f u + ω.toEReal (x - u) = (f □ ω.toEReal) x := by
  first
  | exact _root_.sliceMinimizer_value_eq_infimalConvolution
  | exact _root_.sliceMinimizer_value_eq_infimalConvolution (x := x) (u := u) (hu := hu)
  | solve | apply _root_.sliceMinimizer_value_eq_infimalConvolution <;> assumption
  | solve | symm; apply _root_.sliceMinimizer_value_eq_infimalConvolution <;> assumption

#print axioms recovered_6
omit hf_closed in
                                                                                          
                                        

lemma recovered_7
    (x u : E)
    (hu : IsMinOn (fun v : E ↦ f v + ω.toEReal (x - v)) Set.univ u) :
    (InnerProductSpace.toDual ℝ E (∇ ω (x - u)) : Module.Dual ℝ E) ∈ subdifferential f u := by
  first
  | exact _root_.gradientSub_mem_subdifferential_of_isMinOn_slice
  | exact _root_.gradientSub_mem_subdifferential_of_isMinOn_slice (x := x) (u := u) (hu := hu)
  | solve | apply _root_.gradientSub_mem_subdifferential_of_isMinOn_slice <;> assumption
  | solve | symm; apply _root_.gradientSub_mem_subdifferential_of_isMinOn_slice <;> assumption

#print axioms recovered_7
omit L hf_proper hf_closed hω_smooth in
                                                                                              
                                 

lemma recovered_8 :
    ConvexOn ℝ Set.univ (fun y ↦ ((f □ ω.toEReal) y).toReal) := by
  first
  | exact _root_.convexOn_infimalConvolution_toReal
  | solve | apply _root_.convexOn_infimalConvolution_toReal <;> assumption
  | solve | symm; apply _root_.convexOn_infimalConvolution_toReal <;> assumption

#print axioms recovered_8
omit hf_closed in
                                                                                          
                                                                                     

lemma recovered_9
    (x u : E)
    (hu : IsMinOn (fun v : E ↦ f v + ω.toEReal (x - v)) Set.univ u) :
    ∇ ω (x - u) ∈ euclideanSubdifferentialAt (fun y ↦ ((f □ ω.toEReal) y).toReal) x := by
  first
  | exact _root_.InfimalConvolution.gradient_mem_subdifferential_of_isMinOn
  | exact _root_.InfimalConvolution.gradient_mem_subdifferential_of_isMinOn (x := x) (u := u) (hu := hu)
  | solve | apply _root_.InfimalConvolution.gradient_mem_subdifferential_of_isMinOn <;> assumption
  | solve | symm; apply _root_.InfimalConvolution.gradient_mem_subdifferential_of_isMinOn <;> assumption

#print axioms recovered_9
omit L hf_proper hf_closed hf_convex hω_convex hω_smooth in
                                                                                            
                                       

lemma recovered_10
    (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E, f u + ω.toEReal (x - u) <
      ((((f □ ω.toEReal) x).toReal + ε : ℝ) : EReal) := by
  first
  | exact _root_.exists_epsSlice_lt_infimalConvolution
  | exact _root_.exists_epsSlice_lt_infimalConvolution (x := x) (ε := ε) (hε := hε)
  | solve | apply _root_.exists_epsSlice_lt_infimalConvolution <;> assumption
  | solve | symm; apply _root_.exists_epsSlice_lt_infimalConvolution <;> assumption

#print axioms recovered_10
omit hf_proper hf_closed hf_convex in
                                                                                                
                                       

lemma recovered_11
    (x uε : E) {ε : ℝ} (hε : 0 < ε)
    (huε : f uε + ω.toEReal (x - uε) <
      ((((f □ ω.toEReal) x).toReal + ε : ℝ) : EReal)) :
    ∀ y : E,
      ((f □ ω.toEReal) y).toReal ≤
        ((f □ ω.toEReal) x).toReal + ε +
          inner ℝ (∇ ω (x - uε)) (y - x) +
            ((L : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.epsSlice_quadraticUpperModel_infimalConvolution_toReal
  | exact _root_.epsSlice_quadraticUpperModel_infimalConvolution_toReal (x := x) (uε := uε) (ε := ε) (hε := hε) (huε := huε)
  | solve | apply _root_.epsSlice_quadraticUpperModel_infimalConvolution_toReal <;> assumption
  | solve | symm; apply _root_.epsSlice_quadraticUpperModel_infimalConvolution_toReal <;> assumption

#print axioms recovered_11
omit hf_proper hf_closed hf_convex in
                                                                                              
                                             

lemma recovered_12
    {x p uε d : E} {ε : ℝ}
    (hp :
      p ∈ euclideanSubdifferentialAt
        (fun y ↦ ((f □ ω.toEReal) y).toReal) x)
    (hε : 0 < ε)
    (huε : f uε + ω.toEReal (x - uε) <
      ((((f □ ω.toEReal) x).toReal + ε : ℝ) : EReal)) :
    inner ℝ (p - ∇ ω (x - uε)) d ≤ ε + ((L : ℝ) / 2) * ‖d‖ ^ (2 : ℕ) := by
  first
  | exact _root_.subgradient_testDirection_le_epsSliceError
  | exact _root_.subgradient_testDirection_le_epsSliceError (x := x) (p := p) (uε := uε) (d := d) (ε := ε) (hp := hp) (hε := hε) (huε := huε)
  | solve | apply _root_.subgradient_testDirection_le_epsSliceError <;> assumption
  | solve | symm; apply _root_.subgradient_testDirection_le_epsSliceError <;> assumption

#print axioms recovered_12
omit hf_proper hf_closed hf_convex in
                                                                                               
                                             

lemma recovered_13
    (hL_pos : 0 < L)
    {x p uε : E} {ε : ℝ}
    (hp :
      p ∈ euclideanSubdifferentialAt
        (fun y ↦ ((f □ ω.toEReal) y).toReal) x)
    (hε : 0 < ε)
    (huε : f uε + ω.toEReal (x - uε) <
      ((((f □ ω.toEReal) x).toReal + ε : ℝ) : EReal)) :
    ‖p - ∇ ω (x - uε)‖ ^ (2 : ℕ) ≤ 2 * (L : ℝ) * ε := by
  first
  | exact _root_.norm_sub_sq_le_two_mul_L_eps_of_subgradient_and_epsSlice
  | exact _root_.norm_sub_sq_le_two_mul_L_eps_of_subgradient_and_epsSlice (hL_pos := hL_pos) (x := x) (p := p) (uε := uε) (ε := ε) (hp := hp) (hε := hε) (huε := huε)
  | solve | apply _root_.norm_sub_sq_le_two_mul_L_eps_of_subgradient_and_epsSlice <;> assumption
  | solve | symm; apply _root_.norm_sub_sq_le_two_mul_L_eps_of_subgradient_and_epsSlice <;> assumption

#print axioms recovered_13
omit hf_proper hf_closed hf_convex in
                                                                                                  
                                                                   

lemma recovered_14
    (hL_pos : 0 < L)
    {x p q uε : E} {ε : ℝ}
    (hp :
      p ∈ euclideanSubdifferentialAt
        (fun y ↦ ((f □ ω.toEReal) y).toReal) x)
    (hq :
      q ∈ euclideanSubdifferentialAt
        (fun y ↦ ((f □ ω.toEReal) y).toReal) x)
    (hε : 0 < ε)
    (huε : f uε + ω.toEReal (x - uε) <
      ((((f □ ω.toEReal) x).toReal + ε : ℝ) : EReal)) :
    ‖p - q‖ ^ (2 : ℕ) ≤ 8 * (L : ℝ) * ε := by
  first
  | exact _root_.norm_sub_sq_le_eight_mul_L_eps_of_twoSubgradients_and_epsSlice
  | exact _root_.norm_sub_sq_le_eight_mul_L_eps_of_twoSubgradients_and_epsSlice (hL_pos := hL_pos) (x := x) (p := p) (q := q) (uε := uε) (ε := ε) (hp := hp) (hq := hq) (hε := hε) (huε := huε)
  | solve | apply _root_.norm_sub_sq_le_eight_mul_L_eps_of_twoSubgradients_and_epsSlice <;> assumption
  | solve | symm; apply _root_.norm_sub_sq_le_eight_mul_L_eps_of_twoSubgradients_and_epsSlice <;> assumption

#print axioms recovered_14
omit hf_proper hf_closed in
                                                                                             
                                                                 

lemma recovered_15
    (hL_pos : 0 < L) (x : E) :
    ∃ g : E,
      euclideanSubdifferentialAt (fun y ↦ ((f □ ω.toEReal) y).toReal) x = {g} := by
  first
  | exact _root_.euclideanSubdifferentialAt_infimalConvolution_toReal_eq_singleton
  | exact _root_.euclideanSubdifferentialAt_infimalConvolution_toReal_eq_singleton (hL_pos := hL_pos) (x := x)
  | solve | apply _root_.euclideanSubdifferentialAt_infimalConvolution_toReal_eq_singleton <;> assumption
  | solve | symm; apply _root_.euclideanSubdifferentialAt_infimalConvolution_toReal_eq_singleton <;> assumption

#print axioms recovered_15
omit hf_proper hf_closed in
                                                                                           
                                                              

lemma recovered_16
    (hL_pos : 0 < L) :
    quadratic_upper_model (fun y ↦ ((f □ ω.toEReal) y).toReal) L := by
  first
  | exact _root_.quadraticUpperModel_infimalConvolution_toReal
  | exact _root_.quadraticUpperModel_infimalConvolution_toReal (hL_pos := hL_pos)
  | solve | apply _root_.quadraticUpperModel_infimalConvolution_toReal <;> assumption
  | solve | symm; apply _root_.quadraticUpperModel_infimalConvolution_toReal <;> assumption

#print axioms recovered_16

theorem recovered_17
    : is_l_smooth_on (fun x ↦ ((f □ ω.toEReal) x).toReal) Set.univ L := by
  first
  | exact _root_.infimal_convolution_toReal_is_l_smooth
  | solve | apply _root_.infimal_convolution_toReal_is_l_smooth <;> assumption
  | solve | symm; apply _root_.infimal_convolution_toReal_is_l_smooth <;> assumption

#print axioms recovered_17

theorem recovered_18
    (x u : E)
    (hu : IsMinOn (fun v : E ↦ f v + ω.toEReal (x - v)) Set.univ u) :
    HasGradientAt (fun y ↦ ((f □ ω.toEReal) y).toReal) (∇ ω (x - u)) x := by
  first
  | exact _root_.hasGradientAt_infimal_convolution_toReal_of_isMinOn
  | exact _root_.hasGradientAt_infimal_convolution_toReal_of_isMinOn (x := x) (u := u) (hu := hu)
  | solve | apply _root_.hasGradientAt_infimal_convolution_toReal_of_isMinOn <;> assumption
  | solve | symm; apply _root_.hasGradientAt_infimal_convolution_toReal_of_isMinOn <;> assumption

#print axioms recovered_18

theorem recovered_19
    (x u : E)
    (hu : IsMinOn (fun v : E ↦ f v + ω.toEReal (x - v)) Set.univ u) :
    ∇ (fun y ↦ ((f □ ω.toEReal) y).toReal) x = ∇ ω (x - u) := by
  first
  | exact _root_.gradient_infimal_convolution_toReal_eq_gradient_sub_of_isMinOn
  | exact _root_.gradient_infimal_convolution_toReal_eq_gradient_sub_of_isMinOn (x := x) (u := u) (hu := hu)
  | solve | apply _root_.gradient_infimal_convolution_toReal_eq_gradient_sub_of_isMinOn <;> assumption
  | solve | symm; apply _root_.gradient_infimal_convolution_toReal_eq_gradient_sub_of_isMinOn <;> assumption

#print axioms recovered_19
omit hf_proper hf_closed hf_convex hω_convex hω_smooth hreal

end


end


end Recovery_F_66aaa48e8043057e1e81768e
