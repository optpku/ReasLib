import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f4a796ceaaa6772bd9f2e28f












                                                                               

universe u

open Filter
open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

  
                                                                                           
                                                                                               
                                                      
  
recall IsProperExtendedRealFunction
recall directional_derivative
recall subdifferential
recall finite_domain
recall subdifferential_nonempty_at_interior_point
recall value_ge_value_add_directional_derivative_of_mem_effective_domain
recall directional_derivative_nonneg_smul
recall directionalDerivativeSegmentIneq

omit [FiniteDimensional ℝ E] in
                                                                                                 
                                                                

lemma recovered_0
    {f : E → EReal} [IsProperExtendedRealFunction f] {x v : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    directional_derivative f x v = ((directional_derivative f x v).toReal : EReal) := by
  first
  | exact _root_.directionalDerivative_eq_coe_toReal_at_interior_point
  | exact _root_.directionalDerivative_eq_coe_toReal_at_interior_point (f := f) (x := x) (v := v) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directionalDerivative_eq_coe_toReal_at_interior_point <;> assumption

#print axioms recovered_0
omit [FiniteDimensional ℝ E] in
                                                                                           
                      

lemma recovered_1
    {f : E → EReal} [IsProperExtendedRealFunction f] {x u v : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    (directional_derivative f x (u + v)).toReal ≤
      (directional_derivative f x u).toReal + (directional_derivative f x v).toReal := by
  first
  | exact _root_.directionalDerivativeToReal_add_le_at_interior_point
  | exact _root_.directionalDerivativeToReal_add_le_at_interior_point (f := f) (x := x) (u := u) (v := v) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directionalDerivativeToReal_add_le_at_interior_point <;> assumption

#print axioms recovered_1
omit [FiniteDimensional ℝ E] in
                                                       
                                                                                         
               

lemma recovered_2
    {f : E → EReal} [IsProperExtendedRealFunction f] {x : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    (∀ a : ℝ, 0 < a → ∀ v : E,
        (directional_derivative f x (a • v)).toReal =
          a * (directional_derivative f x v).toReal) ∧
      ∀ u v : E,
        (directional_derivative f x (u + v)).toReal ≤
          (directional_derivative f x u).toReal + (directional_derivative f x v).toReal := by
  first
  | exact _root_.directionalDerivativeToRealSublinear
  | exact _root_.directionalDerivativeToRealSublinear (f := f) (x := x) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directionalDerivativeToRealSublinear <;> assumption

#print axioms recovered_2
omit [FiniteDimensional ℝ E] in
                                                                                                  
                                                   

lemma recovered_3
    {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) (hd : d ≠ 0) :
    ∃ g : Module.Dual ℝ E,
      (∀ v : E, g v ≤ (directional_derivative f x v).toReal) ∧
        ((g d : ℝ) : EReal) = directional_derivative f x d := by
  first
  | exact _root_.existsDominatedLinearFunctional_eqDirectionalDerivative
  | exact _root_.existsDominatedLinearFunctional_eqDirectionalDerivative (f := f) (x := x) (d := d) (hconvex := hconvex) (hx := hx) (hd := hd)
  | solve | apply _root_.existsDominatedLinearFunctional_eqDirectionalDerivative <;> assumption

#print axioms recovered_3
omit [FiniteDimensional ℝ E] in
                                                                                             
                                             

lemma recovered_4
    {f : E → EReal} [IsProperExtendedRealFunction f] {x : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f))
    {g : Module.Dual ℝ E}
    (hg_dom : ∀ v : E, g v ≤ (directional_derivative f x v).toReal) :
    g ∈ ∂f(x) := by
  first
  | exact _root_.dominatedLinearFunctional_memSubdifferential
  | exact _root_.dominatedLinearFunctional_memSubdifferential (f := f) (x := x) (hconvex := hconvex) (hx := hx) (g := g) (hg_dom := hg_dom)
  | solve | apply _root_.dominatedLinearFunctional_memSubdifferential <;> assumption

#print axioms recovered_4
omit [FiniteDimensional ℝ E] in
                                                                                            
              

lemma recovered_5
    {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f))
    {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)) :
    (g d : EReal) ≤ directional_derivative f x d := by
  first
  | exact _root_.subgradientPairing_leDirectionalDerivative
  | exact _root_.subgradientPairing_leDirectionalDerivative (f := f) (x := x) (d := d) (hconvex := hconvex) (hx := hx) (g := g) (hg := hg)
  | solve | apply _root_.subgradientPairing_leDirectionalDerivative <;> assumption

#print axioms recovered_5

theorem recovered_6
    {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f)
    (hx : x ∈ interior (effective_domain f)) :
    IsGreatest ((fun g : Module.Dual ℝ E ↦ (g d : EReal)) '' ∂f(x))
      (directional_derivative f x d) := by
  first
  | exact _root_.directional_derivative_isGreatest_subgradient_pairings_at_interior_point
  | exact _root_.directional_derivative_isGreatest_subgradient_pairings_at_interior_point (f := f) (x := x) (d := d) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.directional_derivative_isGreatest_subgradient_pairings_at_interior_point <;> assumption

#print axioms recovered_6

theorem recovered_7
    {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f))
    {g : Module.Dual ℝ E} (hg : g ∈ ∂f(x)) :
    (g d : EReal) ≤ directional_derivative f x d := by
  first
  | exact _root_.subgradient_pairing_le_directional_derivative_at_interior_point
  | exact _root_.subgradient_pairing_le_directional_derivative_at_interior_point (f := f) (x := x) (d := d) (hconvex := hconvex) (hx := hx) (g := g) (hg := hg)
  | solve | apply _root_.subgradient_pairing_le_directional_derivative_at_interior_point <;> assumption

#print axioms recovered_7

theorem recovered_8
    {f : E → EReal} [IsProperExtendedRealFunction f] {x d : E}
    (hconvex : is_convex_function f) (hx : x ∈ interior (effective_domain f)) :
    ∃ g ∈ ∂f(x), (g d : EReal) = directional_derivative f x d := by
  first
  | exact _root_.exists_subgradient_pairing_eq_directional_derivative_at_interior_point
  | exact _root_.exists_subgradient_pairing_eq_directional_derivative_at_interior_point (f := f) (x := x) (d := d) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.exists_subgradient_pairing_eq_directional_derivative_at_interior_point <;> assumption

#print axioms recovered_8
end



end Recovery_F_f4a796ceaaa6772bd9f2e28f
