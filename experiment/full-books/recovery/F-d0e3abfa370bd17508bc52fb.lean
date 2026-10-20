import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Lemma_8_2
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_3
import ReasLib.Analysis.Convex.EffectiveDomain
import ReasLib.Analysis.Optimization.DescentDirection
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d0e3abfa370bd17508bc52fb




                                                                               

universe u

open scoped Topology

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                              
                                                                                                
                        

                                                                                                  

lemma recovered_0
    (f : E → EReal) {x d : E} (hx : x ∈ interior (effective_domain f)) (hd : d ≠ 0) :
    ∃ ε > 0, ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) ε → x + t • d ∈ effective_domain f := by
  first
  | exact _root_.exists_smallRightInterval_ray_subset_effectiveDomain
  | exact _root_.exists_smallRightInterval_ray_subset_effectiveDomain (f := f) (x := x) (d := d) (hx := hx) (hd := hd)
  | solve | apply _root_.exists_smallRightInterval_ray_subset_effectiveDomain <;> assumption
  | solve | symm; apply _root_.exists_smallRightInterval_ray_subset_effectiveDomain <;> assumption

#print axioms recovered_0

lemma recovered_1
    (f : E → EReal) {x d : E} {t : ℝ}
    (hfx_bot : f x ≠ ⊥) (hfx_top : f x ≠ ⊤) (ht : 0 < t)
    (hq : (f (x + t • d) - f x) / (t : EReal) < 0) :
    f (x + t • d) < f x := by
  first
  | exact _root_.lt_of_diffQuotient_neg
  | exact _root_.lt_of_diffQuotient_neg (f := f) (x := x) (d := d) (t := t) (hfx_bot := hfx_bot) (hfx_top := hfx_top) (ht := ht) (hq := hq)
  | solve | apply _root_.lt_of_diffQuotient_neg <;> assumption
  | solve | symm; apply _root_.lt_of_diffQuotient_neg <;> assumption

#print axioms recovered_1

theorem recovered_2
    (f : E → EReal) (x d : E) (h_ne_bot : ∀ y, f y ≠ ⊥)
    (hx : x ∈ interior (effective_domain f))
    (hd : is_descent_direction_at f x d) :
    ∃ ε > 0, ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) ε →
      x + t • d ∈ effective_domain f ∧ f (x + t • d) < f x := by
  first
  | exact _root_.exists_strict_decrease_along_descent_direction
  | exact _root_.exists_strict_decrease_along_descent_direction (f := f) (x := x) (d := d) (h_ne_bot := h_ne_bot) (hx := hx) (hd := hd)
  | solve | apply _root_.exists_strict_decrease_along_descent_direction <;> assumption
  | solve | symm; apply _root_.exists_strict_decrease_along_descent_direction <;> assumption

#print axioms recovered_2

theorem recovered_3
    (f : E → EReal) (x d : E) (h_ne_bot : ∀ y, f y ≠ ⊥)
    (hx : x ∈ interior (effective_domain f))
    (hd : is_descent_direction_at f x d) :
    ∃ ε > 0, ∀ t : ℝ, t ∈ Set.Ioc (0 : ℝ) ε →
      x + t • d ∈ effective_domain f ∧ f (x + t • d) < f x := by
  first
  | exact _root_.exists_strict_decrease_along_descent_direction
  | exact _root_.exists_strict_decrease_along_descent_direction (f := f) (x := x) (d := d) (h_ne_bot := h_ne_bot) (hx := hx) (hd := hd)
  | solve | apply _root_.exists_strict_decrease_along_descent_direction <;> assumption
  | solve | symm; apply _root_.exists_strict_decrease_along_descent_direction <;> assumption

#print axioms recovered_3
end



end Recovery_F_d0e3abfa370bd17508bc52fb
