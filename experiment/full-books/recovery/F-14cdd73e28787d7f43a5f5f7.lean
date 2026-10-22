import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_7.ProjectionStep
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_12
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import ReasLib.Analysis.Optimization.FiniteIntersectionProjection
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_14cdd73e28787d7f43a5f5f7





open scoped BigOperators

noncomputable section

universe u

section

variable {E : Type u} [AddCommMonoid E] {p : ℕ}

                                                                                            
             

def recovered_0
    (d : E) (y : Fin p → E) : E :=
  (∑ i, y i) + d

                                                                                      

example : @recovered_0 = (by first | exact @_root_.finite_intersection_projection_primal_point | (apply _root_.finite_intersection_projection_primal_point <;> assumption) | (intros; apply _root_.finite_intersection_projection_primal_point <;> assumption)) := rfl
#print axioms recovered_0

@[simp] theorem recovered_1
    (d : E) (y : Fin p → E) :
    finite_intersection_projection_primal_point d y = (∑ i, y i) + d := by
  first
  | exact _root_.finite_intersection_projection_primal_point_eq
  | exact _root_.finite_intersection_projection_primal_point_eq (d := d) (y := y)
  | solve | apply _root_.finite_intersection_projection_primal_point_eq <;> assumption
  | solve | symm; apply _root_.finite_intersection_projection_primal_point_eq <;> assumption

#print axioms recovered_1
end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ}

                                                                                                 
                                   
                                                  

def recovered_2
    (C : Fin p → Set E) (hC_nonempty : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
    (hC_convex : ∀ i, Convex ℝ (C i)) (L : PosReal) (x : E) (y : Fin p → E) :
    Fin p → E :=
  fun i ↦
    y i - (1 / L : ℝ) • x +
      (1 / L : ℝ) •
        Pp[C i, hC_nonempty i, hC_closed i, hC_convex i] (x - (L : ℝ) • y i)

                                                                                               
                                                          

example : @recovered_2 = (by first | exact @_root_.finite_intersection_projection_dual_update | (apply _root_.finite_intersection_projection_dual_update <;> assumption) | (intros; apply _root_.finite_intersection_projection_dual_update <;> assumption)) := rfl
#print axioms recovered_2

@[simp] theorem recovered_3
    (C : Fin p → Set E) (hC_nonempty : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
    (hC_convex : ∀ i, Convex ℝ (C i)) (L : PosReal) (x : E) (y : Fin p → E) (i : Fin p) :
    finite_intersection_projection_dual_update C hC_nonempty hC_closed hC_convex L x y i =
      y i - (1 / L : ℝ) • x +
        (1 / L : ℝ) •
          Pp[C i, hC_nonempty i, hC_closed i, hC_convex i] (x - (L : ℝ) • y i) := by
  first
  | exact _root_.finite_intersection_projection_dual_update_apply
  | exact _root_.finite_intersection_projection_dual_update_apply (C := C) (hC_nonempty := hC_nonempty) (hC_closed := hC_closed) (hC_convex := hC_convex) (L := L) (x := x) (y := y) (i := i)
  | solve | apply _root_.finite_intersection_projection_dual_update_apply <;> assumption
  | solve | symm; apply _root_.finite_intersection_projection_dual_update_apply <;> assumption

#print axioms recovered_3
end


end


end Recovery_F_14cdd73e28787d7f43a5f5f7
