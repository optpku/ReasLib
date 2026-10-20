import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_5
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b4a60802b25b3af5040136a1





                                                                               

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]

                                                                                   
                                                                                                 
                                                                       
                                                                                              
                                            


instance recovered_0 (g : E → EReal) [Fact (LowerSemicontinuous g)] :
    LowerSemicontinuous g :=
  ‹Fact (LowerSemicontinuous g)›.1


example : @recovered_0 = (by first | exact @_root_.instLowerSemicontinuousOfFact | (apply _root_.instLowerSemicontinuousOfFact <;> assumption) | (intros; apply _root_.instLowerSemicontinuousOfFact <;> assumption)) := rfl
#print axioms recovered_0
noncomputable abbrev instLowerSemicontinuousOfFact := @_root_.instLowerSemicontinuousOfFact

instance recovered_1 (g : E → EReal) [Fact (is_convex_function g)] :
    is_convex_function g :=
  ‹Fact (is_convex_function g)›.1

                                                                                          
                                                                                        
                                                                         

example : @recovered_1 = (by first | exact @_root_.instIsConvexFunctionOfFact | (apply _root_.instIsConvexFunctionOfFact <;> assumption) | (intros; apply _root_.instIsConvexFunctionOfFact <;> assumption)) := rfl
#print axioms recovered_1
noncomputable abbrev instIsConvexFunctionOfFact := @_root_.instIsConvexFunctionOfFact

def recovered_2 (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)] (L : PosReal) :
    interior (effective_domain f) → E :=
  fun x ↦
    (L : ℝ) • ((x : E) - T[L, f, g] x)


                                                                     
                            

example : @recovered_2 = (by first | exact @_root_.gradient_mapping | (apply _root_.gradient_mapping <;> assumption) | (intros; apply _root_.gradient_mapping <;> assumption)) := rfl
#print axioms recovered_2
noncomputable abbrev gradient_mapping := @_root_.gradient_mapping

@[simp] theorem recovered_3
    (f g : E → EReal) [IsProperExtendedRealFunction g]
    [Fact (LowerSemicontinuous g)] [Fact (is_convex_function g)] (L : PosReal)
    (x : interior (effective_domain f)) :
    G[L, f, g] x =
      (L : ℝ) • ((x : E) - T[L, f, g] x) := by
  first
  | exact _root_.gradient_mapping_apply
  | exact _root_.gradient_mapping_apply (f := f) (g := g) (L := L) (x := x)
  | solve | apply _root_.gradient_mapping_apply <;> assumption
  | solve | symm; apply _root_.gradient_mapping_apply <;> assumption

#print axioms recovered_3
alias «gradient_mapping_apply» := recovered_3
section CoeReal

variable (f : E → ℝ) (g : E → EReal)
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
  [Fact (is_convex_function g)]

                                                                                      
                                                                                       
                                                                                             
       

                                                                                               
                                                                                         
                     

abbrev recovered_4
    (f : E → ℝ) (g : E → EReal)
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)] (L : PosReal) : E → E :=
  fun x ↦
    G[L, f.toEReal, g] (interior_effective_domain_point_of_real f x)



example : @recovered_4 = (by first | exact @_root_.prox_gradient_mapping | (apply _root_.prox_gradient_mapping <;> assumption) | (intros; apply _root_.prox_gradient_mapping <;> assumption)) := rfl
#print axioms recovered_4
abbrev prox_gradient_mapping
    (f : E → ℝ) (g : E → EReal)
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)] (L : PosReal) : E → E :=
  fun x ↦
    G[L, f.toEReal, g] (interior_effective_domain_point_of_real f x)



                                                                                         
                                                                        

@[simp] theorem recovered_5 (L : PosReal) (x : E) :
    G[L; f, g] x = G[L, f.toEReal, g] (interior_effective_domain_point_of_real f x) := by
  first
  | exact _root_.prox_gradient_mapping_apply
  | exact _root_.prox_gradient_mapping_apply (L := L) (x := x)
  | solve | apply _root_.prox_gradient_mapping_apply <;> assumption
  | solve | symm; apply _root_.prox_gradient_mapping_apply <;> assumption

#print axioms recovered_5
alias «prox_gradient_mapping_apply» := recovered_5
end CoeReal

end


end


end Recovery_F_b4a60802b25b3af5040136a1
