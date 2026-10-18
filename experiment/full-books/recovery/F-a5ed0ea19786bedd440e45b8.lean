import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Theorem_9_12.Objective
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a5ed0ea19786bedd440e45b8



noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ψ ω : E → EReal} {a b : E}

                                                                                             
                                     

def recovered_0 (ψ ω : E → EReal) (b : E) : E → EReal :=
  fun x ↦ ψ x + B[ω] x b


example : @recovered_0 = @_root_.secondProxObjective := rfl
#print axioms recovered_0
namespace SecondProxObjective

                                                                  

@[simp] theorem recovered_1 (ψ ω : E → EReal) (b x : E) :
    secondProxObjective ψ ω b x = ψ x + B[ω] x b := by
  first
  | exact _root_.SecondProxObjective.apply
  | exact _root_.SecondProxObjective.apply (ψ := ψ) (ω := ω) (b := b) (x := x)
  | solve | apply _root_.SecondProxObjective.apply <;> assumption

#print axioms SecondProxObjective.recovered_1

@[simp] theorem recovered_2 (ψ ω : E → EReal) (b : E) :
    effective_domain (secondProxObjective ψ ω b) = effective_domain ψ := by
  first
  | exact _root_.SecondProxObjective.effectiveDomain
  | exact _root_.SecondProxObjective.effectiveDomain (ψ := ψ) (ω := ω) (b := b)
  | solve | apply _root_.SecondProxObjective.effectiveDomain <;> assumption

#print axioms SecondProxObjective.recovered_2

theorem recovered_3
    (hψ : IsProperExtendedRealFunction ψ)
    (ha : IsMinOn (secondProxObjective ψ ω b) Set.univ a) :
    a ∈ effective_domain ψ := by
  first
  | exact _root_.SecondProxObjective.minimizer_mem_effective_domain
  | exact _root_.SecondProxObjective.minimizer_mem_effective_domain (hψ := hψ) (ha := ha)
  | solve | apply _root_.SecondProxObjective.minimizer_mem_effective_domain <;> assumption

#print axioms SecondProxObjective.recovered_3
end SecondProxObjective

end


end


end Recovery_F_a5ed0ea19786bedd440e45b8
