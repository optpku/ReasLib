import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Theorem_9_12.Linearized
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fcb496d7da434dc640b38841





noncomputable section

open scoped Gradient

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {ψ ω : E → EReal} {a b : E}

                                                                                           
                                 

def recovered_0 (ψ ω : E → EReal) (b : E) : E → EReal :=
  fun x ↦
    ψ x +
      ((ω x).toReal - inner ℝ (∇ (fun z ↦ (ω z).toReal) b) x : ℝ)

                                                                                 

example : @recovered_0 = @_root_.linearizedSecondProxObjective := rfl
#print axioms recovered_0

def recovered_1 (ψ ω : E → EReal) (b : E) : E → EReal :=
  fun x ↦ ψ x + (((-inner ℝ (∇ (fun z ↦ (ω z).toReal) b) x : ℝ)) : EReal)


example : @recovered_1 = @_root_.affinePerturbedPenalty := rfl
#print axioms recovered_1
namespace SecondProxObjective

                                                                                              

lemma recovered_2
    (ψ ω : E → EReal) (b x : E) :
    secondProxObjective ψ ω b x =
      linearizedSecondProxObjective ψ ω b x +
        (((inner ℝ (∇ (fun z ↦ (ω z).toReal) b) b - (ω b).toReal : ℝ)) : EReal) := by
  first
  | exact _root_.SecondProxObjective.eq_linearized_add_const
  | exact _root_.SecondProxObjective.eq_linearized_add_const (ψ := ψ) (ω := ω) (b := b) (x := x)
  | solve | apply _root_.SecondProxObjective.eq_linearized_add_const <;> assumption

#print axioms SecondProxObjective.recovered_2

lemma recovered_3
    (ψ ω : E → EReal) (b a : E)
    (ha : IsMinOn (secondProxObjective ψ ω b) Set.univ a) :
    IsMinOn (linearizedSecondProxObjective ψ ω b) Set.univ a := by
  first
  | exact _root_.SecondProxObjective.isMinOn_linearized
  | exact _root_.SecondProxObjective.isMinOn_linearized (ψ := ψ) (ω := ω) (b := b) (a := a) (ha := ha)
  | solve | apply _root_.SecondProxObjective.isMinOn_linearized <;> assumption

#print axioms SecondProxObjective.recovered_3
end SecondProxObjective

namespace AffinePerturbedPenalty

                                                                                         

lemma recovered_4
    (ψ ω : E → EReal) (b : E) :
    effective_domain (affinePerturbedPenalty ψ ω b) = effective_domain ψ := by
  first
  | exact _root_.AffinePerturbedPenalty.effectiveDomain
  | exact _root_.AffinePerturbedPenalty.effectiveDomain (ψ := ψ) (ω := ω) (b := b)
  | solve | apply _root_.AffinePerturbedPenalty.effectiveDomain <;> assumption

#print axioms AffinePerturbedPenalty.recovered_4

lemma recovered_5
    (ψ ω : E → EReal) (b : E)
    (hψ_proper : IsProperExtendedRealFunction ψ) :
    IsProperExtendedRealFunction (affinePerturbedPenalty ψ ω b) := by
  first
  | exact _root_.AffinePerturbedPenalty.proper
  | exact _root_.AffinePerturbedPenalty.proper (ψ := ψ) (ω := ω) (b := b) (hψ_proper := hψ_proper)
  | solve | apply _root_.AffinePerturbedPenalty.proper <;> assumption

#print axioms AffinePerturbedPenalty.recovered_5
end AffinePerturbedPenalty

namespace LinearizedSecondProxObjective

                                                                                                  
                           

lemma recovered_6
    (ψ ω : E → EReal) (b x : E) :
    linearizedSecondProxObjective ψ ω b x =
      affinePerturbedPenalty ψ ω b x + (ω x).toReal := by
  first
  | exact _root_.LinearizedSecondProxObjective.eq_affinePerturbed_add_toReal
  | exact _root_.LinearizedSecondProxObjective.eq_affinePerturbed_add_toReal (ψ := ψ) (ω := ω) (b := b) (x := x)
  | solve | apply _root_.LinearizedSecondProxObjective.eq_affinePerturbed_add_toReal <;> assumption

#print axioms LinearizedSecondProxObjective.recovered_6

lemma recovered_7
    (ψ ω : E → EReal) (b : E) :
    effective_domain (linearizedSecondProxObjective ψ ω b) = effective_domain ψ := by
  first
  | exact _root_.LinearizedSecondProxObjective.effectiveDomain
  | exact _root_.LinearizedSecondProxObjective.effectiveDomain (ψ := ψ) (ω := ω) (b := b)
  | solve | apply _root_.LinearizedSecondProxObjective.effectiveDomain <;> assumption

#print axioms LinearizedSecondProxObjective.recovered_7

lemma recovered_8
    (ψ ω : E → EReal) (b : E) {σ : ℝ}
    (hω : IsBregmanPotentialOn ω (effective_domain ψ) σ) :
    linearizedSecondProxObjective ψ ω b =
      fun x ↦ affinePerturbedPenalty ψ ω b x + ω x := by
  first
  | exact _root_.LinearizedSecondProxObjective.eq_affinePerturbed_add
  | exact _root_.LinearizedSecondProxObjective.eq_affinePerturbed_add (ψ := ψ) (ω := ω) (b := b) (σ := σ) (hω := hω)
  | solve | apply _root_.LinearizedSecondProxObjective.eq_affinePerturbed_add <;> assumption

#print axioms LinearizedSecondProxObjective.recovered_8
end LinearizedSecondProxObjective

end


end


end Recovery_F_fcb496d7da434dc640b38841
