import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_3
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_245ac026c5e28b824043b8f6



universe u

open Filter
open scoped Topology

section

variable {p : ℕ} {Ei : Fin p → Type u}
variable [∀ i, PseudoMetricSpace (Ei i)]

                                                                                                
                                                                                             
         

def recovered_0
    (F : ((i : Fin p) → Ei i) → EReal) : Prop :=
  ∀ {xBar : (i : Fin p) → Ei i},
    xBar ∈ effective_domain F →
      ∀ (i : Fin p) ⦃zi : Ei i⦄,
        Function.update xBar i zi ∈ effective_domain F →
          F (Function.update xBar i zi) < F xBar →
            ∀ s ∈ 𝓝 zi,
              {xBase |
                  ∃ zi' ∈ s,
                    Function.update xBase i zi' ∈ effective_domain F ∧
                      F (Function.update xBase i zi') < F xBar} ∈
                𝓝 xBar

                                                                                                  
                                                                                            
                                                                                           
                                                                                                 
                                                                  

example : @recovered_0 = @_root_.AlternatingMinimizationStrictCompetitorRecovery := rfl
#print axioms recovered_0

theorem recovered_1
    [ProperSpace ((i : Fin p) → Ei i)]
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (hclosed : LowerSemicontinuous F)
    (hcont : ContinuousOn F (effective_domain F))
    (hunique :
      ∀ xBar ∈ effective_domain F, ∀ i : Fin p,
        Set.Subsingleton (alternating_minimization_argmin F xBar i))
    (hlevel : ∀ α : ℝ, Bornology.IsBounded {x | F x ≤ (α : EReal)})
    (hrecover : AlternatingMinimizationStrictCompetitorRecovery F)
    (htraj : is_alternating_minimization_trajectory F x)
    (xBar : (i : Fin p) → Ei i)
    (hxBar : MapClusterPt xBar atTop x) :
    is_coordinatewise_minimum F xBar := by
  first
  | exact _root_.alternating_minimization_cluster_points_coordinatewise_minima
  | exact _root_.alternating_minimization_cluster_points_coordinatewise_minima (F := F) (x := x) (hclosed := hclosed) (hcont := hcont) (hunique := hunique) (hlevel := hlevel) (hrecover := hrecover) (htraj := htraj) (xBar := xBar) (hxBar := hxBar)
  | solve | apply _root_.alternating_minimization_cluster_points_coordinatewise_minima <;> assumption

#print axioms recovered_1

theorem recovered_2
    [ProperSpace ((i : Fin p) → Ei i)]
    (F : ((i : Fin p) → Ei i) → EReal)
    (x : ℕ → (i : Fin p) → Ei i)
    (hclosed : LowerSemicontinuous F)
    (hcont : ContinuousOn F (effective_domain F))
    (hunique :
      ∀ xBar ∈ effective_domain F, ∀ i : Fin p,
        Set.Subsingleton (alternating_minimization_argmin F xBar i))
    (hlevel : ∀ α : ℝ, Bornology.IsBounded {x | F x ≤ (α : EReal)})
    (hrecover : AlternatingMinimizationStrictCompetitorRecovery F)
    (htraj : is_alternating_minimization_trajectory F x) :
    Bornology.IsBounded (Set.range x) ∧
      ∀ xBar : (i : Fin p) → Ei i, MapClusterPt xBar atTop x →
        is_coordinatewise_minimum F xBar := by
  first
  | exact _root_.alternating_minimization_convergence_to_coordinatewise_minima
  | exact _root_.alternating_minimization_convergence_to_coordinatewise_minima (F := F) (x := x) (hclosed := hclosed) (hcont := hcont) (hunique := hunique) (hlevel := hlevel) (hrecover := hrecover) (htraj := htraj)
  | solve | apply _root_.alternating_minimization_convergence_to_coordinatewise_minima <;> assumption

#print axioms recovered_2
end



end Recovery_F_245ac026c5e28b824043b8f6
