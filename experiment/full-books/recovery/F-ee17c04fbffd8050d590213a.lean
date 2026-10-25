import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_9
import ReasLib.Analysis.Optimization.AbsoluteSymmetry
import ReasLib.Data.Fin.Rearrangement
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ee17c04fbffd8050d590213a



                                                                               

namespace Function

noncomputable section

section

variable {n : ℕ}

                                                                                               
                                                                                              
                                                                                             
                                                                                                   
                                                      

                                                                                              
                                                                            

def recovered_0 (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (((List.ofFn x).mergeSort (· ≥ ·)).getD i 0)


example : @Function.recovered_0 = (by first | exact @_root_.Function.descendingRearrangement | (apply _root_.Function.descendingRearrangement <;> assumption) | (intros; apply _root_.Function.descendingRearrangement <;> assumption)) := rfl
#print axioms Function.recovered_0
abbrev descendingRearrangement (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (((List.ofFn x).mergeSort (· ≥ ·)).getD i 0)


open scoped _root_.Function

                                                                                                 
                                                               
                                                                                              
                                 

theorem recovered_1 (x : Fin n → ℝ) (i : Fin n) :
    descendingRearrangement x i = (((List.ofFn x).mergeSort (· ≥ ·)).getD i 0) :=  by
  -- Unfolding the rearrangement shows that coordinate evaluation is definitional.
  rfl

/-  Definition 7.9: a proper extended-real-valued function on `ℝ^n` is absolutely permutation
symmetric when it depends only on the decreasing rearrangement `|x|↓` of the absolute coordinate
values, equivalently on the signed-permutation orbit of `x`. -/

#print axioms Function.recovered_1
alias «descendingRearrangement_apply» := Function.recovered_1

class recovered_structure_2 (f : (Fin n → ℝ) → EReal) : Prop
    where
  ne_bot : ∀ x, f x ≠ ⊥
  effective_domain_nonempty : {x | f x < ⊤}.Nonempty
  map_eq_abs_descendingRearrangement (x : Fin n → ℝ) : f x = f (|x|↓)

                                                                                                
                                                                                 
                                                                                                 
                                                                                                 
                                                                  

theorem recovered_structure_equivalence_2 (f : (Fin n → ℝ) → EReal) : recovered_structure_2 (f := f) ↔ (_root_.Function.IsAbsolutelyPermutationSymmetric f) := by
  constructor
  · intro h
    exact { ne_bot := h.ne_bot, effective_domain_nonempty := h.effective_domain_nonempty, map_eq_abs_descendingRearrangement := h.map_eq_abs_descendingRearrangement }
  · intro h
    exact ⟨h.ne_bot, h.effective_domain_nonempty, h.map_eq_abs_descendingRearrangement⟩
#print axioms recovered_structure_equivalence_2
abbrev IsAbsolutelyPermutationSymmetric := @recovered_structure_2

theorem recovered_3
    (f : (Fin n → ℝ) → EReal) :
    IsAbsolutelyPermutationSymmetric f ↔
      (∀ x, f x ≠ ⊥) ∧ {x | f x < ⊤}.Nonempty ∧
        ∀ x : Fin n → ℝ, f x = f (|x|↓) :=  by
  constructor
  · intro hf
    -- Read the three required properties directly from the class fields.
    exact ⟨hf.ne_bot, hf.effective_domain_nonempty, hf.map_eq_abs_descendingRearrangement⟩
  · rintro ⟨h_ne_bot, h_nonempty, h_map⟩
    -- Repackage the properness data and the rearrangement invariance into the class.
    exact ⟨h_ne_bot, h_nonempty, h_map⟩

-- Proof sketch: the constant zero function is proper, and the defining identity
-- `f x = f (|x|↓)` is immediate because both sides evaluate to `0`.
/-  The constant zero extended-real-valued function on `ℝ^n` is absolutely permutation
symmetric. -/

#print axioms Function.recovered_3
alias «isAbsolutelyPermutationSymmetric_iff_forall_eq_abs_descendingRearrangement» := Function.recovered_3

def recovered_4 : IsAbsolutelyPermutationSymmetric (fun _ : Fin n → ℝ ↦ (0 : EReal)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
                                                             
    simp
  ·                                                                       
    refine ⟨0, ?_⟩
    simp
  · intro x
                                                                 
    simp


#print axioms recovered_4
theorem recovered_instance_equation_4 : ((recovered_structure_equivalence_2 (n := n) _).mp (recovered_4 (n := n))) = (_root_.Function.IsAbsolutelyPermutationSymmetric.zero_instance (n := n)) := Subsingleton.elim _ _
#print axioms recovered_instance_equation_4
end

end

end Function



end Recovery_F_ee17c04fbffd8050d590213a
