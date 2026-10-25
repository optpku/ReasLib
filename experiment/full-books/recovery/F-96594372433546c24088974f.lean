import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_9
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import ReasLib.Analysis.Convex.StrongDualSubdifferential
import ReasLib.Analysis.Normed.StrongDual
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_96594372433546c24088974f




                                                                               

universe u

section

open Bornology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                              
                                                  

lemma recovered_0
    (f : E → EReal) (x : E) (g : StrongDual ℝ E) :
    g ∈ ∂ₛf(x) ↔
      x ∈ effective_domain f ∧
        ∀ y ∈ effective_domain f,
          f y ≥ f x + (((g : Module.Dual ℝ E) (y - x) : ℝ) : EReal) := by
  first
  | exact _root_.mem_strongDualSubdifferential_iff_forall_mem_effective_domain
  | exact _root_.mem_strongDualSubdifferential_iff_forall_mem_effective_domain (f := f) (x := x) (g := g)
  | solve | apply _root_.mem_strongDualSubdifferential_iff_forall_mem_effective_domain <;> assumption
  | solve | symm; apply _root_.mem_strongDualSubdifferential_iff_forall_mem_effective_domain <;> assumption

#print axioms recovered_0
alias «mem_strongDualSubdifferential_iff_forall_mem_effective_domain» := recovered_0

lemma recovered_1
    (f : E → EReal)
    (hdim :
      Module.finrank ℝ (affineSpan ℝ (effective_domain f)).direction <
        Module.finrank ℝ E) :
    ∃ z : E, ∃ v : StrongDual ℝ E,
      v z ≠ 0 ∧
        ∀ w ∈ (affineSpan ℝ (effective_domain f)).direction,
          ((v : Module.Dual ℝ E) w : ℝ) = 0 := by
  first
  | exact _root_.exists_annihilating_strongDual_of_affineSpan_direction_finrank_lt
  | exact _root_.exists_annihilating_strongDual_of_affineSpan_direction_finrank_lt (f := f) (hdim := hdim)
  | solve | apply _root_.exists_annihilating_strongDual_of_affineSpan_direction_finrank_lt <;> assumption
  | solve | symm; apply _root_.exists_annihilating_strongDual_of_affineSpan_direction_finrank_lt <;> assumption

#print axioms recovered_1
alias «exists_annihilating_strongDual_of_affineSpan_direction_finrank_lt» := recovered_1

lemma recovered_2
    (f : E → EReal) (x : E) {g v : StrongDual ℝ E}
    (hg : g ∈ ∂ₛf(x))
    (hv : ∀ w ∈ (affineSpan ℝ (effective_domain f)).direction,
      ((v : Module.Dual ℝ E) w : ℝ) = 0)
    (β : ℝ) :
    g + β • v ∈ ∂ₛf(x) := by
  first
  | exact _root_.add_smul_mem_strongDualSubdifferential_of_annihilates_direction
  | exact _root_.add_smul_mem_strongDualSubdifferential_of_annihilates_direction (f := f) (x := x) (g := g) (v := v) (hg := hg) (hv := hv) (β := β)
  | solve | apply _root_.add_smul_mem_strongDualSubdifferential_of_annihilates_direction <;> assumption
  | solve | symm; apply _root_.add_smul_mem_strongDualSubdifferential_of_annihilates_direction <;> assumption

#print axioms recovered_2
alias «add_smul_mem_strongDualSubdifferential_of_annihilates_direction» := recovered_2

lemma recovered_3
    {g v : StrongDual ℝ E} {z : E} (hz : v z ≠ 0) :
    ¬ IsBounded (Set.range fun β : ℝ => g + β • v) := by
  first
  | exact _root_.not_isBounded_range_add_smul_of_eval_ne_zero
  | exact _root_.not_isBounded_range_add_smul_of_eval_ne_zero (g := g) (v := v) (z := z) (hz := hz)
  | solve | apply _root_.not_isBounded_range_add_smul_of_eval_ne_zero <;> assumption
  | solve | symm; apply _root_.not_isBounded_range_add_smul_of_eval_ne_zero <;> assumption

#print axioms recovered_3
alias «not_isBounded_range_add_smul_of_eval_ne_zero» := recovered_3

theorem recovered_4
    (f : E → EReal) (x : E)
    (hdim :
      Module.finrank ℝ (affineSpan ℝ (effective_domain f)).direction <
        Module.finrank ℝ E)
    (hx : x ∈ subdifferential_domain f) :
    ¬ IsBounded (∂ₛ f(x)) := by
                                                                                         
                    
  rcases mem_subdifferential_domain.mp hx with ⟨η, hη⟩
  let g₀ : StrongDual ℝ E := LinearMap.toContinuousLinearMap η
  have hg₀ : g₀ ∈ ∂ₛf(x) := by
    simpa [g₀] using hη
                                                                                           
  rcases exists_annihilating_strongDual_of_affineSpan_direction_finrank_lt f hdim with
    ⟨z, v, hvz, hvdir⟩
                                                                                              
                              
  intro hbounded
  have hline_subset : Set.range (fun β : ℝ => g₀ + β • v) ⊆ ∂ₛf(x) := by
    intro h hh
    rcases hh with ⟨β, rfl⟩
    exact add_smul_mem_strongDualSubdifferential_of_annihilates_direction f x hg₀ hvdir β
  have hline_bounded : IsBounded (Set.range fun β : ℝ => g₀ + β • v) :=
    IsBounded.subset hbounded hline_subset
  exact not_isBounded_range_add_smul_of_eval_ne_zero hvz hline_bounded
#print axioms recovered_4
alias «subdifferential_unbounded_of_affineSpan_effective_domain_direction_finrank_lt» := recovered_4
end



end Recovery_F_96594372433546c24088974f
