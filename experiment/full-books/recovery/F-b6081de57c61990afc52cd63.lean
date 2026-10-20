import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Theorem_8_42
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap08.DualConstraintVector
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
import ReasLib.Analysis.Optimization.DualSuperlevelSet
import ReasLib.Analysis.Optimization.StrictFeasibilityMargin
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b6081de57c61990afc52cd63





                                                                               

noncomputable section

open scoped BigOperators

universe u

section

variable {E : Type u} {m : ℕ}

local notation "Λ" => EuclideanSpace ℝ (Fin m)

                                                                                            
                                                                                               
                                                                                               
                                                                                        
                                 

                                                                                                  
                                                                          

def recovered_0
    (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ) (μ : ℝ) : Set Λ :=
  {lam |
    (∀ i : Fin m, 0 ≤ lam i) ∧
      (μ : EReal) ≤ lagrangian_dual_objective X f (dual_constraint_vector g) lam}

                                                                                             
                                                                         
                                                                                          
                                        

example : @recovered_0 = (by first | exact @_root_.dual_objective_superlevel_set | (apply _root_.dual_objective_superlevel_set <;> assumption) | (intros; apply _root_.dual_objective_superlevel_set <;> assumption)) := rfl
#print axioms recovered_0
abbrev dual_objective_superlevel_set
    (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ) (μ : ℝ) : Set Λ :=
  {lam |
    (∀ i : Fin m, 0 ≤ lam i) ∧
      (μ : EReal) ≤ lagrangian_dual_objective X f (dual_constraint_vector g) lam}

                                                                                             
                                                                         
                                                                                          
                                        

@[simp] theorem recovered_1
    {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {μ : ℝ} {lam : Λ} :
    lam ∈ dual_objective_superlevel_set X f g μ ↔
      (∀ i : Fin m, 0 ≤ lam i) ∧
        (μ : EReal) ≤ lagrangian_dual_objective X f (dual_constraint_vector g) lam := by
  first
  | exact _root_.mem_dual_objective_superlevel_set
  | exact _root_.mem_dual_objective_superlevel_set (X := X) (f := f) (g := g) (μ := μ) (lam := lam)
  | solve | apply _root_.mem_dual_objective_superlevel_set <;> assumption
  | solve | symm; apply _root_.mem_dual_objective_superlevel_set <;> assumption

#print axioms recovered_1
alias «mem_dual_objective_superlevel_set» := recovered_1

def recovered_2 [NeZero m] (g : Fin m → E → ℝ) (x : E) : ℝ :=
  ((Finset.univ).image fun i : Fin m ↦ -g i x).min'
    (Finset.univ_nonempty.image fun i : Fin m ↦ -g i x)

                                                                                               
                                                           
                                                                                     

example : @recovered_2 = (by first | exact @_root_.strict_feasibility_margin | (apply _root_.strict_feasibility_margin <;> assumption) | (intros; apply _root_.strict_feasibility_margin <;> assumption)) := rfl
#print axioms recovered_2
abbrev strict_feasibility_margin [NeZero m] (g : Fin m → E → ℝ) (x : E) : ℝ :=
  ((Finset.univ).image fun i : Fin m ↦ -g i x).min'
    (Finset.univ_nonempty.image fun i : Fin m ↦ -g i x)

                                                                                               
                                                           
                                                                                     

@[simp] theorem recovered_3 [NeZero m]
    (g : Fin m → E → ℝ) (x : E) :
    strict_feasibility_margin g x =
      ((Finset.univ).image fun i : Fin m ↦ -g i x).min'
        (Finset.univ_nonempty.image fun i : Fin m ↦ -g i x) := by
  first
  | exact _root_.strict_feasibility_margin_def
  | exact _root_.strict_feasibility_margin_def (g := g) (x := x)
  | solve | apply _root_.strict_feasibility_margin_def <;> assumption
  | solve | symm; apply _root_.strict_feasibility_margin_def <;> assumption

#print axioms recovered_3
alias «strict_feasibility_margin_def» := recovered_3

lemma recovered_4 [NeZero m]
    {g : Fin m → E → ℝ} {xBar : E}
    (hgBar : ∀ i : Fin m, g i xBar < 0) :
    0 < strict_feasibility_margin g xBar := by
  first
  | exact _root_.strict_feasibility_margin_pos
  | exact _root_.strict_feasibility_margin_pos (g := g) (xBar := xBar) (hgBar := hgBar)
  | solve | apply _root_.strict_feasibility_margin_pos <;> assumption
  | solve | symm; apply _root_.strict_feasibility_margin_pos <;> assumption

#print axioms recovered_4
alias «strict_feasibility_margin_pos» := recovered_4

lemma recovered_5 [NeZero m]
    {g : Fin m → E → ℝ} {xBar : E} (i : Fin m) :
    strict_feasibility_margin g xBar ≤ -g i xBar := by
  first
  | exact _root_.strict_feasibility_margin_le_neg_constraint
  | exact _root_.strict_feasibility_margin_le_neg_constraint (g := g) (xBar := xBar) (i := i)
  | solve | apply _root_.strict_feasibility_margin_le_neg_constraint <;> assumption
  | solve | symm; apply _root_.strict_feasibility_margin_le_neg_constraint <;> assumption

#print axioms recovered_5
alias «strict_feasibility_margin_le_neg_constraint» := recovered_5

lemma recovered_6
    [NeZero m]
    {X : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {μ : ℝ}
    {xBar : E} {lam : Λ}
    (hxBar : xBar ∈ X)
    (hgBar : ∀ i : Fin m, g i xBar < 0)
    (hLam : lam ∈ dual_objective_superlevel_set X f g μ) :
    (∑ i, lam i) ≤ (f xBar - μ) / strict_feasibility_margin g xBar := by
  rcases (mem_dual_objective_superlevel_set.mp hLam) with ⟨hnonneg, hμ_le⟩
  have hmargin_pos : 0 < strict_feasibility_margin g xBar :=
    strict_feasibility_margin_pos (g := g) hgBar
  have hq_le :
      lagrangian_dual_objective X f (dual_constraint_vector g) lam ≤
        ((lagrangian f (dual_constraint_vector g) lam xBar : ℝ) : EReal) := by
                                                                      
    rw [lagrangian_dual_objective_eq_sInf]
    exact sInf_le (Set.mem_image_of_mem
      (fun x : E ↦ ((lagrangian f (dual_constraint_vector g) lam x : ℝ) : EReal)) hxBar)
  have hμ_le_lagrangian :
      (μ : EReal) ≤ ((lagrangian f (dual_constraint_vector g) lam xBar : ℝ) : EReal) :=
    le_trans hμ_le hq_le
  have hμ_le_real : μ ≤ lagrangian f (dual_constraint_vector g) lam xBar := by
    exact_mod_cast hμ_le_lagrangian
  have hweighted_le : ∑ i, lam i * (-g i xBar) ≤ f xBar - μ := by
                                                                        
    have hμ_le_real' : μ ≤ f xBar + ∑ i, lam i * g i xBar := by
      simpa [lagrangian_apply, dotProduct] using hμ_le_real
    have hneg_sum_le : -(∑ i, lam i * g i xBar) ≤ f xBar - μ := by
      linarith
    simpa using hneg_sum_le
  have hmargin_mul_sum :
      strict_feasibility_margin g xBar * ∑ i, lam i ≤
        ∑ i, lam i * (-g i xBar) := by
                                                                                   
    calc
      strict_feasibility_margin g xBar * ∑ i, lam i
          = ∑ i, strict_feasibility_margin g xBar * lam i := by
              rw [Finset.mul_sum]
      _ ≤ ∑ i, lam i * (-g i xBar) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        have hmul :
            strict_feasibility_margin g xBar * lam i ≤
              (-g i xBar) * lam i :=
          mul_le_mul_of_nonneg_right
            (strict_feasibility_margin_le_neg_constraint (g := g) (xBar := xBar) i)
            (hnonneg i)
        simpa [mul_comm] using hmul
                                                                        
  refine (le_div_iff₀ hmargin_pos).mpr ?_
  calc
    (∑ i, lam i) * strict_feasibility_margin g xBar
        = strict_feasibility_margin g xBar * ∑ i, lam i := by ring
    _ ≤ ∑ i, lam i * (-g i xBar) := hmargin_mul_sum
    _ ≤ f xBar - μ := hweighted_le
#print axioms recovered_6
alias «sum_le_div_strict_feasibility_margin_of_mem_dual_objective_superlevel_set» := recovered_6

lemma recovered_7
    {lam : Λ} (hnonneg : ∀ i : Fin m, 0 ≤ lam i) :
    ‖lam‖ ≤ ∑ i, lam i := by
  first
  | exact _root_.norm_le_sum_coords_of_nonneg
  | exact _root_.norm_le_sum_coords_of_nonneg (lam := lam) (hnonneg := hnonneg)
  | solve | apply _root_.norm_le_sum_coords_of_nonneg <;> assumption
  | solve | symm; apply _root_.norm_le_sum_coords_of_nonneg <;> assumption

#print axioms recovered_7
alias «norm_le_sum_coords_of_nonneg» := recovered_7

theorem recovered_8
    [NeZero m]
    (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ) (μ : ℝ) (xBar : E) (lam : Λ)
    (hxBar : xBar ∈ X)
    (hgBar : ∀ i : Fin m, g i xBar < 0)
    (hLam : lam ∈ dual_objective_superlevel_set X f g μ) :
    ‖lam‖ ≤ (f xBar - μ) / strict_feasibility_margin g xBar := by
  rcases (mem_dual_objective_superlevel_set.mp hLam) with ⟨hnonneg, -⟩
                                                                                           
  calc
    ‖lam‖ ≤ ∑ i, lam i := norm_le_sum_coords_of_nonneg hnonneg
    _ ≤ (f xBar - μ) / strict_feasibility_margin g xBar :=
      sum_le_div_strict_feasibility_margin_of_mem_dual_objective_superlevel_set
        (hxBar := hxBar) (hgBar := hgBar) hLam
#print axioms recovered_8
alias «norm_le_div_strict_feasibility_margin_of_mem_dual_objective_superlevel_set» := recovered_8
end


end


end Recovery_F_b6081de57c61990afc52cd63
