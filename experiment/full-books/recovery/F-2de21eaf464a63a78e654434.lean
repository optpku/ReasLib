import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Definition_8_25
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Filter.Extr
import ReasLib.Algebra.BigOperators.FiniteSum
import ReasLib.Analysis.Optimization.NetworkUtility
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2de21eaf464a63a78e654434






                                                                               

open scoped BigOperators

universe u v

section

variable {Source : Type u} {Link : Type v}
variable [Fintype Source] [DecidableEq Link]

                                                                                           
                                                                                                
                                                                                               
                                                                                          
                                                                                        
                                                                                                

                                                                                    
                                

def recovered_0 (u : Source → ℝ → ℝ) : (Source → ℝ) → ℝ :=
  fun x ↦ ∑ s : Source, u s (x s)

                                                                                               
                                                                      
                                                                        
                    

theorem recovered_owner_equation_0 (u : Source → ℝ → ℝ) : recovered_0 (u := u) = (_root_.finite_sum_objective (fun s (x : Source → ℝ) => u s (x s))) := by rfl
#print axioms recovered_owner_equation_0
#print axioms recovered_0
abbrev network_utility_objective (u : Source → ℝ → ℝ) : (Source → ℝ) → ℝ :=
  fun x ↦ ∑ s : Source, u s (x s)

                                                                                               
                                                                      
                                                                        
                    

@[simp] theorem recovered_1
    (u : Source → ℝ → ℝ) (x : Source → ℝ) :
    network_utility_objective u x = ∑ s : Source, u s (x s) := by
  -- Unfolding the objective exposes exactly the textbook sum of source utilities.
  rfl

/-  The total load induced on a link `ℓ` by the source-rate vector `x`, obtained by summing the
rates of the sources whose routes use `ℓ`. -/

#print axioms recovered_1
alias «network_utility_objective_apply» := recovered_1

def recovered_2
    (linksUsedBySource : Source → Finset Link) (x : Source → ℝ) (ℓ : Link) : ℝ :=
  ∑ s : Source, if ℓ ∈ linksUsedBySource s then x s else 0

                                                                                                 
                                                                                    
                                                                                        
                                               

example : @recovered_2 = (by first | exact @_root_.network_link_load | (apply _root_.network_link_load <;> assumption) | (intros; apply _root_.network_link_load <;> assumption)) := rfl
#print axioms recovered_2
abbrev network_link_load
    (linksUsedBySource : Source → Finset Link) (x : Source → ℝ) (ℓ : Link) : ℝ :=
  ∑ s : Source, if ℓ ∈ linksUsedBySource s then x s else 0

                                                                                                 
                                                                                    
                                                                                        
                                               

@[simp] theorem recovered_3
    (linksUsedBySource : Source → Finset Link) (x : Source → ℝ) (ℓ : Link) :
    network_link_load linksUsedBySource x ℓ =
      ∑ s : Source, if ℓ ∈ linksUsedBySource s then x s else 0 := by
  first
  | exact _root_.network_link_load_eq_sum
  | exact _root_.network_link_load_eq_sum (linksUsedBySource := linksUsedBySource) (x := x) (ℓ := ℓ)
  | solve | apply _root_.network_link_load_eq_sum <;> assumption
  | solve | symm; apply _root_.network_link_load_eq_sum <;> assumption

#print axioms recovered_3
alias «network_link_load_eq_sum» := recovered_3

def recovered_4
    (linksUsedBySource : Source → Finset Link) (c : Link → ℝ) (M : Source → ℝ) :
    Set (Source → ℝ) :=
  {x |
    (∀ ℓ : Link, network_link_load linksUsedBySource x ℓ ≤ c ℓ) ∧
      ∀ s : Source, x s ∈ Set.Icc 0 (M s)}

                                                                                              
                                                                                              
                                                                                              
                                                                                                

example : @recovered_4 = (by first | exact @_root_.network_utility_maximization_feasible_set | (apply _root_.network_utility_maximization_feasible_set <;> assumption) | (intros; apply _root_.network_utility_maximization_feasible_set <;> assumption)) := rfl
#print axioms recovered_4
abbrev network_utility_maximization_feasible_set
    (linksUsedBySource : Source → Finset Link) (c : Link → ℝ) (M : Source → ℝ) :
    Set (Source → ℝ) :=
  {x |
    (∀ ℓ : Link, network_link_load linksUsedBySource x ℓ ≤ c ℓ) ∧
      ∀ s : Source, x s ∈ Set.Icc 0 (M s)}

                                                                                              
                                                                                              
                                                                                              
                                                                                                

@[simp] theorem recovered_5
    {linksUsedBySource : Source → Finset Link} {c : Link → ℝ} {M : Source → ℝ}
    {x : Source → ℝ} :
    x ∈ network_utility_maximization_feasible_set linksUsedBySource c M ↔
      (∀ ℓ : Link, network_link_load linksUsedBySource x ℓ ≤ c ℓ) ∧
        ∀ s : Source, x s ∈ Set.Icc 0 (M s) := by
  first
  | exact _root_.mem_network_utility_maximization_feasible_set
  | exact _root_.mem_network_utility_maximization_feasible_set (linksUsedBySource := linksUsedBySource) (c := c) (M := M) (x := x)
  | solve | apply _root_.mem_network_utility_maximization_feasible_set <;> assumption
  | solve | symm; apply _root_.mem_network_utility_maximization_feasible_set <;> assumption

#print axioms recovered_5
alias «mem_network_utility_maximization_feasible_set» := recovered_5

theorem recovered_6
    {u : Source → ℝ → ℝ} {linksUsedBySource : Source → Finset Link}
    {c : Link → ℝ} {M : Source → ℝ} {x : Source → ℝ} :
    x ∈ network_utility_maximization_feasible_set linksUsedBySource c M ∧
      IsMaxOn
        (network_utility_objective u)
        (network_utility_maximization_feasible_set linksUsedBySource c M)
        x ↔
      (∀ ℓ : Link, network_link_load linksUsedBySource x ℓ ≤ c ℓ) ∧
        (∀ s : Source, x s ∈ Set.Icc 0 (M s)) ∧
        ∀ y : Source → ℝ,
          (∀ ℓ : Link, network_link_load linksUsedBySource y ℓ ≤ c ℓ) →
            (∀ s : Source, y s ∈ Set.Icc 0 (M s)) →
              network_utility_objective u y ≤ network_utility_objective u x := by
  constructor
  · rintro ⟨hx, hmax⟩
    rw [isMaxOn_iff] at hmax
    refine ⟨hx.1, hx.2, ?_⟩
    -- Any feasible comparison point `y` lies in the same feasible set, so `hmax` applies.
    intro y hy_capacity hy_box
    exact hmax y ⟨hy_capacity, hy_box⟩
  · rintro ⟨hx_capacity, hx_box, hopt⟩
    refine ⟨⟨hx_capacity, hx_box⟩, ?_⟩
    rw [isMaxOn_iff]
    -- Repackaging feasibility as set membership reduces the comparison step to `hopt`.
    intro y hy
    exact hopt y hy.1 hy.2


#print axioms recovered_6
alias «mem_and_isMaxOn_network_utility_maximization_feasible_set_iff» := recovered_6
end



end Recovery_F_2de21eaf464a63a78e654434
