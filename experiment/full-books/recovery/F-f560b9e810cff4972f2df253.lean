import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Theorem_8_20
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f560b9e810cff4972f2df253









                                                                               

universe u

noncomputable section

section

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]
variable {m : ℕ}
variable {X XStar : Set E} {f : E → ℝ} {g : Fin m → E → ℝ} {fOpt : ℝ}

local notation "Λ" => EuclideanSpace ℝ (Fin m)
local notation "Eq0" => EuclideanSpace ℝ (Fin 0)
local notation "q" => lagrangian_dual_objective X f (dual_constraint_vector g)

                                                                                              
                   

abbrev recovered_0 (i : Fin m) : Λ :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

                                                                                              
                                                          

example : @recovered_0 = @_root_.dualProjectedSubgradientBasisVector := rfl
#print axioms recovered_0

abbrev recovered_1
    (phi : Module.Dual ℝ Λ) : Λ :=
  WithLp.toLp 2 (fun i : Fin m ↦ -(phi (dualProjectedSubgradientBasisVector i)))

                                                                                        
                                                                                          
                  

example : @recovered_1 = @_root_.dualProjectedSubgradientMultiplierOfFunctional := rfl
#print axioms recovered_1

abbrev recovered_2
    (X : Set E) (f : E → ℝ) (g : Fin m → E → ℝ) : Λ → EReal :=
  fun u ↦
    value_function
      X
      (fun x ↦ (f x : EReal))
      (fun i x ↦ (g i x : EReal))
      (0 : E →ₗ[ℝ] Eq0)
      0
      (u, 0)

                                                                                                 
                                                        

example : @recovered_2 = @_root_.dualProjectedSubgradientPerturbationValue := rfl
#print axioms recovered_2

lemma recovered_3
    {u : Λ} {x : E}
    (hxX : x ∈ X)
    (hxg : ∀ i : Fin m, g i x ≤ u i) :
    dualProjectedSubgradientPerturbationValue X f g u ≤ (f x : EReal) := by
  first
  | exact _root_.dualProjectedSubgradientPerturbationValue_le_of_mem
  | exact _root_.dualProjectedSubgradientPerturbationValue_le_of_mem (u := u) (x := x) (hxX := hxX) (hxg := hxg)
  | solve | apply _root_.dualProjectedSubgradientPerturbationValue_le_of_mem <;> assumption

#print axioms recovered_3

lemma recovered_4 (u : Λ) (i : Fin m) :
    |u i| ≤ ‖u‖ := by
  first
  | exact _root_.abs_coord_le_norm
  | exact _root_.abs_coord_le_norm (u := u) (i := i)
  | solve | apply _root_.abs_coord_le_norm <;> assumption

#print axioms recovered_4

lemma recovered_5
    (phi : Module.Dual ℝ Λ) :
    let lam : Λ := dualProjectedSubgradientMultiplierOfFunctional phi
    ∀ u : Λ, phi u = -dotProduct lam u := by
  first
  | exact _root_.dualProjectedSubgradientLinearFunctional_eq_negDotProduct
  | exact _root_.dualProjectedSubgradientLinearFunctional_eq_negDotProduct (phi := phi)
  | solve | apply _root_.dualProjectedSubgradientLinearFunctional_eq_negDotProduct <;> assumption

#print axioms recovered_5

lemma recovered_6
    {u w : Λ} (huw : ∀ i : Fin m, u i ≤ w i) :
    dualProjectedSubgradientPerturbationValue X f g u ≥
      dualProjectedSubgradientPerturbationValue X f g w := by
  first
  | exact _root_.dualProjectedSubgradientPerturbationValue_antitone
  | exact _root_.dualProjectedSubgradientPerturbationValue_antitone (u := u) (w := w) (huw := huw)
  | solve | apply _root_.dualProjectedSubgradientPerturbationValue_antitone <;> assumption

#print axioms recovered_6

lemma recovered_7
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt) :
    is_convex_function (dualProjectedSubgradientPerturbationValue X f g) := by
  first
  | exact _root_.dualProjectedSubgradientPerturbationValue_isConvex
  | exact _root_.dualProjectedSubgradientPerturbationValue_isConvex (h_problem := h_problem)
  | solve | apply _root_.dualProjectedSubgradientPerturbationValue_isConvex <;> assumption

#print axioms recovered_7

lemma recovered_8
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt) :
    dualProjectedSubgradientPerturbationValue X f g 0 = (fOpt : EReal) := by
  first
  | exact _root_.dualProjectedSubgradientPerturbationValue_zero_eq_fOpt
  | exact _root_.dualProjectedSubgradientPerturbationValue_zero_eq_fOpt (h_problem := h_problem)
  | solve | apply _root_.dualProjectedSubgradientPerturbationValue_zero_eq_fOpt <;> assumption

#print axioms recovered_8

lemma recovered_9
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt) :
    (0 : Λ) ∈
      intrinsicInterior ℝ
        (effective_domain (dualProjectedSubgradientPerturbationValue X f g)) := by
  first
  | exact _root_.zero_mem_intrinsicInterior_effectiveDomain
  | exact _root_.zero_mem_intrinsicInterior_effectiveDomain (h_problem := h_problem)
  | solve | apply _root_.zero_mem_intrinsicInterior_effectiveDomain <;> assumption

#print axioms recovered_9

lemma recovered_10
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    {phi : Module.Dual ℝ Λ}
    (hphi :
      phi ∈ subdifferential (dualProjectedSubgradientPerturbationValue X f g) (0 : Λ)) :
    dualProjectedSubgradientMultiplierOfFunctional phi ∈ dual_problem_feasible_set m := by
  first
  | exact _root_.dualMultiplier_mem_feasible_of_mem_subdifferential_zero
  | exact _root_.dualMultiplier_mem_feasible_of_mem_subdifferential_zero (h_problem := h_problem) (phi := phi) (hphi := hphi)
  | solve | apply _root_.dualMultiplier_mem_feasible_of_mem_subdifferential_zero <;> assumption

#print axioms recovered_10

lemma recovered_11
    {lam : Λ}
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    (hlam : lam ∈ dual_problem_feasible_set m) :
    q lam ≤ (fOpt : EReal) := by
  first
  | exact _root_.lagrangianDualObjective_le_primalOptimalValue_of_dualProblemFeasible
  | exact _root_.lagrangianDualObjective_le_primalOptimalValue_of_dualProblemFeasible (lam := lam) (h_problem := h_problem) (hlam := hlam)
  | solve | apply _root_.lagrangianDualObjective_le_primalOptimalValue_of_dualProblemFeasible <;> assumption

#print axioms recovered_11

lemma recovered_12
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    {phi : Module.Dual ℝ Λ}
    (hphi :
      phi ∈ subdifferential (dualProjectedSubgradientPerturbationValue X f g) (0 : Λ)) :
    ∀ x : E,
      x ∈ X →
        (fOpt : EReal) ≤
          lagrangian f (dual_constraint_vector g)
            (dualProjectedSubgradientMultiplierOfFunctional phi) x := by
  first
  | exact _root_.primalOptimalValue_le_lagrangian_of_mem_subdifferential_zero
  | exact _root_.primalOptimalValue_le_lagrangian_of_mem_subdifferential_zero (h_problem := h_problem) (phi := phi) (hphi := hphi)
  | solve | apply _root_.primalOptimalValue_le_lagrangian_of_mem_subdifferential_zero <;> assumption

#print axioms recovered_12

lemma recovered_13
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt) :
    ∃ lamStar : Λ,
      lamStar ∈ dual_problem_feasible_set m ∧
        IsMaxOn q (dual_problem_feasible_set m) lamStar ∧
        q lamStar = (fOpt : EReal) := by
  first
  | exact _root_.existsDualOptimalMultiplier_eq_fOpt
  | exact _root_.existsDualOptimalMultiplier_eq_fOpt (h_problem := h_problem)
  | solve | apply _root_.existsDualOptimalMultiplier_eq_fOpt <;> assumption

#print axioms recovered_13

theorem recovered_14
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    {qOpt : EReal}
    (hdual_value : IsLUB (q '' dual_problem_feasible_set m) qOpt) :
    qOpt = (fOpt : EReal) := by
  first
  | exact _root_.dual_projected_subgradient_problem_strong_duality
  | exact _root_.dual_projected_subgradient_problem_strong_duality (h_problem := h_problem) (qOpt := qOpt) (hdual_value := hdual_value)
  | solve | apply _root_.dual_projected_subgradient_problem_strong_duality <;> assumption

#print axioms recovered_14

theorem recovered_15
    (h_problem : IsDualProjectedSubgradientProblem X XStar f g fOpt)
    {qOpt : EReal}
    (hdual_value : IsLUB (q '' dual_problem_feasible_set m) qOpt) :
    ∃ lamStar : Λ,
      lamStar ∈ dual_problem_feasible_set m ∧
        IsMaxOn q (dual_problem_feasible_set m) lamStar ∧
        q lamStar = qOpt := by
  first
  | exact _root_.dual_projected_subgradient_problem_dual_attainment
  | exact _root_.dual_projected_subgradient_problem_dual_attainment (h_problem := h_problem) (qOpt := qOpt) (hdual_value := hdual_value)
  | solve | apply _root_.dual_projected_subgradient_problem_dual_attainment <;> assumption

#print axioms recovered_15
end


end


end Recovery_F_f560b9e810cff4972f2df253
