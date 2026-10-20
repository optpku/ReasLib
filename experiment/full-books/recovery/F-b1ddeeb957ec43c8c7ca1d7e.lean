import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_7
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_4
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_3
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_7
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Definition_15_1
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Definition_15_2
import FirstOrderMethodsOptimization_Beck_2017.Chap15.Definition_15_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b1ddeeb957ec43c8c7ca1d7e

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name













                                                                               

noncomputable section

universe u v w

open scoped Pointwise

section

variable {X : Type u} {Z : Type v} {Y : Type w}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {h₁ : X → EReal} {h₂ : Z → EReal}
variable {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c : Y}
variable {ρ : PosReal} {G : X →ₗ[ℝ] X} {Q : Z →ₗ[ℝ] Z}

                                                                                            
                                                                                                 
                                                                                              
                                                 
                                                                                           
                                
                                                                          

                                                                                                
                                                                                             
                                                                                                
                                                                                  

variable (h₁_proper : IsProperExtendedRealFunction h₁)
variable (h₂_proper : IsProperExtendedRealFunction h₂)
variable (h₁_convex : is_convex_function h₁)
variable (h₂_convex : is_convex_function h₂)
variable (hqual :
  ∃ xHat ∈ intrinsicInterior ℝ (effective_domain h₁),
    ∃ zHat ∈ intrinsicInterior ℝ (effective_domain h₂),
      A xHat + B zHat = c)

                                                                                                
                     

private theorem recovered_0
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) (η : Module.Dual ℝ E) :
    sInf (Set.range fun x : E ↦ f x - (η x : EReal)) = -conjugate_function f η := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.ereal_sInf_range_sub_pairing_eq_neg_conjugate")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.ereal_sInf_range_sub_pairing_eq_neg_conjugate") (E := E) (f := f) (η := η)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.ereal_sInf_range_sub_pairing_eq_neg_conjugate") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.ereal_sInf_range_sub_pairing_eq_neg_conjugate") <;> assumption

#print axioms recovered_0

private theorem recovered_1
    {V : Type*} {P : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (s : AffineSubspace ℝ P) {x : P} (hx : x ∈ (s : Set P)) :
    x ∈ intrinsicInterior ℝ (s : Set P) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.mem_intrinsicInterior_affineSubspace")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.mem_intrinsicInterior_affineSubspace") (V := V) (P := P) (s := s) (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.mem_intrinsicInterior_affineSubspace") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.mem_intrinsicInterior_affineSubspace") <;> assumption

#print axioms recovered_1

private theorem recovered_2
    {S : Set X} {T : Set Z} {x : X} {z : Z}
    (hx : x ∈ intrinsicInterior ℝ S)
    (hz : z ∈ intrinsicInterior ℝ T) :
    (x, z) ∈ intrinsicInterior ℝ (S ×ˢ T) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.mem_intrinsicInterior_prod")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.mem_intrinsicInterior_prod") (S := S) (T := T) (x := x) (z := z) (hx := hx) (hz := hz)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.mem_intrinsicInterior_prod") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.mem_intrinsicInterior_prod") <;> assumption

#print axioms recovered_2

private theorem recovered_3
    (h₁_proper : IsProperExtendedRealFunction h₁)
    (h₂_proper : IsProperExtendedRealFunction h₂) :
    effective_domain (H[h₁, h₂]) = effective_domain h₁ ×ˢ effective_domain h₂ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.effective_domain_admm_objective")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.effective_domain_admm_objective") (h₁_proper := h₁_proper) (h₂_proper := h₂_proper)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.effective_domain_admm_objective") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.effective_domain_admm_objective") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (h₁_proper : IsProperExtendedRealFunction h₁)
    (h₂_proper : IsProperExtendedRealFunction h₂)
    (xz : X × Z) :
    H[h₁, h₂] xz ≠ ⊥ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_ne_bot")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_ne_bot") (h₁_proper := h₁_proper) (h₂_proper := h₂_proper) (xz := xz)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_ne_bot") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_ne_bot") <;> assumption

#print axioms recovered_4

private theorem recovered_5
    (h₁_proper : IsProperExtendedRealFunction h₁)
    (h₂_proper : IsProperExtendedRealFunction h₂) :
    IsProperExtendedRealFunction (H[h₁, h₂]) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_proper")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_proper") (h₁_proper := h₁_proper) (h₂_proper := h₂_proper)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_proper") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_proper") <;> assumption

#print axioms recovered_5

private theorem recovered_6
    (h₁_proper : IsProperExtendedRealFunction h₁)
    (h₂_proper : IsProperExtendedRealFunction h₂)
    (h₁_convex : is_convex_function h₁)
    (h₂_convex : is_convex_function h₂) :
    is_convex_function (H[h₁, h₂]) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_convex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_convex") (h₁_proper := h₁_proper) (h₂_proper := h₂_proper) (h₁_convex := h₁_convex) (h₂_convex := h₂_convex)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_convex") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_convex") <;> assumption

#print axioms recovered_6

private theorem recovered_7
    {E : Type*} {F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (x0 : E) (c : F) (hx0 : L x0 = c) :
    {x : E | L x = c} = ({x0} : Set E) + (LinearMap.ker L : Set E) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.linear_fiber_eq_singleton_add_ker")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.linear_fiber_eq_singleton_add_ker") (E := E) (F := F) (L := L) (x0 := x0) (c := c) (hx0 := hx0)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.linear_fiber_eq_singleton_add_ker") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.linear_fiber_eq_singleton_add_ker") <;> assumption

#print axioms recovered_7

private theorem recovered_8
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : Submodule ℝ E) :
    polar_cone (W : Set E) = W.dualAnnihilator := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.polar_cone_submodule_eq_dualAnnihilator")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.polar_cone_submodule_eq_dualAnnihilator") (E := E) (W := W)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.polar_cone_submodule_eq_dualAnnihilator") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.polar_cone_submodule_eq_dualAnnihilator") <;> assumption

#print axioms recovered_8

private theorem recovered_9
    {E : Type*} {F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) :
    Set.range L.dualMap = (LinearMap.range L.dualMap : Set (Module.Dual ℝ E)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.set_range_dualMap_eq_linearMap_range")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.set_range_dualMap_eq_linearMap_range") (E := E) (F := F) (L := L)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.set_range_dualMap_eq_linearMap_range") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.set_range_dualMap_eq_linearMap_range") <;> assumption

#print axioms recovered_9

private theorem recovered_10
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x0 : E) (ξ : Module.Dual ℝ E) :
    support_function ({x0} : Set E) ξ = (ξ x0 : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_singleton")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_singleton") (E := E) (x0 := x0) (ξ := ξ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_singleton") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_singleton") <;> assumption

#print axioms recovered_10

private theorem recovered_11
    {E : Type*} {F : Type*}
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]
    (L : E →ₗ[ℝ] F) (x0 : E) (c : F) (hx0 : L x0 = c) (ξ : Module.Dual ℝ E) :
    support_function ({x : E | L x = c}) ξ =
      (ξ x0 : EReal) + extendedIndicator (Set.range L.dualMap) ξ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_linear_fiber_eq_eval_add_indicator_dual_range")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_linear_fiber_eq_eval_add_indicator_dual_range") (E := E) (F := F) (L := L) (x0 := x0) (c := c) (hx0 := hx0) (ξ := ξ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_linear_fiber_eq_eval_add_indicator_dual_range") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_linear_fiber_eq_eval_add_indicator_dual_range") <;> assumption

#print axioms recovered_11

private theorem recovered_12
    {xz0 : X × Z} (hxz0 : xz0 ∈ admm_feasible_set A B c) :
    admm_feasible_set A B c =
      ((AffineSubspace.mk' xz0 (A.coprod B).ker : AffineSubspace ℝ (X × Z)) : Set (X × Z)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_feasible_set_eq_affineSubspace_of_mem")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_feasible_set_eq_affineSubspace_of_mem") (xz0 := xz0) (hxz0 := hxz0)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_feasible_set_eq_affineSubspace_of_mem") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_feasible_set_eq_affineSubspace_of_mem") <;> assumption

#print axioms recovered_12

private theorem recovered_13 :
    Convex ℝ (admm_feasible_set A B c) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_feasible_set_convex")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_feasible_set_convex") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_feasible_set_convex") <;> assumption

#print axioms recovered_13

private theorem recovered_14
    {xz : X × Z} (hxz : xz ∈ admm_feasible_set A B c) :
    xz ∈ intrinsicInterior ℝ (admm_feasible_set A B c) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.mem_intrinsicInterior_admm_feasible_set")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.mem_intrinsicInterior_admm_feasible_set") (xz := xz) (hxz := hxz)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.mem_intrinsicInterior_admm_feasible_set") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.mem_intrinsicInterior_admm_feasible_set") <;> assumption

#print axioms recovered_14

private theorem recovered_15
    (h₁_proper : IsProperExtendedRealFunction h₁)
    (h₂_proper : IsProperExtendedRealFunction h₂) :
    H_opt[h₁, h₂; A, B, c] =
      sInf (Set.range (composite_model_objective (H[h₁, h₂])
        (extendedIndicator (admm_feasible_set A B c)))) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_problem_value_eq_fenchel_primal_infimum")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_problem_value_eq_fenchel_primal_infimum") (h₁_proper := h₁_proper) (h₂_proper := h₂_proper)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_problem_value_eq_fenchel_primal_infimum") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_problem_value_eq_fenchel_primal_infimum") <;> assumption

#print axioms recovered_15

private theorem recovered_16
    (h₁_proper : IsProperExtendedRealFunction h₁)
    (h₂_proper : IsProperExtendedRealFunction h₂)
    (hqual :
      ∃ xHat ∈ intrinsicInterior ℝ (effective_domain h₁),
        ∃ zHat ∈ intrinsicInterior ℝ (effective_domain h₂),
          A xHat + B zHat = c) :
    (intrinsicInterior ℝ (effective_domain (H[h₁, h₂])) ∩
      intrinsicInterior ℝ (admm_feasible_set A B c)).Nonempty := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_fenchel_qualification")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_fenchel_qualification") (h₁_proper := h₁_proper) (h₂_proper := h₂_proper) (hqual := hqual)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_fenchel_qualification") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_fenchel_qualification") <;> assumption

#print axioms recovered_16

private theorem recovered_17
    (hqual :
      ∃ xHat ∈ intrinsicInterior ℝ (effective_domain h₁),
        ∃ zHat ∈ intrinsicInterior ℝ (effective_domain h₂),
          A xHat + B zHat = c)
    (y : Module.Dual ℝ Y) :
    support_function (admm_feasible_set A B c) ((A.coprod B).dualMap y) = (y c : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_admm_feasible_set_on_range")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_admm_feasible_set_on_range") (hqual := hqual) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_admm_feasible_set_on_range") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_admm_feasible_set_on_range") <;> assumption

#print axioms recovered_17

private theorem recovered_18
    (hqual :
      ∃ xHat ∈ intrinsicInterior ℝ (effective_domain h₁),
        ∃ zHat ∈ intrinsicInterior ℝ (effective_domain h₂),
          A xHat + B zHat = c)
    (ξ : Module.Dual ℝ (X × Z))
    (hξ : ξ ∉ Set.range (A.coprod B).dualMap) :
    support_function (admm_feasible_set A B c) (-ξ) = ⊤ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_admm_feasible_set_eq_top_of_not_mem_dual_range")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_admm_feasible_set_eq_top_of_not_mem_dual_range") (hqual := hqual) (ξ := ξ) (hξ := hξ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_admm_feasible_set_eq_top_of_not_mem_dual_range") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.support_function_admm_feasible_set_eq_top_of_not_mem_dual_range") <;> assumption

#print axioms recovered_18

private theorem recovered_19
    (y : Module.Dual ℝ Y) (xz : X × Z) :
    H[h₁, h₂] xz - (((A.coprod B).dualMap (-y)) xz : EReal) =
      admm_lagrangian h₁ h₂ A B c xz.1 xz.2 y + (y c : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_sub_coprodDual_neg_eq_lagrangian_add_eval")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_sub_coprodDual_neg_eq_lagrangian_add_eval") (y := y) (xz := xz)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_sub_coprodDual_neg_eq_lagrangian_add_eval") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_objective_sub_coprodDual_neg_eq_lagrangian_add_eval") <;> assumption

#print axioms recovered_19

private theorem recovered_20
    {α : Type*} (φ : α → EReal) (r : ℝ) :
    sInf (Set.range fun a : α ↦ φ a + (r : EReal)) = sInf (Set.range φ) + (r : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.ereal_sInf_range_add_finite")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.ereal_sInf_range_add_finite") (α := α) (φ := φ) (r := r)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.ereal_sInf_range_add_finite") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.ereal_sInf_range_add_finite") <;> assumption

#print axioms recovered_20

private theorem recovered_21
    (h₁_proper : IsProperExtendedRealFunction h₁)
    (h₂_proper : IsProperExtendedRealFunction h₂)
    (y : Module.Dual ℝ Y) :
    -conjugate_function (H[h₁, h₂]) ((A.coprod B).dualMap (-y)) =
      admm_dual_objective h₁ h₂ A B c y + (y c : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.neg_conjugate_admm_objective_coprodDual_neg_eq_dual_objective_add_eval")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.neg_conjugate_admm_objective_coprodDual_neg_eq_dual_objective_add_eval") (h₁_proper := h₁_proper) (h₂_proper := h₂_proper) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.neg_conjugate_admm_objective_coprodDual_neg_eq_dual_objective_add_eval") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.neg_conjugate_admm_objective_coprodDual_neg_eq_dual_objective_add_eval") <;> assumption

#print axioms recovered_21

private theorem recovered_22
    (h₁_proper : IsProperExtendedRealFunction h₁)
    (h₂_proper : IsProperExtendedRealFunction h₂)
    (hqual :
      ∃ xHat ∈ intrinsicInterior ℝ (effective_domain h₁),
        ∃ zHat ∈ intrinsicInterior ℝ (effective_domain h₂),
          A xHat + B zHat = c)
    (y : Module.Dual ℝ Y) :
    fenchel_dual_objective (H[h₁, h₂]) (extendedIndicator (admm_feasible_set A B c))
      ((A.coprod B).dualMap (-y)) =
        admm_dual_objective h₁ h₂ A B c y := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_dual_objective_on_admm_constraint_dual_range")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_dual_objective_on_admm_constraint_dual_range") (h₁_proper := h₁_proper) (h₂_proper := h₂_proper) (hqual := hqual) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_dual_objective_on_admm_constraint_dual_range") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_dual_objective_on_admm_constraint_dual_range") <;> assumption

#print axioms recovered_22

private theorem recovered_23
    (hqual :
      ∃ xHat ∈ intrinsicInterior ℝ (effective_domain h₁),
        ∃ zHat ∈ intrinsicInterior ℝ (effective_domain h₂),
          A xHat + B zHat = c)
    (ξ : Module.Dual ℝ (X × Z))
    (hξ : ξ ∉ Set.range (A.coprod B).dualMap) :
    fenchel_dual_objective (H[h₁, h₂]) (extendedIndicator (admm_feasible_set A B c)) ξ = ⊥ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_dual_objective_eq_bot_of_not_mem_admm_constraint_dual_range")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_dual_objective_eq_bot_of_not_mem_admm_constraint_dual_range") (hqual := hqual) (ξ := ξ) (hξ := hξ)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_dual_objective_eq_bot_of_not_mem_admm_constraint_dual_range") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_dual_objective_eq_bot_of_not_mem_admm_constraint_dual_range") <;> assumption

#print axioms recovered_23

private theorem recovered_24
    (h₁_proper : IsProperExtendedRealFunction h₁)
    (h₂_proper : IsProperExtendedRealFunction h₂)
    (hqual :
      ∃ xHat ∈ intrinsicInterior ℝ (effective_domain h₁),
        ∃ zHat ∈ intrinsicInterior ℝ (effective_domain h₂),
          A xHat + B zHat = c) :
    fenchel_dual_problem_value (H[h₁, h₂]) (extendedIndicator (admm_feasible_set A B c)) =
      admm_dual_problem_value h₁ h₂ A B c := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_dual_problem_value_eq_admm_dual_problem_value")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_dual_problem_value_eq_admm_dual_problem_value") (h₁_proper := h₁_proper) (h₂_proper := h₂_proper) (hqual := hqual)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_dual_problem_value_eq_admm_dual_problem_value") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_dual_problem_value_eq_admm_dual_problem_value") <;> assumption

#print axioms recovered_24

private theorem recovered_25
    (hqual :
      ∃ xHat ∈ intrinsicInterior ℝ (effective_domain h₁),
        ∃ zHat ∈ intrinsicInterior ℝ (effective_domain h₂),
          A xHat + B zHat = c) :
    IsProperExtendedRealFunction (extendedIndicator (admm_feasible_set A B c)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_feasible_set_indicator_proper")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_feasible_set_indicator_proper") (hqual := hqual)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_feasible_set_indicator_proper") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_feasible_set_indicator_proper") <;> assumption

#print axioms recovered_25

private theorem recovered_26 :
    is_convex_function (extendedIndicator (admm_feasible_set A B c)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_feasible_set_indicator_convex")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_feasible_set_indicator_convex") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.admm_feasible_set_indicator_convex") <;> assumption

#print axioms recovered_26
include h₁_proper h₂_proper h₁_convex h₂_convex hqual

omit h₁_proper h₂_proper h₁_convex h₂_convex in
                                                                                                  
                                                                                                
             

private theorem recovered_27
    (ξ : Module.Dual ℝ (X × Z))
    (hgreat :
      IsGreatest
        (Set.range
          (fenchel_dual_objective (H[h₁, h₂]) (extendedIndicator (admm_feasible_set A B c))))
        (fenchel_dual_objective (H[h₁, h₂]) (extendedIndicator (admm_feasible_set A B c)) ξ))
    (hfiniteF :
      ∃ r : ℝ,
        fenchel_dual_problem_value (H[h₁, h₂]) (extendedIndicator (admm_feasible_set A B c)) =
          (r : EReal)) :
    ξ ∈ Set.range (A.coprod B).dualMap := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_maximizer_mem_admm_constraint_dual_range")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_maximizer_mem_admm_constraint_dual_range") (ξ := ξ) (hgreat := hgreat) (hfiniteF := hfiniteF)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_maximizer_mem_admm_constraint_dual_range") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap15.Theorem_15_1.0.fenchel_maximizer_mem_admm_constraint_dual_range") <;> assumption

#print axioms recovered_27
omit h₁_proper h₂_proper h₁_convex h₂_convex hqual

                                                                                                 
                                                                  

theorem recovered_28
    (hAssump : IsADPMMProblem ρ h₁ h₂ A B G Q c) :
    H_opt[h₁, h₂; A, B, c] = admm_dual_problem_value h₁ h₂ A B c := by
  first
  | exact _root_.admm_problem_value_eq_admm_dual_problem_value
  | exact _root_.admm_problem_value_eq_admm_dual_problem_value (hAssump := hAssump)
  | solve | apply _root_.admm_problem_value_eq_admm_dual_problem_value <;> assumption
  | solve | symm; apply _root_.admm_problem_value_eq_admm_dual_problem_value <;> assumption

#print axioms recovered_28

theorem recovered_29
    (hAssump : IsADPMMProblem ρ h₁ h₂ A B G Q c) :
    ∃ y : Module.Dual ℝ Y,
      IsGreatest (Set.range (admm_dual_objective h₁ h₂ A B c))
        (admm_dual_objective h₁ h₂ A B c y) := by
  first
  | exact _root_.exists_isGreatest_admm_dual_objective
  | exact _root_.exists_isGreatest_admm_dual_objective (hAssump := hAssump)
  | solve | apply _root_.exists_isGreatest_admm_dual_objective <;> assumption
  | solve | symm; apply _root_.exists_isGreatest_admm_dual_objective <;> assumption

#print axioms recovered_29
omit h₁_proper h₂_proper h₁_convex h₂_convex hqual

end


end


end Recovery_F_b1ddeeb957ec43c8c7ca1d7e
