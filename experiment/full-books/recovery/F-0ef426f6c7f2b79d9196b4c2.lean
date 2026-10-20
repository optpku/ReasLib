import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_3
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import ReasLib.Analysis.Convex.Conjugate
import ReasLib.Data.EReal.Supremum
import ReasLib.LinearAlgebra.Matrix.Dual
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0ef426f6c7f2b79d9196b4c2




                                                                               

open Matrix
open scoped BigOperators

universe u

section

variable {p : ℕ}
variable {E : Fin p → Type u}
variable [∀ i, AddCommGroup (E i)]
variable [∀ i, Module ℝ (E i)]

                                                                                         
                                                                                             
                       

                                                                                             
                       

lemma recovered_0 {κ : Type*} (s : Finset κ) (φ : κ → EReal)
    (hφ : ∀ i ∈ s, φ i ≠ ⊥) :
    s.sum φ ≠ ⊥ := by
  first
  | exact _root_.finset_ereal_sum_ne_bot
  | exact _root_.finset_ereal_sum_ne_bot (κ := κ) (s := s) (φ := φ) (hφ := hφ)
  | solve | apply _root_.finset_ereal_sum_ne_bot <;> assumption
  | solve | symm; apply _root_.finset_ereal_sum_ne_bot <;> assumption

#print axioms recovered_0

private lemma recovered_1 {α β : Type*} (u : α → EReal) (v : β → EReal) :
    (⨆ a, u a) + ⨆ b, v b = ⨆ p : α × β, u p.1 + v p.2 := by
  first
  | exact _root_.EReal.iSup_add_eq_iSup_prod
  | exact _root_.EReal.iSup_add_eq_iSup_prod (α := α) (β := β) (u := u) (v := v)
  | solve | apply _root_.EReal.iSup_add_eq_iSup_prod <;> assumption
  | solve | symm; apply _root_.EReal.iSup_add_eq_iSup_prod <;> assumption

#print axioms recovered_1

lemma recovered_2
    {n : ℕ} {E : Fin (n + 1) → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (f : ∀ i, E i → EReal) (h_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (y : ∀ i, Module.Dual ℝ (E i)) (x : ∀ i, E i) :
    (((LinearMap.lsum ℝ E ℝ y) x : ℝ) : EReal) - ∑ i, f i (x i) =
      ((y 0 (x 0) : EReal) - f 0 (x 0)) +
        ((((LinearMap.lsum ℝ (fun i : Fin n ↦ E i.succ) ℝ (fun i ↦ y i.succ))
            (fun i ↦ x i.succ) : ℝ) : EReal) -
          ∑ i : Fin n, f i.succ (x i.succ)) := by
  first
  | exact _root_.fin_succ_affine_term_eq_head_add_tail
  | exact _root_.fin_succ_affine_term_eq_head_add_tail (n := n) (E := E) (f := f) (h_proper := h_proper) (y := y) (x := x)
  | solve | apply _root_.fin_succ_affine_term_eq_head_add_tail <;> assumption
  | solve | symm; apply _root_.fin_succ_affine_term_eq_head_add_tail <;> assumption

#print axioms recovered_2

lemma recovered_3
    {n : ℕ} {E : Fin (n + 1) → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (f : ∀ i, E i → EReal) (h_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (y : ∀ i, Module.Dual ℝ (E i)) :
    conjugate_function (fun x : ∀ i, E i ↦ ∑ i, f i (x i)) (LinearMap.lsum ℝ E ℝ y) =
      conjugate_function (f 0) (y 0) +
        conjugate_function
          (fun x : ∀ i : Fin n, E i.succ ↦ ∑ i, f i.succ (x i))
          (LinearMap.lsum ℝ (fun i : Fin n ↦ E i.succ) ℝ (fun i ↦ y i.succ)) := by
  first
  | exact _root_.conjugate_function_separable_sum_finSucc
  | exact _root_.conjugate_function_separable_sum_finSucc (n := n) (E := E) (f := f) (h_proper := h_proper) (y := y)
  | solve | apply _root_.conjugate_function_separable_sum_finSucc <;> assumption
  | solve | symm; apply _root_.conjugate_function_separable_sum_finSucc <;> assumption

#print axioms recovered_3

theorem recovered_4
    (f : ∀ i, E i → EReal) (h_proper : ∀ i, IsProperExtendedRealFunction (f i))
    (y : ∀ i, Module.Dual ℝ (E i)) :
    conjugate_function (fun x : ∀ i, E i ↦ ∑ i, f i (x i)) (LinearMap.lsum ℝ E ℝ y) =
      ∑ i, conjugate_function (f i) (y i) := by
  first
  | exact _root_.conjugate_function_separable_sum_eq_sum_conjugate_function
  | exact _root_.conjugate_function_separable_sum_eq_sum_conjugate_function (f := f) (h_proper := h_proper) (y := y)
  | solve | apply _root_.conjugate_function_separable_sum_eq_sum_conjugate_function <;> assumption
  | solve | symm; apply _root_.conjugate_function_separable_sum_eq_sum_conjugate_function <;> assumption

#print axioms recovered_4
section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

                                                                                               
                                                                                                 
                                

theorem recovered_5 (y : ι → ℝ) :
    LinearMap.lsum ℝ (fun _ : ι ↦ ℝ) ℝ
        (fun i ↦ LinearMap.toSpanSingleton ℝ ℝ (y i)) =
      dotProductEquiv ℝ ι y := by
  first
  | exact _root_.lsum_toSpanSingleton_eq_dotProductEquiv
  | exact _root_.lsum_toSpanSingleton_eq_dotProductEquiv (y := y)
  | solve | apply _root_.lsum_toSpanSingleton_eq_dotProductEquiv <;> assumption
  | solve | symm; apply _root_.lsum_toSpanSingleton_eq_dotProductEquiv <;> assumption

#print axioms recovered_5
end

end



end Recovery_F_0ef426f6c7f2b79d9196b4c2
