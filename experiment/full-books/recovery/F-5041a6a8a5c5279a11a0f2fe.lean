import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5041a6a8a5c5279a11a0f2fe

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name







                                                                               

universe u

open Metric

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

recall effective_domain
recall subdifferentialAt
recall conjugate_function
recall conjugate_function_apply

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                         
                                                                              
                                                                                              
                                                                                                  
                                                                                                    
                                                                                                
                                                                                                  
                                                                       

                                                                                                 
                                                                                         
                                                                                                
                                                                                           
                                                                                                
                                                               
                                                                                               
                           

private lemma recovered_0
    {f : E → ℝ} {x : E} {g : StrongDual ℝ E} (hg : g ∈ subdifferentialAt f x) :
    g ∈ effective_domain
      (fun y : StrongDual ℝ E ↦ conjugate_function (fun z ↦ (f z : EReal)) y) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.mem_effectiveDomain_conjugate_of_mem_subdifferentialAt")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.mem_effectiveDomain_conjugate_of_mem_subdifferentialAt") (f := f) (x := x) (g := g) (hg := hg)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.mem_effectiveDomain_conjugate_of_mem_subdifferentialAt") <;> assumption

#print axioms recovered_0

private lemma recovered_1
    {L : NNReal} {y : StrongDual ℝ E} (hy : (L : ℝ) < ‖y‖) :
    ∃ x : E, 0 < y x - (L : ℝ) * ‖x‖ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.exists_eval_sub_lipschitz_mul_norm_pos_of_lt_norm")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.exists_eval_sub_lipschitz_mul_norm_pos_of_lt_norm") (L := L) (y := y) (hy := hy)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.exists_eval_sub_lipschitz_mul_norm_pos_of_lt_norm") <;> assumption

#print axioms recovered_1

private lemma recovered_2
    {f : E → ℝ} {L : NNReal} (hLip : LipschitzWith L f)
    (y : StrongDual ℝ E) (x : E) (n : ℕ) :
    (((((n : ℝ) * (y x - (L : ℝ) * ‖x‖) - f 0) : ℝ) : EReal))
      ≤ (y ((n : ℝ) • x) : EReal) - (f ((n : ℝ) • x) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.lipschitzConjugateIntegrand_natSmul_lower")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.lipschitzConjugateIntegrand_natSmul_lower") (f := f) (L := L) (hLip := hLip) (y := y) (x := x) (n := n)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.lipschitzConjugateIntegrand_natSmul_lower") <;> assumption

#print axioms recovered_2

private lemma recovered_3
    {f : E → ℝ} {L : NNReal} {y : StrongDual ℝ E}
    (hLip : LipschitzWith L f) (hy : (L : ℝ) < ‖y‖) :
    conjugate_function (fun x ↦ (f x : EReal)) y = ⊤ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.conjugate_function_eq_top_of_lipschitzWith_lt_norm")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.conjugate_function_eq_top_of_lipschitzWith_lt_norm") (f := f) (L := L) (y := y) (hLip := hLip) (hy := hy)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.conjugate_function_eq_top_of_lipschitzWith_lt_norm") <;> assumption

#print axioms recovered_3

private theorem recovered_4
    (f : E → ℝ) (hf : ConvexOn ℝ Set.univ f) (L : NNReal) :
    LipschitzWith L f ↔ ∀ x : E, ∀ g ∈ subdifferentialAt f x, ‖g‖ ≤ L := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.lipschitzWith_iff_subdifferentialAt_norm_le_core")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.lipschitzWith_iff_subdifferentialAt_norm_le_core") (f := f) (hf := hf) (L := L)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.lipschitzWith_iff_subdifferentialAt_norm_le_core") <;> assumption

#print axioms recovered_4

private theorem recovered_5
    (f : E → ℝ) (hf : ConvexOn ℝ Set.univ f) (L : NNReal) :
    LipschitzWith L f ↔
      effective_domain
          (fun y : StrongDual ℝ E ↦ conjugate_function (fun x ↦ (f x : EReal)) y) ⊆
        closedBall (0 : StrongDual ℝ E) L := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.lipschitzWith_iff_conjugate_domain_subset_closedBall_core")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.lipschitzWith_iff_conjugate_domain_subset_closedBall_core") (f := f) (hf := hf) (L := L)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_13.0.lipschitzWith_iff_conjugate_domain_subset_closedBall_core") <;> assumption

#print axioms recovered_5

theorem recovered_6
    (f : E → ℝ) (hf : ConvexOn ℝ Set.univ f) (L : NNReal) :
    List.TFAE
      [LipschitzWith L f,
        ∀ x : E, ∀ g ∈ subdifferentialAt f x, ‖g‖ ≤ L,
        effective_domain (fun y : StrongDual ℝ E ↦ conjugate_function (fun x ↦ (f x : EReal)) y) ⊆
          closedBall (0 : StrongDual ℝ E) L] := by
  first
  | exact _root_.convex_lipschitz_tfae
  | exact _root_.convex_lipschitz_tfae (f := f) (hf := hf) (L := L)
  | solve | apply _root_.convex_lipschitz_tfae <;> assumption

#print axioms recovered_6

theorem recovered_7
    (f : E → ℝ) (hf : ConvexOn ℝ Set.univ f) (L : NNReal) :
    LipschitzWith L f ↔ ∀ x : E, ∀ g ∈ subdifferentialAt f x, ‖g‖ ≤ L := by
  first
  | exact _root_.lipschitzWith_iff_subdifferentialAt_norm_le_of_convexOn_univ
  | exact _root_.lipschitzWith_iff_subdifferentialAt_norm_le_of_convexOn_univ (f := f) (hf := hf) (L := L)
  | solve | apply _root_.lipschitzWith_iff_subdifferentialAt_norm_le_of_convexOn_univ <;> assumption

#print axioms recovered_7

theorem recovered_8
    (f : E → ℝ) (hf : ConvexOn ℝ Set.univ f) (L : NNReal) :
    LipschitzWith L f ↔
      effective_domain
          (fun y : StrongDual ℝ E ↦ conjugate_function (fun x ↦ (f x : EReal)) y) ⊆
        closedBall (0 : StrongDual ℝ E) L := by
  first
  | exact _root_.lipschitzWith_iff_conjugate_domain_subset_closedBall_of_convexOn_univ
  | exact _root_.lipschitzWith_iff_conjugate_domain_subset_closedBall_of_convexOn_univ (f := f) (hf := hf) (L := L)
  | solve | apply _root_.lipschitzWith_iff_conjugate_domain_subset_closedBall_of_convexOn_univ <;> assumption

#print axioms recovered_8
end


end


end Recovery_F_5041a6a8a5c5279a11a0f2fe
