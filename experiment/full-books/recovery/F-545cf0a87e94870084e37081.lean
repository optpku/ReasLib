import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_3_Helpers
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_545cf0a87e94870084e37081



                                                                              
              
                                                                                 
                                                                                            
                                                                                                

theorem recovered_0 :
    ∀ {p : ℕ} {Ei : Fin p → Type u}
      [(i : Fin p) → PseudoMetricSpace (Ei i)]
      [ProperSpace ((i : Fin p) → Ei i)]
      (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i),
      LowerSemicontinuous F →
        ContinuousOn F (effective_domain F) →
          (∀ (α : ℝ), Bornology.IsBounded {x | F x ≤ ↑α}) →
            is_alternating_minimization_trajectory F x →
              ∀ {xBar : (j : Fin p) → Ei j} (i : Fin p) {ψ : ℕ → ℕ},
                Filter.Tendsto
                    (fun m ↦ alternating_minimization_prefix_state x (ψ m) ↑i)
                    Filter.atTop
                    (nhds xBar) →
                  (∀ ⦃zi : Ei i⦄,
                      Function.update xBar i zi ∈ effective_domain F →
                        F (Function.update xBar i zi) < ↑(F (x 0)).toReal →
                          ∀ s ∈ nhds zi,
                            {xBase |
                                ∃ zi' ∈ s,
                                  Function.update xBase i zi' ∈ effective_domain F ∧
                                    F (Function.update xBase i zi') <
                                      ↑(F (x 0)).toReal} ∈
                              nhds xBar) →
                    ∃ φ,
                      ∃ (_ : StrictMono φ),
                        ∃ ziLimit ∈ alternating_minimization_argmin F xBar i,
                          Filter.Tendsto (fun m ↦ x (ψ (φ m) + 1) i) Filter.atTop
                            (nhds ziLimit) ∧
                            ∀ m : ℕ,
                              Function.update
                                  (alternating_minimization_prefix_state x (ψ (φ m)) ↑i)
                                  i
                                  (x (ψ (φ m) + 1) i) ∈
                                effective_domain F := by
  first
  | exact _root_.alternatingMinimizationRecoverLimitArgminAlongPrefixState
  | solve | apply _root_.alternatingMinimizationRecoverLimitArgminAlongPrefixState <;> assumption

#print axioms recovered_0

theorem recovered_1.{u} :
    ∀ {p : ℕ} {Ei : Fin p → Type u}
      [(i : Fin p) → PseudoMetricSpace (Ei i)]
      [ProperSpace ((i : Fin p) → Ei i)]
      (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i),
      LowerSemicontinuous F →
        ContinuousOn F (effective_domain F) →
          is_alternating_minimization_trajectory F x →
            ∀ (xBar y : (j : Fin p) → Ei j) (i : Fin p) {ψ : ℕ → ℕ},
              xBar ∈ effective_domain F →
                Inseparable y (Function.update xBar i (y i)) →
                  Filter.Tendsto
                      (fun m ↦ alternating_minimization_prefix_state x (ψ m) ↑i)
                      Filter.atTop
                      (nhds xBar) →
                    Filter.Tendsto
                        (fun m ↦ alternating_minimization_prefix_state x (ψ m) (↑i + 1))
                        Filter.atTop
                        (nhds y) →
                      Filter.Tendsto
                          (fun m ↦ F (alternating_minimization_prefix_state x (ψ m) (↑i + 1)))
                          Filter.atTop
                          (nhds (F xBar)) →
                        (∀ ⦃zi : Ei i⦄,
                            Function.update xBar i zi ∈ effective_domain F →
                              F (Function.update xBar i zi) < F xBar →
                                ∀ s ∈ nhds zi,
                                  {xBase |
                                      ∃ zi' ∈ s,
                                        Function.update xBase i zi' ∈ effective_domain F ∧
                                          F (Function.update xBase i zi') < F xBar} ∈
                                    nhds xBar) →
                          y i ∈ alternating_minimization_argmin F xBar i := by
  first
  | exact _root_.alternating_minimization_limit_block_argmin_of_strictRecovery
  | solve | apply _root_.alternating_minimization_limit_block_argmin_of_strictRecovery <;> assumption

#print axioms recovered_1

theorem recovered_2.{u} :
    ∀ {p : ℕ} {Ei : Fin p → Type u}
      [(i : Fin p) → PseudoMetricSpace (Ei i)]
      [ProperSpace ((i : Fin p) → Ei i)]
      (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i),
      LowerSemicontinuous F →
        ContinuousOn F (effective_domain F) →
          (∀ (α : ℝ), Bornology.IsBounded {x | F x ≤ ↑α}) →
            is_alternating_minimization_trajectory F x →
              ∀ (xBar y : (j : Fin p) → Ei j) (i : Fin p) {ψ : ℕ → ℕ},
                xBar ∈ effective_domain F →
                  Inseparable y (Function.update xBar i (y i)) →
                    Filter.Tendsto
                        (fun m ↦ alternating_minimization_prefix_state x (ψ m) ↑i)
                        Filter.atTop
                        (nhds xBar) →
                      Filter.Tendsto
                          (fun m ↦ alternating_minimization_prefix_state x (ψ m) (↑i + 1))
                          Filter.atTop
                          (nhds y) →
                        Filter.Tendsto
                            (fun m ↦
                              F (alternating_minimization_prefix_state x (ψ m) (↑i + 1)))
                            Filter.atTop
                            (nhds (F xBar)) →
                          (∀ ⦃zi : Ei i⦄,
                              Function.update xBar i zi ∈ effective_domain F →
                                F (Function.update xBar i zi) < F xBar →
                                  ∀ s ∈ nhds zi,
                                    {xBase |
                                        ∃ zi' ∈ s,
                                          Function.update xBase i zi' ∈ effective_domain F ∧
                                            F (Function.update xBase i zi') < F xBar} ∈
                                      nhds xBar) →
                            y i ∈ alternating_minimization_argmin F xBar i := by
  first
  | exact _root_.alternating_minimization_limit_block_argmin
  | solve | apply _root_.alternating_minimization_limit_block_argmin <;> assumption

#print axioms recovered_2



end Recovery_F_545cf0a87e94870084e37081
