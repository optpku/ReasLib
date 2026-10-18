import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_3_Helpers.Recovery
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_157946ecce72489696943307

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




private theorem recovered_0.{u} : ∀ {p : ℕ} {Ei : Fin p → Type u}
  [inst : (i : Fin p) → PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)]
  (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i),
  LowerSemicontinuous F →
    ContinuousOn F (effective_domain F) →
      (∀ (α : ℝ), Bornology.IsBounded {x | F x ≤ ↑α}) →
        is_alternating_minimization_trajectory F x →
          ∀ {xBar : (j : Fin p) → Ei j} (i : Fin p) {ψ : ℕ → ℕ},
            Filter.Tendsto (fun m => alternating_minimization_prefix_state x (ψ m) ↑i) Filter.atTop (nhds xBar) →
              (∀ ⦃zi : Ei i⦄,
                  Function.update xBar i zi ∈ effective_domain F →
                    F (Function.update xBar i zi) < ↑(F (x 0)).toReal →
                      ∀ s ∈ nhds zi,
                        {xBase |
                            ∃ zi' ∈ s,
                              Function.update xBase i zi' ∈ effective_domain F ∧
                                F (Function.update xBase i zi') < ↑(F (x 0)).toReal} ∈
                          nhds xBar) →
                ∃ φ,
                    ∃ (_ : StrictMono φ),
                    ∃ ziLimit ∈ alternating_minimization_argmin F xBar i,
                      Filter.Tendsto (fun m => x (ψ (φ m) + 1) i) Filter.atTop (nhds ziLimit) ∧
                        ∀ (m : ℕ),
                          Function.update
                              (alternating_minimization_prefix_state x (ψ (φ m)) ↑i)
                              i
                              (x (ψ (φ m) + 1) i) ∈
                            effective_domain F := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_3_Helpers.Recovery.0.alternatingMinimizationRecoverLimitArgminAlongPrefixState")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_3_Helpers.Recovery.0.alternatingMinimizationRecoverLimitArgminAlongPrefixState") <;> assumption

#print axioms recovered_0

private theorem recovered_1.{u} :
    ∀ {p : ℕ} {Ei : Fin p → Type u}
      [inst : (i : Fin p) → PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)]
      (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i),
      LowerSemicontinuous F →
        ContinuousOn F (effective_domain F) →
          is_alternating_minimization_trajectory F x →
            ∀ (xBar y : (j : Fin p) → Ei j) (i : Fin p) {ψ : ℕ → ℕ},
              xBar ∈ effective_domain F →
                Inseparable y (Function.update xBar i (y i)) →
                  Filter.Tendsto (fun m => alternating_minimization_prefix_state x (ψ m) ↑i)
                    Filter.atTop (nhds xBar) →
                    Filter.Tendsto (fun m => alternating_minimization_prefix_state x (ψ m) (↑i + 1))
                      Filter.atTop (nhds y) →
                      Filter.Tendsto
                          (fun m => F (alternating_minimization_prefix_state x (ψ m) (↑i + 1)))
                          Filter.atTop (nhds (F xBar)) →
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
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_3_Helpers.Recovery.0.alternating_minimization_limit_block_argmin_of_strictRecovery")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_3_Helpers.Recovery.0.alternating_minimization_limit_block_argmin_of_strictRecovery") <;> assumption

#print axioms recovered_1

private theorem recovered_2.{u} : ∀ {p : ℕ} {Ei : Fin p → Type u}
  [inst : (i : Fin p) → PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)]
  (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i),
  LowerSemicontinuous F →
    ContinuousOn F (effective_domain F) →
      (∀ (α : ℝ), Bornology.IsBounded {x | F x ≤ ↑α}) →
        is_alternating_minimization_trajectory F x →
          ∀ (xBar y : (j : Fin p) → Ei j) (i : Fin p) {ψ : ℕ → ℕ},
            xBar ∈ effective_domain F →
              Inseparable y (Function.update xBar i (y i)) →
                Filter.Tendsto (fun m => alternating_minimization_prefix_state x (ψ m) ↑i)
                  Filter.atTop (nhds xBar) →
                  Filter.Tendsto (fun m => alternating_minimization_prefix_state x (ψ m) (↑i + 1))
                    Filter.atTop (nhds y) →
                    Filter.Tendsto
                        (fun m => F (alternating_minimization_prefix_state x (ψ m) (↑i + 1)))
                        Filter.atTop (nhds (F xBar)) →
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
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_3_Helpers.Recovery.0.alternating_minimization_limit_block_argmin")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap14.Theorem_14_3_Helpers.Recovery.0.alternating_minimization_limit_block_argmin") <;> assumption

#print axioms recovered_2

theorem AlternatingMinimization.ClusterPoint.recovered_3.{u} :
    ∀ {p : ℕ} {Ei : Fin p → Type u} [inst : (i : Fin p) → PseudoMetricSpace (Ei i)]
      (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i),
      LowerSemicontinuous F →
        is_alternating_minimization_trajectory F x →
          ∀ {xBar : (i : Fin p) → Ei i},
            MapClusterPt xBar Filter.atTop x → xBar ∈ effective_domain F := by
  first
  | exact _root_.AlternatingMinimization.ClusterPoint.mem_effective_domain_of_initial_sublevel
  | solve | apply _root_.AlternatingMinimization.ClusterPoint.mem_effective_domain_of_initial_sublevel <;> assumption

#print axioms AlternatingMinimization.ClusterPoint.recovered_3

theorem recovered_4.{u} :
    ∀ {p : ℕ} {Ei : Fin p → Type u}
      [inst : (i : Fin p) → PseudoMetricSpace (Ei i)]
      (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i),
      ContinuousOn F (effective_domain F) →
        is_alternating_minimization_trajectory F x →
          ∀ {ψ : ℕ → ℕ},
            StrictMono ψ →
              ∀ (i : Fin p) {xBar : (j : Fin p) → Ei j},
                xBar ∈ effective_domain F →
                  Filter.Tendsto (fun m => x (ψ m)) Filter.atTop (nhds xBar) →
                    Filter.Tendsto
                        (fun m => alternating_minimization_prefix_state x (ψ m) ↑i)
                        Filter.atTop (nhds xBar) →
                      Filter.Tendsto
                          (fun m => F (alternating_minimization_prefix_state x (ψ m) (↑i + 1)))
                          Filter.atTop (nhds (F xBar)) := by
  first
  | exact _root_.alternating_minimization_prefix_state_stage_succ_objective_tendsto
  | solve | apply _root_.alternating_minimization_prefix_state_stage_succ_objective_tendsto <;> assumption

#print axioms recovered_4

theorem recovered_5.{u} :
    ∀ {p : ℕ} {Ei : Fin p → Type u}
      [inst : (i : Fin p) → PseudoMetricSpace (Ei i)]
      (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i),
      ContinuousOn F (effective_domain F) →
        is_alternating_minimization_trajectory F x →
          ∀ {ψ : ℕ → ℕ},
            StrictMono ψ →
              ∀ (i : Fin p) {xBar y : (j : Fin p) → Ei j},
                xBar ∈ effective_domain F →
                  Filter.Tendsto (fun m => x (ψ m)) Filter.atTop (nhds xBar) →
                    Filter.Tendsto
                        (fun m => alternating_minimization_prefix_state x (ψ m) ↑i)
                        Filter.atTop (nhds xBar) →
                      Filter.Tendsto
                          (fun m => alternating_minimization_prefix_state x (ψ m) (↑i + 1))
                          Filter.atTop (nhds y) →
                        Inseparable y (Function.update xBar i (y i)) →
                          y i ∈ alternating_minimization_argmin F xBar i →
                            F (Function.update xBar i (y i)) = F xBar := by
  first
  | exact _root_.alternating_minimization_prefix_state_limit_value_eq_cluster_value
  | solve | apply _root_.alternating_minimization_prefix_state_limit_value_eq_cluster_value <;> assumption

#print axioms recovered_5

theorem recovered_6.{u} :
    ∀ {p : ℕ} {Ei : Fin p → Type u}
      [inst : (i : Fin p) → PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)]
      (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i),
      LowerSemicontinuous F →
        ContinuousOn F (effective_domain F) →
          is_alternating_minimization_trajectory F x →
            ∀ {ψ : ℕ → ℕ},
              StrictMono ψ →
                ∀ (i : Fin p) {xBar y : (j : Fin p) → Ei j},
                  xBar ∈ effective_domain F →
                    Filter.Tendsto (fun m => x (ψ m)) Filter.atTop (nhds xBar) →
                      Filter.Tendsto
                          (fun m => alternating_minimization_prefix_state x (ψ m) ↑i)
                          Filter.atTop (nhds xBar) →
                        Filter.Tendsto
                            (fun m => alternating_minimization_prefix_state x (ψ m) (↑i + 1))
                            Filter.atTop (nhds y) →
                          (∀ ⦃zi : Ei i⦄,
                              Function.update xBar i zi ∈ effective_domain F →
                                F (Function.update xBar i zi) < F xBar →
                                  ∀ s ∈ nhds zi,
                                    {xBase |
                                        ∃ zi' ∈ s,
                                          Function.update xBase i zi' ∈ effective_domain F ∧
                                            F (Function.update xBase i zi') < F xBar} ∈
                                      nhds xBar) →
                            Inseparable y (Function.update xBar i (y i)) ∧
                              y i ∈ alternating_minimization_argmin F xBar i ∧
                                F (Function.update xBar i (y i)) = F xBar := by
  first
  | exact _root_.alternating_minimization_prefix_state_limit_update_argmin_and_value_of_strictRecovery
  | solve | apply _root_.alternating_minimization_prefix_state_limit_update_argmin_and_value_of_strictRecovery <;> assumption

#print axioms recovered_6

theorem recovered_7.{u} :
    ∀ {p : ℕ} {Ei : Fin p → Type u}
      [inst : (i : Fin p) → PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)]
      (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i),
      LowerSemicontinuous F →
        ContinuousOn F (effective_domain F) →
          (∀ (α : ℝ), Bornology.IsBounded {x | F x ≤ ↑α}) →
            is_alternating_minimization_trajectory F x →
              ∀ {ψ : ℕ → ℕ},
                StrictMono ψ →
                  ∀ (i : Fin p) {xBar y : (j : Fin p) → Ei j},
                    xBar ∈ effective_domain F →
                      Filter.Tendsto (fun m => x (ψ m)) Filter.atTop (nhds xBar) →
                        Filter.Tendsto
                            (fun m => alternating_minimization_prefix_state x (ψ m) ↑i)
                            Filter.atTop (nhds xBar) →
                          Filter.Tendsto
                              (fun m => alternating_minimization_prefix_state x (ψ m) (↑i + 1))
                              Filter.atTop (nhds y) →
                            (∀ ⦃zi : Ei i⦄,
                                Function.update xBar i zi ∈ effective_domain F →
                                  F (Function.update xBar i zi) < F xBar →
                                    ∀ s ∈ nhds zi,
                                      {xBase |
                                          ∃ zi' ∈ s,
                                            Function.update xBase i zi' ∈ effective_domain F ∧
                                              F (Function.update xBase i zi') < F xBar} ∈
                                        nhds xBar) →
                              Inseparable y (Function.update xBar i (y i)) ∧
                                y i ∈ alternating_minimization_argmin F xBar i ∧
                                  F (Function.update xBar i (y i)) = F xBar := by
  first
  | exact _root_.alternating_minimization_prefix_state_limit_update_argmin_and_value
  | solve | apply _root_.alternating_minimization_prefix_state_limit_update_argmin_and_value <;> assumption

#print axioms recovered_7

theorem recovered_8.{u} :
    ∀ {p : ℕ} {Ei : Fin p → Type u}
      [inst : (i : Fin p) → PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)]
      (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i),
      LowerSemicontinuous F →
        ContinuousOn F (effective_domain F) →
          (∀ xBar ∈ effective_domain F, ∀ (i : Fin p),
            (alternating_minimization_argmin F xBar i).Subsingleton) →
            (∀ (α : ℝ), Bornology.IsBounded {x | F x ≤ ↑α}) →
              is_alternating_minimization_trajectory F x →
                ∀ {xBar : (i : Fin p) → Ei i},
                  MapClusterPt xBar Filter.atTop x →
                    ∀ {ψ : ℕ → ℕ},
                      StrictMono ψ →
                        ∀ {n : ℕ} (hn : n < p),
                          Filter.Tendsto (fun m => x (ψ m)) Filter.atTop (nhds xBar) →
                            Filter.Tendsto
                                (fun m => alternating_minimization_prefix_state x (ψ m) n)
                                Filter.atTop (nhds xBar) →
                              (∀ ⦃zi : Ei ⟨n, hn⟩⦄,
                                  Function.update xBar ⟨n, hn⟩ zi ∈ effective_domain F →
                                    F (Function.update xBar ⟨n, hn⟩ zi) < F xBar →
                                      ∀ s ∈ nhds zi,
                                        {xBase |
                                            ∃ zi' ∈ s,
                                              Function.update xBase ⟨n, hn⟩ zi' ∈
                                                effective_domain F ∧
                                                F (Function.update xBase ⟨n, hn⟩ zi') <
                                                  F xBar} ∈
                                          nhds xBar) →
                                ∃ ψ' : ℕ → ℕ,
                                  StrictMono ψ' ∧
                                    Filter.Tendsto (fun m => x (ψ' m)) Filter.atTop
                                      (nhds xBar) ∧
                                      Filter.Tendsto
                                          (fun m =>
                                            alternating_minimization_prefix_state x (ψ' m)
                                              (n + 1))
                                          Filter.atTop
                                          (nhds xBar) ∧
                                        xBar ⟨n, hn⟩ ∈
                                          alternating_minimization_argmin F xBar ⟨n, hn⟩ := by
  first
  | exact _root_.alternating_minimization_prefix_state_stage_succ_refine_to_cluster_point_of_strictRecovery
  | solve | apply _root_.alternating_minimization_prefix_state_stage_succ_refine_to_cluster_point_of_strictRecovery <;> assumption

#print axioms recovered_8

theorem recovered_9.{u} :
    ∀ {p : ℕ} {Ei : Fin p → Type u}
      [inst : (i : Fin p) → PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)]
      (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i),
      LowerSemicontinuous F →
        ContinuousOn F (effective_domain F) →
          (∀ xBar ∈ effective_domain F, ∀ (i : Fin p),
            (alternating_minimization_argmin F xBar i).Subsingleton) →
            (∀ (α : ℝ), Bornology.IsBounded {x | F x ≤ ↑α}) →
              is_alternating_minimization_trajectory F x →
                ∀ {xBar : (i : Fin p) → Ei i},
                  MapClusterPt xBar Filter.atTop x →
                    ∀ {ψ : ℕ → ℕ},
                      StrictMono ψ →
                        ∀ {n : ℕ} (hn : n < p),
                          Filter.Tendsto (fun m => x (ψ m)) Filter.atTop (nhds xBar) →
                            Filter.Tendsto
                                (fun m => alternating_minimization_prefix_state x (ψ m) n)
                                Filter.atTop (nhds xBar) →
                              (∀ ⦃zi : Ei ⟨n, hn⟩⦄,
                                  Function.update xBar ⟨n, hn⟩ zi ∈ effective_domain F →
                                    F (Function.update xBar ⟨n, hn⟩ zi) < F xBar →
                                      ∀ s ∈ nhds zi,
                                        {xBase |
                                            ∃ zi' ∈ s,
                                              Function.update xBase ⟨n, hn⟩ zi' ∈
                                                effective_domain F ∧
                                                F (Function.update xBase ⟨n, hn⟩ zi') <
                                                  F xBar} ∈
                                          nhds xBar) →
                                ∃ ψ' : ℕ → ℕ,
                                  StrictMono ψ' ∧
                                    Filter.Tendsto (fun m => x (ψ' m)) Filter.atTop (nhds xBar) ∧
                                      Filter.Tendsto
                                          (fun m =>
                                            alternating_minimization_prefix_state x (ψ' m)
                                              (n + 1))
                                          Filter.atTop (nhds xBar) ∧
                                        xBar ⟨n, hn⟩ ∈
                                          alternating_minimization_argmin F xBar ⟨n, hn⟩ := by
  first
  | exact _root_.alternating_minimization_prefix_state_stage_succ_refine_to_cluster_point
  | solve | apply _root_.alternating_minimization_prefix_state_stage_succ_refine_to_cluster_point <;> assumption

#print axioms recovered_9

theorem recovered_10.{u} :
    ∀ {p : ℕ} {Ei : Fin p → Type u}
      [inst : (i : Fin p) → PseudoMetricSpace (Ei i)] [ProperSpace ((i : Fin p) → Ei i)]
      (F : ((i : Fin p) → Ei i) → EReal) (x : ℕ → (i : Fin p) → Ei i),
      LowerSemicontinuous F →
        ContinuousOn F (effective_domain F) →
          (∀ xBar ∈ effective_domain F, ∀ (i : Fin p),
            (alternating_minimization_argmin F xBar i).Subsingleton) →
            (∀ (α : ℝ), Bornology.IsBounded {x | F x ≤ ↑α}) →
              is_alternating_minimization_trajectory F x →
                (∀ {xBar : (i : Fin p) → Ei i},
                    xBar ∈ effective_domain F →
                      ∀ (i : Fin p) ⦃zi : Ei i⦄,
                        Function.update xBar i zi ∈ effective_domain F →
                          F (Function.update xBar i zi) < F xBar →
                            ∀ s ∈ nhds zi,
                              {xBase |
                                  ∃ zi' ∈ s,
                                    Function.update xBase i zi' ∈ effective_domain F ∧
                                      F (Function.update xBase i zi') < F xBar} ∈
                                nhds xBar) →
                ∀ {xBar : (i : Fin p) → Ei i},
                  MapClusterPt xBar Filter.atTop x →
                    ∀ n : ℕ, n ≤ p →
                      ∃ ψ : ℕ → ℕ,
                        StrictMono ψ ∧
                          Filter.Tendsto (fun m => x (ψ m)) Filter.atTop (nhds xBar) ∧
                                Filter.Tendsto
                                    (fun m => alternating_minimization_prefix_state x (ψ m) n)
                                    Filter.atTop (nhds xBar) ∧
                                  ∀ (j : Fin p),
                                    ↑j < n → xBar j ∈ alternating_minimization_argmin F xBar j := by
  first
  | exact _root_.alternating_minimization_prefix_state_stage_induction_invariant
  | solve | apply _root_.alternating_minimization_prefix_state_stage_induction_invariant <;> assumption

#print axioms recovered_10



end Recovery_F_157946ecce72489696943307
