import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section06_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c0a6e98d524d7709e9e5b333




section Chap06
section Section06

/-  The origin belongs to the open ball centered at the origin with positive radius. -/

lemma recovered_0 {n : ℕ} {r : ℝ} (hr : 0 < r) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
  first
  | exact _root_.origin_mem_ball_origin_of_pos
  | solve | apply _root_.origin_mem_ball_origin_of_pos <;> assumption

#print axioms recovered_0

theorem recovered_1
    {n : ℕ} {r : ℝ}
    (hr : 0 < r)
    (g : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r → EuclideanSpace ℝ (Fin n))
    (hzero : g ⟨0, origin_mem_ball_origin_of_pos hr⟩ = 0)
    (hcontract :
      ∀ x y : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r,
        ‖g x - g y‖ ≤ (1 / 2 : ℝ) * ‖(x : EuclideanSpace ℝ (Fin n)) - (y : EuclideanSpace ℝ (Fin n))‖) :
    Function.Injective
        (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r =>
          (x : EuclideanSpace ℝ (Fin n)) + g x) ∧
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (r / 2) ⊆
        Set.range
          (fun x : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r =>
            (x : EuclideanSpace ℝ (Fin n)) + g x) := by
  first
  | exact _root_.contraction_perturbation_injective_and_ball_half_subset_range
  | solve | apply _root_.contraction_perturbation_injective_and_ball_half_subset_range <;> assumption

#print axioms recovered_1
end Section06
end Chap06



end Recovery_F_c0a6e98d524d7709e9e5b333
