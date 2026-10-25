import ReasLib
import experiment.«optlib-merge».tests.FrechetBasicRecovery
noncomputable section
open Set Filter Topology
namespace FrechetBasicConsumers
-- Combine two dual supports over a normed space that need not have an inner product.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    {x : E} {p q : StrongDual ℝ E} (hp : p ∈ frechetSubdifferentialAt f x)
    (hq : q ∈ frechetSubdifferentialAt g x) :
    (2 : ℝ) • p+q ∈ frechetSubdifferentialAt ((2 : ℝ) • f+g) x :=
  add_mem_frechetSubdifferentialAt (smul_mem_frechetSubdifferentialAt hp (by norm_num)) hq
-- The zero scalar is included in the new general rule.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {x : E} {p : StrongDual ℝ E} (hp : p ∈ frechetSubdifferentialAt f x) :
    (0 : StrongDual ℝ E) ∈ frechetSubdifferentialAt (fun _ : E => 0) x := by
  simpa only [zero_smul, Pi.zero_apply] using smul_mem_frechetSubdifferentialAt hp (c := 0) le_rfl
-- A nonsmooth minimizer belongs to the original critical-point data via Frechet then limiting.
example : (0 : ℝ) ∈ OptlibRecovery.Frechet.critial_point abs := by
  apply OptlibRecovery.Frechet.first_order_optimality_condition' abs 0
  exact Eventually.of_forall (fun y => by simpa only [abs_zero] using abs_nonneg y)
private def peak (t : ℝ) : ℝ := if t = 0 then 1 else 0
-- Base convergence and nearby Frechet supports alone are insufficient: value convergence matters.
example : let a : ℕ → ℝ := fun n => 1/(n+1)
    Tendsto a atTop (𝓝 0) ∧
      (∀ n, (0 : ℝ) ∈ innerProductFrechetSubdifferentialAt peak (a n)) ∧
      ¬Tendsto (fun n => peak (a n)) atTop (𝓝 (peak 0)) := by
  dsimp only
  have hn (n : ℕ) : (1 : ℝ)/(n+1) ≠ 0 := by positivity
  refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_, ?_⟩
  · intro n
    have hm : IsLocalMin peak ((1 : ℝ)/(n+1)) :=
      Eventually.of_forall (fun y => by simp only [peak, if_neg (hn n)]; split_ifs <;> norm_num)
    rw [←OptlibRecovery.Frechet.f_subdifferential_eq]
    exact OptlibRecovery.Frechet.first_order_optimality_condition peak _ hm
  · intro h
    have he : (fun n : ℕ => peak ((1 : ℝ)/(n+1))) = fun _ => 0 := by
      funext n; exact if_neg (hn n)
    rw [he] at h
    have hz : (0 : ℝ) = 1 := by simpa [peak] using tendsto_const_nhds_iff.mp h
    norm_num at hz
end FrechetBasicConsumers
