import «experiment».«optlib-merge».tests.ConstrainedLocalRecovery
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
noncomputable section
namespace OptlibRecovery.Constrained
open Set Filter InnerProductSpace Constrained_OptimizationProblem
open scoped Topology

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    legacyPosTangentConeAt (∅ : Set E) x = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨c, d, hd, _, _⟩
  obtain ⟨n, hn⟩ := hd.exists
  exact hn

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    v ∈ legacyPosTangentConeAt (Set.univ : Set E) x := by
  refine ⟨fun n => (n : ℝ) + 1, fun n => ((n : ℝ) + 1)⁻¹ • v,
    Filter.Eventually.of_forall (fun _ => Set.mem_univ _), ?_, ?_⟩
  · exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  · have heq : (fun n : ℕ => ((n : ℝ) + 1) • (((n : ℝ) + 1)⁻¹ • v)) =
        fun _ => v := by
      funext n
      exact smul_inv_smul₀ (by positivity) v
    rw [heq]
    exact tendsto_const_nhds

def halflineProblem : Constrained_OptimizationProblem ℝ ∅ {0} :=
  ⟨univ, fun _ _ => 0, fun _ x => x, by simp, id⟩

example {v : ℝ} (hv : v ∈ legacyPosTangentConeAt halflineProblem.FeasSet 0) :
    0 ≤ v := by
  have hmin : halflineProblem.Local_Minimum 0 := by
    constructor
    · simp [FeasPoint, halflineProblem]
    · apply IsMinOn.localize
      intro y hy
      change 0 ≤ y
      exact hy.2.2 0 (by simp)
  have h := local_Minimum_TangentCone 0 hmin differentiable_id v hv
  simpa [halflineProblem, gradient_eq_deriv'] using h

example : ∃ g : ℝ → ℝ,
    (∀ᶠ y in 𝓝 (0 : ℝ), HasGradientAt (fun x : ℝ => x ^ 2) (g y) y) ∧
      ContinuousAt g 0 :=
  contdiff_equiv (fun x : ℝ => x ^ 2) (contDiffAt_id.pow 2)

example : (fun q : ℝ × ℝ => q.1 ^ 2 - q.2 ^ 2)
    =o[𝓝 ((0 : ℝ), 0)] fun q => q.1 - q.2 := by
  have h := StrictFderivAt_of_FderivAt_of_ContinuousAt
    (x := (0 : ℝ)) (c := fun x : ℝ => x ^ 2) (contDiffAt_id.pow 2)
  have hd : deriv (fun x : ℝ => x ^ 2) 0 = 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).deriv
  simpa [gradient_eq_deriv', hd] using h

end OptlibRecovery.Constrained
