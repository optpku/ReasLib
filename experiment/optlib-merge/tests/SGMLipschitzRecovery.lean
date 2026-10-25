import ReasLib.Analysis.Convex.Subdifferential.Lipschitz
import ReasLib.Analysis.Convex.Subdifferential.Bounded
import experiment.«optlib-merge».tests.SubgradientPropertiesRecovery
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.SGMLipschitz
open OptlibRecovery.SubgradientView OptlibRecovery.SubgradientProperties
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f:E→ℝ} {G:NNReal}

private lemma dual_norm_bound (h:LipschitzWith G f) {x:E} {p:StrongDual ℝ E}
    (hp:p∈subdifferentialAt f x) : ‖p‖ ≤ G := by
  have hLip : LipschitzOnWith G (fun y => (f.toEReal y).toReal) (closure (univ:Set E)) := by
    simpa [Function.toEReal] using h.lipschitzOnWith (s:=univ)
  have hb := strongDualSubdifferential_subset_closedBall_of_lipschitzOnWith_closure
    (f:=f.toEReal) (U:=univ) (L:=G) (by intro y hy; simp [Function.toEReal])
    isOpen_univ (by simp [effective_domain,Function.toEReal]) hLip (x:=x) (mem_univ x) hp
  simpa only [Metric.mem_closedBall,dist_zero_right] using hb

theorem Lipschitz_to_bounded_subgradient (h:LipschitzWith G f) :
    ∀ ⦃x:E⦄ ⦃g⦄, g∈SubderivAt f x → ‖g‖ ≤ G := by
  intro x g hg
  rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff] at hg
  simpa only [(toDualMap ℝ E).norm_map] using dual_norm_bound h hg

variable [CompleteSpace E]
theorem bounded_subgradient_to_Lipschitz (hf:ConvexOn ℝ univ f) (hc:ContinuousOn f univ)
    (h:∀ ⦃x:E⦄ ⦃g⦄, g∈SubderivAt f x → ‖g‖ ≤ G) : LipschitzWith G f := by
  apply lipschitzWith_of_subdifferentialAt_norm_le
  · intro x
    obtain ⟨g,hg⟩ := OptlibRecovery.SubgradientProperties.SubderivAt.nonempty hf hc x
    exact ⟨toDualMap ℝ E g, (mem_innerProductSubdifferentialAt_iff.mp
      (by simpa only [SubderivAt_eq] using hg))⟩
  · intro x p hp
    let g := (toDual ℝ E).symm p
    have heq : toDualMap ℝ E g=p := by
      rw [←toDual_apply_eq_toDualMap_apply]
      exact (toDual ℝ E).apply_symm_apply p
    have hg : g∈SubderivAt f x := by rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff,heq]; exact hp
    simpa only [g,(toDual ℝ E).symm.norm_map] using h hg

theorem bounded_subgradient_iff_Lipschitz (hf:ConvexOn ℝ univ f) (hc:ContinuousOn f univ) :
    (∀ ⦃x:E⦄ ⦃g⦄, g∈SubderivAt f x → ‖g‖ ≤ G) ↔ LipschitzWith G f :=
  ⟨bounded_subgradient_to_Lipschitz hf hc,Lipschitz_to_bounded_subgradient⟩
end OptlibRecovery.SGMLipschitz
