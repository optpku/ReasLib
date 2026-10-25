import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
import ReasLib.Analysis.Convex.Subdifferential.Within.Real
import ReasLib.Analysis.Convex.Subdifferential.ContinuousSum
import ReasLib.Analysis.Convex.Subdifferential.InnerProduct.Abs
import experiment.«optlib-merge».tests.SubgradientViewRecovery
noncomputable section
open Set InnerProductSpace
open scoped Pointwise
local notation "⟪" x ", " y "⟫" => inner ℝ x y
namespace OptlibRecovery.SubgradientComputation
open OptlibRecovery.SubgradientView
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g x : E} {s : Set E}

theorem HasSubgradientAt.pos_smul {c : ℝ} (h : HasSubgradientAt f g x) (hc : 0 < c) :
    HasSubgradientAt (c • f) (c • g) x := by
  rw [HasSubgradientAt_iff,mem_innerProductSubdifferentialAt_iff,← subdifferentialWithinAt_univ,
    subdifferentialWithinAt_pos_smul hc]
  rw [map_smul]
  refine ⟨toDualMap ℝ E g, ?_, rfl⟩
  rw [subdifferentialWithinAt_univ]
  exact mem_innerProductSubdifferentialAt_iff.mp ((HasSubgradientAt_iff f g x).mp h)

theorem SubderivAt.pos_smul {c : ℝ} (hc : 0 < c) :
    SubderivAt (c • f) x = c • (SubderivAt f x) := by
  rw [SubderivAt_eq,SubderivAt_eq]
  ext z
  change toDualMap ℝ E z ∈ subdifferentialAt (c • f) x ↔ _
  rw [← subdifferentialWithinAt_univ,subdifferentialWithinAt_pos_smul hc]
  constructor
  · rintro ⟨p,hp,he⟩
    refine ⟨c⁻¹ • z, ?_, smul_inv_smul₀ hc.ne' z⟩
    rw [mem_innerProductSubdifferentialAt_iff,← subdifferentialWithinAt_univ,map_smul,← he,
      inv_smul_smul₀ hc.ne']
    exact hp
  · rintro ⟨q,hq,rfl⟩
    rw [map_smul]
    refine ⟨toDualMap ℝ E q, ?_, rfl⟩
    rw [subdifferentialWithinAt_univ]
    exact mem_innerProductSubdifferentialAt_iff.mp hq

theorem SubderivAt.add_subset {f₁ f₂ : E → ℝ} :
    ∀ (x : E), SubderivAt f₁ x + SubderivAt f₂ x ⊆ SubderivAt (f₁ + f₂) x := by
  intro x z hz
  rw [Set.mem_add] at hz
  obtain ⟨p,hp,q,hq,rfl⟩ := hz
  rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff] at hp hq ⊢
  rw [map_add]
  have h := sum_subdifferential_subset_subdifferential_add
    (fun y => (f₁ y : EReal)) (fun y => (f₂ y : EReal)) x
    (Set.mem_add.mpr ⟨(toDualMap ℝ E p : Module.Dual ℝ E),hp,
      (toDualMap ℝ E q : Module.Dual ℝ E),hq,rfl⟩)
  simpa only [Pi.add_apply,EReal.coe_add] using h

private lemma leq_tendsto_zero {a : ℝ} (h : ∀ t > 0, 0 < a + t) : 0 ≤ a := by
  exact le_of_forall_pos_lt_add h

section Complete
variable [CompleteSpace E]

theorem SubderivAt.add {f₁ f₂ : E → ℝ} (h₁ : ConvexOn ℝ univ f₁) (h₂: ConvexOn ℝ univ f₂)
    (hcon : ContinuousOn f₁ univ) :
    ∀ (x : E), SubderivAt f₁ x + SubderivAt f₂ x = SubderivAt (f₁ + f₂) x := by
  intro x
  ext z
  constructor
  · intro hz
    obtain ⟨p,hp,q,hq,rfl⟩ := Set.mem_add.mp hz
    rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff] at hp hq ⊢
    rw [map_add,subdifferentialAt_add_eq_of_continuousAt h₁ h₂ ((continuousOn_univ.mp hcon).continuousAt)]
    exact Set.mem_add.mpr ⟨toDualMap ℝ E p,hp,toDualMap ℝ E q,hq,rfl⟩
  · intro hz
    rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff,
      subdifferentialAt_add_eq_of_continuousAt h₁ h₂ ((continuousOn_univ.mp hcon).continuousAt)] at hz
    obtain ⟨p,hp,q,hq,he⟩ := Set.mem_add.mp hz
    have hmap (p:StrongDual ℝ E) : toDualMap ℝ E ((toDual ℝ E).symm p)=p := by
      rw [← toDual_apply_eq_toDualMap_apply,(toDual ℝ E).apply_symm_apply]
    refine Set.mem_add.mpr ⟨(toDual ℝ E).symm p,?_,(toDual ℝ E).symm q,?_,?_⟩
    · rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff,hmap]; exact hp
    · rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff,hmap]; exact hq
    · apply (toDualMap ℝ E).injective
      rw [map_add,hmap,hmap]
      exact he

end Complete

theorem SubderivAt_of_norm_at_zero : SubderivAt (fun (x : E) => ‖x‖) 0 = {g | ‖g‖ ≤ 1} := by
  rw [SubderivAt_eq]
  ext p
  change toDualMap ℝ E p ∈ strongDualSubdifferential (fun y:E => (‖y‖:EReal)) 0 ↔ _
  rw [strongDualSubdifferential_norm_zero_eq_closedBall]
  simpa only [Metric.mem_closedBall,dist_zero_right,(toDualMap ℝ E).norm_map,mem_setOf_eq]

theorem SubderivAt_abs (x : ℝ) :
    SubderivAt abs x = if x = 0 then Icc (-1) 1 else {Real.sign x} := by
  rw [SubderivAt_eq]
  exact innerProductSubdifferentialAt_abs x

end OptlibRecovery.SubgradientComputation
