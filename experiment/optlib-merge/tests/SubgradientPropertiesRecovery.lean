import Mathlib.Analysis.Calculus.Gradient.Basic
import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
import ReasLib.Analysis.Convex.Subdifferential.Within.Real
import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProductExistence
import ReasLib.Analysis.Convex.Subdifferential.Within.Real
import ReasLib.Analysis.Convex.Subdifferential.Within.Calculus
import ReasLib.Analysis.Convex.Subdifferential.Within.Real
import experiment.«optlib-merge».tests.SubgradientViewRecovery
noncomputable section
open Set InnerProductSpace
local notation "⟪" x ", " y "⟫" => inner ℝ x y
namespace OptlibRecovery.SubgradientProperties
open OptlibRecovery.SubgradientView
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E} {x : E} {s : Set E}
variable {f₁ f₂ : E → ℝ} {t : Set E}

theorem SubderivAt.congr (h : f₁ = f₂) : SubderivAt f₁ x = SubderivAt f₂ x := by
  rw [SubderivAt_eq,SubderivAt_eq,← innerProductSubdifferentialWithinAt_univ,
    ← innerProductSubdifferentialWithinAt_univ]
  unfold innerProductSubdifferentialWithinAt
  rw [subdifferentialWithinAt_congr (congrFun h x) (fun y _ => congrFun h y)]

theorem SubderivWithinAt.congr (h : ∀ y ∈ s, f₁ y = f₂ y) (hf : f₁ x = f₂ x):
    SubderivWithinAt f₁ s x = SubderivWithinAt f₂ s x := by
  rw [SubderivWithinAt_eq,SubderivWithinAt_eq]
  unfold innerProductSubdifferentialWithinAt
  rw [subdifferentialWithinAt_congr hf h]

theorem SubderivWithinAt.congr_of_mem (xs : x ∈ s) (h : ∀ y ∈ s, f₁ y = f₂ y) :
    SubderivWithinAt f₁ s x = SubderivWithinAt f₂ s x := by
  exact SubderivWithinAt.congr h (h x xs)

theorem SubderivAt.congr_mono (h : ∀ y ∈ s, f₁ y = f₂ y) (hx : f₁ x = f₂ x) (h₁ : t ⊆ s) :
    SubderivWithinAt f₁ t x = SubderivWithinAt f₂ t x := by
  exact SubderivWithinAt.congr (fun y hy => h y (h₁ hy)) hx

theorem SubderivAt.isClosed : ∀ x, IsClosed (SubderivAt f x) := by
  intro x
  rw [SubderivAt_eq]
  exact (isClosed_subdifferential (fun y => (f y : EReal)) x).preimage
    (toDualMap ℝ E).continuous

theorem SubderivWithinAt.isClosed : ∀ x, IsClosed (SubderivWithinAt f s x) := by
  intro x
  rw [SubderivWithinAt_eq]
  exact (isClosed_subdifferentialWithinAt f s x).preimage (toDualMap ℝ E).continuous

theorem SubderivAt.convex : ∀ x, Convex ℝ (SubderivAt f x) := by
  intro x
  rw [SubderivAt_eq]
  exact (convex_strongDualSubdifferential (fun y => (f y : EReal)) x).linear_preimage
    (toDualMap ℝ E).toLinearMap

theorem SubderivWithinAt.convex : ∀ x ∈ s, Convex ℝ (SubderivWithinAt f s x) := by
  intro x _
  rw [SubderivWithinAt_eq]
  exact (convex_subdifferentialWithinAt f s x).linear_preimage (toDualMap ℝ E).toLinearMap

theorem subgradientAt_mono {u v : E} {f : E → ℝ}{y : E}
    (hu : u ∈ SubderivAt f x) (hv : v ∈ SubderivAt f y) : ⟪u - v, x - y⟫ ≥ (0 : ℝ) := by
  rw [SubderivAt_eq,mem_innerProductSubdifferentialAt_iff] at hu hv
  have hp : toDualMap ℝ E u ∈ subdifferentialWithinAt f univ x := by
    simpa only [subdifferentialWithinAt_univ] using hu
  have hq : toDualMap ℝ E v ∈ subdifferentialWithinAt f univ y := by
    simpa only [subdifferentialWithinAt_univ] using hv
  simpa only [ContinuousLinearMap.sub_apply,toDualMap_apply_apply,inner_sub_left] using
    subdifferentialWithinAt_monotone hp hq (mem_univ x) (mem_univ y)

section Complete
variable [CompleteSpace E]

theorem SubderivWithinAt.Nonempty  (hf : ConvexOn ℝ s f) (hc : ContinuousOn f (interior s)):
    ∀ x ∈ interior s, (SubderivWithinAt f s x).Nonempty := by
  intro x hx
  rw [SubderivWithinAt_eq]
  exact hf.innerProductSubdifferentialWithinAt_nonempty
    (hc.continuousAt (isOpen_interior.mem_nhds hx)) hx

theorem SubderivAt.nonempty (hf : ConvexOn ℝ univ f) (hc : ContinuousOn f univ) :
    ∀ x, Nonempty (SubderivAt f x) := by
  intro x
  obtain ⟨p,hp⟩ := hf.innerProductSubdifferentialWithinAt_nonempty
    ((continuousOn_univ.mp hc).continuousAt) (by simp : x∈interior (univ : Set E))
  rw [innerProductSubdifferentialWithinAt_univ] at hp
  exact ⟨⟨p,by simpa only [SubderivAt_eq] using hp⟩⟩

theorem SubderivWithinAt_eq_gradient {f'x : E} (hx : x ∈ interior s)
    (hf : ConvexOn ℝ s f) (h : HasGradientAt f (f'x) x) :
    SubderivWithinAt f s x = {f'x} := by
  rw [SubderivWithinAt_eq]
  ext z
  rw [mem_innerProductSubdifferentialWithinAt_iff,
    subdifferentialWithinAt_eq_singleton hx hf h.hasFDerivAt]
  change toDualMap ℝ E z = toDualMap ℝ E f'x ↔ z = f'x
  exact (toDualMap ℝ E).injective.eq_iff

theorem SubderivWithinAt_eq_FDeriv {f' : E → (E →L[ℝ] ℝ)} (hx : x ∈ interior s)
    (hf : ConvexOn ℝ s f) (h : HasFDerivAt f (f' x) x) :
    SubderivWithinAt f s x = {(toDual ℝ E).symm (f' x)} := by
  have hd : HasGradientAt f ((toDual ℝ E).symm (f' x)) x := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    simpa only [toDual_apply_eq_toDualMap_apply,(toDual ℝ E).apply_symm_apply] using h
  exact SubderivWithinAt_eq_gradient hx hf hd

theorem SubderivAt_eq_gradient {f'x : E}
    (hf : ConvexOn ℝ univ f) (h : HasGradientAt f (f'x) x) :
    SubderivAt f x = {f'x} := by
  rw [SubderivAt_SubderivWithinAt]
  exact SubderivWithinAt_eq_gradient (by simp) hf h

end Complete
end OptlibRecovery.SubgradientProperties
