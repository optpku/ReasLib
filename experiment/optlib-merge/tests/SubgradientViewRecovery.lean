import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProduct
import ReasLib.Analysis.Convex.Subdifferential.Within.Real
import experiment.«optlib-merge».tests.SubgradientViewDataRecovery
noncomputable section
open Set InnerProductSpace
local notation "⟪" x ", " y "⟫" => inner ℝ x y
namespace OptlibRecovery.SubgradientView
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g x : E} {s : Set E}

theorem mem_SubderivAt : HasSubgradientAt f g x ↔ g ∈ SubderivAt f x := by
  rw [HasSubgradientAt_iff,SubderivAt_eq]

theorem hasSubgradientWithinAt_univ :
    HasSubgradientWithinAt f g univ x ↔ HasSubgradientAt f g x := by
  rw [HasSubgradientWithinAt_iff,HasSubgradientAt_iff,innerProductSubdifferentialWithinAt_univ]

theorem HasSubgradientAt.hasSubgradientWithinAt :
    HasSubgradientAt f g x → HasSubgradientWithinAt f g s x := by
  intro h
  rw [HasSubgradientWithinAt_iff,mem_innerProductSubdifferentialWithinAt_iff]
  apply subdifferentialWithinAt_antitone (subset_univ s)
  rw [subdifferentialWithinAt_univ]
  exact mem_innerProductSubdifferentialAt_iff.mp ((HasSubgradientAt_iff f g x).mp h)

theorem SubderivAt_SubderivWithinAt :
    SubderivAt f x = SubderivWithinAt f univ x := by
  rw [SubderivAt_eq,SubderivWithinAt_eq,innerProductSubdifferentialWithinAt_univ]

section Riesz
variable [CompleteSpace E]

theorem HasSubgradientAt_HasBanachSubgradientAt {f : E → ℝ} {g : E} {x : E} :
    HasSubgradientAt f g x ↔ OptlibRecovery.Banach.Banach_HasSubgradientAt f (toDual ℝ E g) x := by
  rw [HasSubgradientAt_iff,OptlibRecovery.Banach.Banach_HasSubgradientAt_iff,
    subdifferentialWithinAt_univ]
  simpa only [toDual_apply_eq_toDualMap_apply] using
    (mem_innerProductSubdifferentialAt_iff (f:=f) (x:=x) (z:=g))

theorem HasBanachSubgradientAt_HasSubgradientAt {f : E → ℝ} {g : E →L[ℝ] ℝ} {x : E} :
    OptlibRecovery.Banach.Banach_HasSubgradientAt f g x ↔ HasSubgradientAt f ((toDual ℝ E).symm g) x := by
  rw [OptlibRecovery.Banach.Banach_HasSubgradientAt_iff,HasSubgradientAt_iff,
    subdifferentialWithinAt_univ]
  have he : toDualMap ℝ E ((toDual ℝ E).symm g)=g := by
    rw [← toDual_apply_eq_toDualMap_apply]
    exact (toDual ℝ E).apply_symm_apply g
  simpa only [he] using
    (mem_innerProductSubdifferentialAt_iff (f:=f) (x:=x) (z:=(toDual ℝ E).symm g)).symm

theorem HasSubgradientWithinAt_HasBanachSubgradientWithinAt {f : E → ℝ} {g : E} {x : E} :
    HasSubgradientWithinAt f g s x ↔ OptlibRecovery.Banach.Banach_HasSubgradientWithinAt f (toDual ℝ E g) s x := by
  rw [HasSubgradientWithinAt_iff,OptlibRecovery.Banach.Banach_HasSubgradientWithinAt_iff]
  simpa only [toDual_apply_eq_toDualMap_apply] using
    (mem_innerProductSubdifferentialWithinAt_iff (f:=f) (s:=s) (x:=x) (z:=g))

theorem HasBanachSubgradientWithinAt_HasSubgradientWithinAt {f : E → ℝ} {g : E →L[ℝ] ℝ} {x : E} :
    OptlibRecovery.Banach.Banach_HasSubgradientWithinAt f g s x ↔ HasSubgradientWithinAt f ((toDual ℝ E).symm g) s x := by
  rw [OptlibRecovery.Banach.Banach_HasSubgradientWithinAt_iff,HasSubgradientWithinAt_iff]
  have he : toDualMap ℝ E ((toDual ℝ E).symm g)=g := by
    rw [← toDual_apply_eq_toDualMap_apply]
    exact (toDual ℝ E).apply_symm_apply g
  simpa only [he] using
    (mem_innerProductSubdifferentialWithinAt_iff (f:=f) (s:=s) (x:=x) (z:=(toDual ℝ E).symm g)).symm

end Riesz

private lemma hasSubgradientWithinAt_zero_iff_min :
    HasSubgradientWithinAt f 0 s x ↔ IsMinOn f s x := by
  rw [HasSubgradientWithinAt_iff,mem_innerProductSubdifferentialWithinAt_iff]
  simpa only [map_zero] using (zero_mem_subdifferentialWithinAt_iff (f:=f) (s:=s) (x:=x))

private lemma hasSubgradientAt_zero_iff_min : HasSubgradientAt f 0 x ↔ IsMinOn f univ x := by
  rw [← hasSubgradientWithinAt_univ]
  exact hasSubgradientWithinAt_zero_iff_min

theorem HasSubgradientAt_zero_of_isMinOn (h : IsMinOn f univ x) : HasSubgradientAt f 0 x := by
  exact hasSubgradientAt_zero_iff_min.mpr h

theorem isMinOn_of_HasSubgradentAt_zero (h : HasSubgradientAt f 0 x) : IsMinOn f univ x := by
  exact hasSubgradientAt_zero_iff_min.mp h

theorem HasSubgradientAt_zero_iff_isMinOn :
    HasSubgradientAt f 0 x ↔ IsMinOn f univ x := by
  exact hasSubgradientAt_zero_iff_min

theorem HasSubgradientWithinAt_zero_of_isMinOn (h : IsMinOn f s x) :
    HasSubgradientWithinAt f 0 s x := by
  exact hasSubgradientWithinAt_zero_iff_min.mpr h

theorem isMinOn_of_HasSubgradentWithinAt_zero (h : HasSubgradientWithinAt f 0 s x) :
    IsMinOn f s x := by
  exact hasSubgradientWithinAt_zero_iff_min.mp h

theorem HasSubgradientWithinAt_zero_iff_isMinOn :
    HasSubgradientWithinAt f 0 s x ↔ IsMinOn f s x := by
  exact hasSubgradientWithinAt_zero_iff_min

lemma SubderivAt_zero (xm : E) : 0 ∈ SubderivAt f xm ↔ ∀ y, f y ≥ f xm + ⟪0, y - xm⟫ := by
  rw [SubderivAt_eq,← HasSubgradientAt_iff]
  rfl

theorem first_order_convex_iff_subgradient (f : E → ℝ) (xm : E) : IsMinOn f univ xm ↔ 0 ∈ SubderivAt f xm := by
  rw [← HasSubgradientAt_zero_iff_isMinOn,HasSubgradientAt_iff,SubderivAt_eq]

end OptlibRecovery.SubgradientView
