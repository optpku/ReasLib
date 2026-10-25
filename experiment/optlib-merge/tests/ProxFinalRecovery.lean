import ReasLib.Optimization.Proximal.Real.Optimality
import ReasLib.Analysis.Convex.Subdifferential.Within.Basic
import ReasLib.Analysis.Convex.Subdifferential.Within.Real
import Mathlib.Analysis.Calculus.Gradient.Basic
import experiment.«optlib-merge».tests.ProxChoiceRecovery
import experiment.«optlib-merge».tests.SubgradientViewDataRecovery
-- Retain the full original class contexts after the public interface weakens them.
set_option linter.unusedSectionVars false
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.ProxFinal
open OptlibRecovery.ProxViews OptlibRecovery.SubgradientView
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {x:E}

theorem prox_iff_subderiv (f : E → ℝ) (hfun : ConvexOn ℝ univ f) :
    ∀ u : E, prox_prop f x u ↔ x - u ∈ SubderivAt f u := by
  intro u
  rw [prox_prop_iff,mem_prox_toEReal_iff_dual_subgradient hfun,
    SubderivAt_eq,mem_innerProductSubdifferentialAt_iff]

theorem prox_iff_grad (f : E → ℝ) {f' : E → E} (hfun : ConvexOn ℝ univ f)
    (hdiff : ∀ x, HasGradientAt f (f' x) x) :
    ∀ u : E, prox_prop f x u ↔ f' u = x - u := by
  intro u
  have hd : HasFDerivAt f (toDualMap ℝ E (f' u)) u := by
    simpa only [toDual_apply_eq_toDualMap_apply] using (hdiff u).hasFDerivAt
  rw [prox_prop_iff,mem_prox_toEReal_iff_fderiv_eq hfun hd]
  exact (toDualMap ℝ E).injective.eq_iff

theorem prox_iff_grad_smul (f : E → ℝ) {f' : E → E} (t : ℝ) (hfun : ConvexOn ℝ univ f)
    (hdiff : ∀ x, HasGradientAt f (f' x) x) (tnonneg : 0 ≤ t) :
    ∀ u : E, prox_prop (t • f) x u ↔ t • f' u = x - u := by
  intro u
  have hd : HasFDerivAt (t • f) (toDualMap ℝ E (t • f' u)) u := by
    simpa only [Pi.smul_apply,smul_eq_mul,map_smul,toDual_apply_eq_toDualMap_apply] using
      (hdiff u).hasFDerivAt.const_mul t
  rw [prox_prop_iff,mem_prox_toEReal_iff_fderiv_eq (f:=t • f) (ConvexOn.smul tnonneg hfun) hd]
  exact (toDualMap ℝ E).injective.eq_iff

theorem prox_iff_subderiv_smul (f : E → ℝ) {t : ℝ} (hfun : ConvexOn ℝ univ f) (ht : 0 < t) :
    ∀ u : E, prox_prop (t • f) x u ↔ (1 / t) • (x - u) ∈ (SubderivAt f u) := by
  intro u
  rw [prox_prop_iff,mem_prox_toEReal_iff_dual_subgradient (f:=t • f) (ConvexOn.smul ht.le hfun),
    SubderivAt_eq,mem_innerProductSubdifferentialAt_iff]
  rw [← subdifferentialWithinAt_univ,← subdifferentialWithinAt_univ,
    subdifferentialWithinAt_pos_smul ht,map_smul,one_div]
  constructor
  · rintro ⟨p,hp,he⟩
    rw [← he,inv_smul_smul₀ ht.ne']
    exact hp
  · intro h
    exact ⟨t⁻¹ • toDualMap ℝ E (x-u),h,smul_inv_smul₀ ht.ne' _⟩

end OptlibRecovery.ProxFinal
