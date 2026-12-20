/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.FirstOrderSmoothness


noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

attribute [local instance] variationalAugmentedEndNormedAddCommGroup

section SuccStepWitness

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

@[deprecated_arg ht₀_a_Ioo _ht₀_a_Ioo (since := "2026-12-15"),
  deprecated_arg hR_aug_pos _hR_aug_pos (since := "2026-12-15"),
  deprecated_arg hY_ih _hY_ih (since := "2026-12-15")]
theorem exists_isVariationalFlowProjection_succ_C_step
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (ht₀_Ioo : t₀ ∈ Ioo tmin tmax)
    (hr_pos : (0 : ℝ) < (r : ℝ))
    (n : ℕ)
    (hf_C : ContDiffOn ℝ ((n : ℕ∞) + 2) (uncurry f) (Set.univ : Set (ℝ × E)))
    {R_aug : ℝ≥0} {tmin_a tmax_a : ℝ}
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ (x₀, ContinuousLinearMap.id ℝ E) R_aug
      tmin_a tmax_a aΦ)
    (_ht₀_a_Ioo : t₀ ∈ Ioo tmin_a tmax_a)
    (_hR_aug_pos : (0 : ℝ) < (R_aug : ℝ))
    {T_ih : ℝ} {ρ_ih : ℝ≥0}
    {Y_ih : (E × (E →L[ℝ] E)) × ℝ → ((E × (E →L[ℝ] E)) →L[ℝ] (E × (E →L[ℝ] E)))}
    (_hT_ih_pos : 0 < T_ih) (_hρ_ih_pos : 0 < (ρ_ih : ℝ))
    (_hY_ih : IsVariationalFlowProjection haΦ T_ih ρ_ih Y_ih (n : ℕ∞)) :
    ∃ (T : ℝ) (ρ : ℝ≥0) (_hT : 0 < T) (_hρ : 0 < (ρ : ℝ))
      (Y : E × ℝ → (E →L[ℝ] E)),
      IsVariationalFlowProjection hΦ T ρ Y ((n : ℕ∞) + 1) := by
  have h : ContDiffOn ℝ (((↑(n + 1) : ℕ∞)) + 1) (uncurry f) univ := by
    simpa only [Nat.cast_succ, WithTop.coe_add, WithTop.coe_one, add_assoc, one_add_one_eq_two]
      using hf_C
  simpa using hΦ.exists_variationalProjection ht₀_Ioo hr_pos (n + 1) h

end SuccStepWitness

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
