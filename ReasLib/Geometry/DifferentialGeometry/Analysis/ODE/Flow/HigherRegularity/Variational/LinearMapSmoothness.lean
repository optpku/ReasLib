/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.ZerothOrderExistence

noncomputable section

open Set Function Filter Metric
open scoped Topology NNReal ContDiff
open DifferentialGeometry.Analysis.ODE.Flow

namespace DifferentialGeometry.Analysis.ODE

theorem isVariationalFlowProjection_mono_box
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}
    {hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ}
    {T T' : ℝ} {ρ ρ' : ℝ≥0} {Y : E × ℝ → (E →L[ℝ] E)} {k : ℕ∞}
    (hY : IsVariationalFlowProjection hΦ T ρ Y k)
    (hT' : T' ≤ T) (hρ' : (ρ' : ℝ) ≤ (ρ : ℝ)) :
    IsVariationalFlowProjection hΦ T' ρ' Y k := by
  have hbox :
      (Metric.ball x₀ (ρ' : ℝ)) ×ˢ Set.Ioo (t₀ - T') (t₀ + T') ⊆
        (Metric.ball x₀ (ρ : ℝ)) ×ˢ Set.Ioo (t₀ - T) (t₀ + T) :=
    Set.prod_mono (Metric.ball_subset_ball hρ')
      (Set.Ioo_subset_Ioo (by linarith) (by linarith))
  exact
    { contDiffOn := hY.contDiffOn.mono hbox
      fderiv_eq := fun q hq => hY.fderiv_eq q (hbox hq) }

end DifferentialGeometry.Analysis.ODE

end
