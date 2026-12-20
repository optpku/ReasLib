/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Lebesgue measure on the nonnegative half-line

The measure on the nonnegative reals is obtained by transporting Lebesgue measure
restricted to the nonnegative half-line. It is s-finite and assigns a half-open interval
its length.

Local finiteness of a product measure with this time marginal implies local finiteness
of the other marginal, using neighborhoods of positive finite time measure.
-/

public section

open scoped ENNReal Topology NNReal

noncomputable section

namespace MeasureTheory

/-- Lebesgue measure on `[0, ∞)` transported to `NNReal`. -/
@[expose]
def nnrealLebesgue : Measure NNReal :=
  Measure.map Real.toNNReal ((volume : Measure ℝ).restrict (Set.Ici (0 : ℝ)))

/-- Transported Lebesgue measure is s-finite on the nonnegative half-line. -/
instance nnrealLebesgue_sFinite : SFinite nnrealLebesgue := by
  unfold nnrealLebesgue
  infer_instance

/-- For `s ≤ t`, transported Lebesgue measure assigns the interval `(s, t]` mass `t - s`. -/
theorem nnrealLebesgue_Ioc (s t : NNReal) (hst : s ≤ t) :
    nnrealLebesgue (Set.Ioc s t) = ((t - s : NNReal) : ℝ≥0∞) := by
  have hpreimage :
      Real.toNNReal ⁻¹' Set.Ioc s t ∩ Set.Ici (0 : ℝ) = Set.Ioc (s : ℝ) t := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hx_mem, hx_nonneg⟩
      exact ⟨(Real.lt_toNNReal_iff_coe_lt).1 hx_mem.1,
        (Real.toNNReal_le_iff_le_coe).1 hx_mem.2⟩
    · intro hx
      refine ⟨⟨(Real.lt_toNNReal_iff_coe_lt).2 hx.1,
          (Real.toNNReal_le_iff_le_coe).2 hx.2⟩, ?_⟩
      -- every point in the transported interval is automatically nonnegative.
      exact le_trans s.2 (le_of_lt hx.1)
  -- rewrite the transported interval back to the real interval `(s, t]` and use
  -- the standard real volume formula there.
  rw [nnrealLebesgue, Measure.map_apply measurable_real_toNNReal measurableSet_Ioc]
  rw [Measure.restrict_apply (measurable_real_toNNReal measurableSet_Ioc), hpreimage,
    Real.volume_Ioc]
  rw [← NNReal.coe_sub hst]
  simp

/-- The time strip `(0, t]` has `nnrealLebesgue`-mass `t`. -/
theorem nnrealLebesgue_Ioc_zero_left (t : NNReal) :
    nnrealLebesgue (Set.Ioc (0 : NNReal) t) = (t : ℝ≥0∞) := by
  -- this is the special case `s = 0` of the interval-length formula.
  simpa using nnrealLebesgue_Ioc 0 t bot_le

/-- If `ν ⊗ λ` is locally finite on `NNReal × NNReal`, then `ν` is
already locally finite on `NNReal`. -/
theorem isLocallyFiniteMeasure_of_prod_nnrealLebesgue
    (ν : Measure NNReal) (hν : IsLocallyFiniteMeasure (ν.prod nnrealLebesgue)) :
    IsLocallyFiniteMeasure ν := by
  refine ⟨fun x ↦ ?_⟩
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one, ?_⟩
  have hcompact :
      IsCompact (Metric.closedBall x 1 ×ˢ Set.Icc (0 : NNReal) 1) := by
    exact (isCompact_closedBall x 1).prod isCompact_Icc
  have hfinite :
      (ν.prod nnrealLebesgue) (Metric.closedBall x 1 ×ˢ Set.Icc (0 : NNReal) 1) < ∞ := by
    exact @IsCompact.measure_lt_top _ _ _ _
      (@isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure _ _ _ _ hν) _ hcompact
  have hsubset :
      Metric.closedBall x 1 ×ˢ Set.Ioc (0 : NNReal) 1 ⊆
        Metric.closedBall x 1 ×ˢ Set.Icc (0 : NNReal) 1 := by
    intro z hz
    exact ⟨hz.1, ⟨le_of_lt hz.2.1, hz.2.2⟩⟩
  have hstrip :
      (ν.prod nnrealLebesgue) (Metric.closedBall x 1 ×ˢ Set.Ioc (0 : NNReal) 1) =
        ν (Metric.closedBall x 1) := by
    have hstrip' :
        (ν.prod nnrealLebesgue) (Metric.closedBall x 1 ×ˢ Set.Ioc (0 : NNReal) 1) =
          ν (Metric.closedBall x 1) * (1 : ℝ≥0∞) :=
      by
        simpa [nnrealLebesgue_Ioc_zero_left] using
          (Measure.prod_prod ν nnrealLebesgue (Metric.closedBall x 1) (Set.Ioc (0 : NNReal) 1))
    simpa using
      hstrip'
  -- the unit-time strip has Lebesgue mass `1`, so finite product mass on a
  -- compact space-time rectangle forces the spatial marginal to be locally finite.
  calc
    ν (Metric.closedBall x 1)
        = (ν.prod nnrealLebesgue) (Metric.closedBall x 1 ×ˢ Set.Ioc (0 : NNReal) 1) := hstrip.symm
    _ ≤ (ν.prod nnrealLebesgue) (Metric.closedBall x 1 ×ˢ Set.Icc (0 : NNReal) 1) :=
      measure_mono hsubset
    _ < ∞ := hfinite

end MeasureTheory
