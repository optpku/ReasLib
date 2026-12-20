/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Integral.IntervalIntegral.StrongAverage
import ReasLib.MeasureTheory.Function.LpSpace.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory.Lp

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "X" => Lp ℝ 2 (μ.prod (volume : Measure E))

private theorem measurePreserving_spatialTranslate (v : E) :
    MeasurePreserving (fun p : Z × E => (p.1, p.2 + v)) (μ.prod volume) (μ.prod volume) :=
  (MeasurePreserving.id μ).prod (measurePreserving_add_right volume v)

def spatialTranslate (v : E) (u : X) : X :=
  compMeasurePreserving _ (measurePreserving_spatialTranslate v) u

theorem coeFn_spatialTranslate (v : E) (u : X) :
    spatialTranslate v u =ᵐ[μ.prod volume] fun p => u (p.1, p.2 + v) :=
  coeFn_compMeasurePreserving u (measurePreserving_spatialTranslate v)

@[simp] theorem norm_spatialTranslate (v : E) (u : X) : ‖spatialTranslate v u‖ = ‖u‖ :=
  norm_compMeasurePreserving u _

@[simp] theorem spatialTranslate_zero (u : X) : spatialTranslate 0 u = u := by
  simp only [spatialTranslate, add_zero, Prod.mk.eta]
  exact compMeasurePreserving_id_apply u

def spatialSteklovAverage (v : E) (h : ℝ) (u : X) : X :=
  h⁻¹ • ∫ r in (0 : ℝ)..h, spatialTranslate (r • v) u

theorem norm_spatialSteklovAverage_le (v : E) (h : ℝ) (u : X) :
    ‖spatialSteklovAverage v h u‖ ≤ ‖u‖ := by
  exact intervalIntegral.norm_inv_smul_integral_le h (norm_nonneg u)
    (fun r _ => (norm_spatialTranslate (r • v) u).le)

/-- Translation in the spatial variable, keeping the first factor fixed. -/
def spatialTranslateCLM (v : E) : X →L[ℝ] X :=
  (compMeasurePreservingₗᵢ ℝ _ (measurePreserving_spatialTranslate v)).toContinuousLinearMap

/-- Spatial averaging along a vector as a strong integral of translations. -/
def spatialSteklovAverageCLM (v : E) (h : ℝ) : X →L[ℝ] X :=
  ContinuousLinearMap.strongIntervalAverage (fun r => spatialTranslateCLM (r • v)) h

end MeasureTheory.Lp

namespace MeasureTheory.Lp

variable {d : ℕ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "X" => Lp ℝ 2 (μ.prod (volume : Measure E))

theorem continuous_spatialTranslate (u : X) : Continuous (fun v : E => spatialTranslate v u) := by
  let g : C(E, C(ℝ × E, ℝ × E)) := (ContinuousMap.mk
    (fun p : E × (ℝ × E) => (p.2.1, p.2.2 + p.1))
    ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).add continuous_fst))).curry
  exact continuous_const.compMeasurePreservingLp g.continuous
    (fun v => measurePreserving_spatialTranslate v) (by norm_num)

private theorem continuous_spatialTranslate_line (v : E) (u : X) :
    Continuous (fun r : ℝ => spatialTranslate (r • v) u) :=
  (continuous_spatialTranslate u).comp (continuous_id.smul continuous_const)

@[simp] theorem spatialSteklovAverageCLM_apply (v : E) (h : ℝ) (u : X) :
    spatialSteklovAverageCLM v h u = spatialSteklovAverage v h u :=
  ContinuousLinearMap.strongIntervalAverage_apply (fun r => spatialTranslateCLM (r • v)) h
    (fun y => (continuous_spatialTranslate_line v y).intervalIntegrable _ _) u

theorem tendsto_spatialSteklovAverage (v : E) (u : X) :
    Tendsto (fun h => spatialSteklovAverage v h u) (𝓝[≠] 0) (𝓝 u) := by
  have ht : Tendsto (fun h => spatialSteklovAverageCLM v h u) (𝓝[≠] 0)
      (𝓝 (spatialTranslate ((0 : ℝ) • v) u)) :=
    ContinuousLinearMap.tendsto_strongIntervalAverage_apply (fun r => spatialTranslateCLM (r • v))
      (continuous_spatialTranslate_line v) u
  simpa only [spatialSteklovAverageCLM_apply, zero_smul, spatialTranslate_zero] using ht

local notation "ν" => μ.prod (volume : Measure E)

theorem coeFn_spatialSteklovAverage (v : E) (h : ℝ) (u : X) :
    spatialSteklovAverage v h u =ᵐ[ν]
      fun z => h⁻¹ * ∫ r in (0 : ℝ)..h, u (z.1, z.2 + r • v) := by
  have heq := coeFn_intervalIntegral (g := fun (r : ℝ) (z : ℝ × E) => u (z.1, z.2 + r • v))
    ((continuous_spatialTranslate_line v u).intervalIntegrable 0 h)
    ((Lp.stronglyMeasurable u).comp_measurable ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).add (measurable_fst.smul_const v)))).aestronglyMeasurable
    (Eventually.of_forall fun r => coeFn_spatialTranslate (r • v) u)
  rw [spatialSteklovAverage]
  filter_upwards [coeFn_smul (h⁻¹) (∫ r in (0 : ℝ)..h, spatialTranslate (r • v) u),
    heq] with z hsmul hint
  rw [hsmul, Pi.smul_apply, hint, smul_eq_mul]

end MeasureTheory.Lp
