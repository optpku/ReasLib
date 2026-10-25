/-
Copyright (c) 2024 Zichen Wang, Yifan Bai, Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Yifan Bai, Chenyi Li
-/
import ReasLib.Analysis.KurdykaLojasiewicz.Noncritical
import experiment.«optlib-merge».tests.DesingularizerRecovery
noncomputable section
open Filter Set Topology
namespace OptlibRecovery.KL
open OptlibRecovery.Frechet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {x : E}
def KL_point_with_reparameter (σ : E → ℝ) (u : E) (φ : ℝ → ℝ) : Prop :=
  ∃ η ∈ Ioi 0, ∃ s ∈ 𝓝 u, (φ ∈ desingularizing_function η) ∧ (∀ x ∈ s ∩
    {y ∈ active_domain σ | σ u < σ y ∧ σ y < σ u+η},
    deriv φ (σ x-σ u)*(EMetric.infEdist 0 (subdifferential σ x)).toReal ≥ 1)
def KL_point (f : E → ℝ) (u : E) : Prop :=
  ∃ η ∈ Ioi 0, ∃ s ∈ 𝓝 u, ∃ φ ∈ desingularizing_function η,
    ∀ x ∈ s ∩ {y | f u < f y ∧ f y < f u+η},
    ENNReal.ofReal (deriv φ (f x-f u))*EMetric.infEdist 0 (subdifferential f x) ≥ ENNReal.ofReal 1
def KL_function (f : E → ℝ) : Prop := ∀ u ∈ active_domain f, KL_point f u
def KL_property_with_regularization (f : E → ℝ) (u' : E) (φ : ℝ → ℝ) : Prop :=
  ∃ η ∈ Ioi 0, ∃ s ∈ 𝓝 u', (φ ∈ desingularizing_function η) ∧
    (∀ x ∈ s ∩ {y ∈ active_domain f | f u' < f y ∧ f y < f u'+η},
    (EMetric.infEdist 0 (subdifferential (fun u => φ (f u-f u')) x)).toReal ≥ 1)
lemma KL_point_iff_hasKLAt (f : E → ℝ) (u : E) :
    KL_point f u ↔ HasKLAt f (fun x => Metric.infEDist 0 (innerProductLimitingSubdifferentialAt f x)) u := by
  simp only [KL_point,HasKLAt,desingularizing_function_eq,mem_setOf_eq,
    subdifferential_eq,ENNReal.ofReal_one,EMetric.infEdist]
lemma edist_geq_const (h_noncrit : 0 ∉ subdifferential f x) :
    ∃ c > 0, ∀ u, ‖u-x‖+‖f u-f x‖ < c →
      EMetric.infEdist 0 (subdifferential f u) ≥ ENNReal.ofReal c := by
  simpa only [subdifferential_eq,EMetric.infEdist] using
    exists_pos_le_infEDist_innerProductLimitingSubdifferentialAt
      (by simpa only [subdifferential_eq] using h_noncrit)
theorem KL_property_at_noncritical_point (h_noncrit : 0 ∉ subdifferential f x) : KL_point f x :=
  (KL_point_iff_hasKLAt f x).mpr (hasKLAt_of_not_mem_innerProductLimitingSubdifferentialAt
    (by simpa only [subdifferential_eq] using h_noncrit))
end OptlibRecovery.KL
