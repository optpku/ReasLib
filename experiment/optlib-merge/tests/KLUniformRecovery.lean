/-
Copyright (c) 2024 Zichen Wang, Yifan Bai, Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Yifan Bai, Chenyi Li
-/
import ReasLib.Analysis.KurdykaLojasiewicz.Uniform
import experiment.«optlib-merge».tests.KLNoncriticalRecovery
noncomputable section
open Set Topology
namespace OptlibRecovery.KL
open OptlibRecovery.Frechet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem uniformized_KL_property {f : E → ℝ} {Ω : Set E} (h_compact : IsCompact Ω)
    (h_Ω1 : ∀ x ∈ Ω, KL_point f x) (h_Ω2 : is_constant_on f Ω) :
    ∃ ε ∈ Ioi 0, ∃ η ∈ Ioi 0, ∃ φ ∈ desingularizing_function η, ∀ u ∈ Ω, ∀ x ∈
      {y : E | (EMetric.infEdist y Ω).toReal < ε} ∩ {y | f u < f y ∧ f y < f u+η},
      ENNReal.ofReal (deriv φ (f x-f u))*EMetric.infEdist 0 (subdifferential f x) ≥ 1 := by
  obtain ⟨ε,hε,η,hη,φ,hφ,hall⟩ := h_compact.exists_uniform_kl_inequality
    (fun x hx => (KL_point_iff_hasKLAt f x).mp (h_Ω1 x hx)) h_Ω2
  refine ⟨ε,hε,η,hη,φ,hφ,?_⟩
  intro u hu x hx
  have hxε : x ∈ Metric.thickening ε Ω :=
    (Metric.mem_thickening_iff_infDist_lt ⟨u,hu⟩).mpr hx.1
  simpa only [subdifferential_eq,EMetric.infEdist] using hall u hu x ⟨hxε,hx.2⟩
end OptlibRecovery.KL
