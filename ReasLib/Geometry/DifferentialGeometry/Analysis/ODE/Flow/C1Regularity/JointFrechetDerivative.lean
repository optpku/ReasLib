/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Calculus.FDeriv.Prod
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.C1Regularity.FrechetDerivative

noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section MainTheorem

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}


omit [CompleteSpace E] in
/-- The time derivative of a local flow is prescribed by the equation.
Joint differentiability at an interior point therefore reduces to
differentiability of the spatial slice there. -/
theorem IsLocalFlow.hasFDerivAt_of_space
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ) {x : E} {t : ℝ} {D : E →L[ℝ] E}
    (hx : closedBall x₀ (r : ℝ) ∈ 𝓝 x) (ht : Icc tmin tmax ∈ 𝓝 t)
    (hf : ContinuousAt (uncurry f) (t, Φ (x, t)))
    (hd : HasFDerivAt (fun y => Φ (y, t)) D x) :
    HasFDerivAt Φ (D.coprod (ContinuousLinearMap.toSpanSingleton ℝ (f t (Φ (x, t))))) (x, t) := by
  have hc := hΦ.continuousOn.continuousAt (prod_mem_nhds hx ht)
  refine HasFDerivAt.coprod_of_hasDerivAt_snd (v := fun p => f p.2 (Φ p)) hd ?_
    (hf.comp (x := (x, t)) (f := fun p : E × ℝ => (p.2, Φ p)) (continuousAt_snd.prodMk hc))
  have hn : ∀ᶠ p : E × ℝ in 𝓝 (x, t), Icc tmin tmax ∈ 𝓝 p.2 :=
    (continuous_snd.tendsto (x, t)).eventually (eventually_eventually_nhds.mpr (eventually_mem_set.mpr ht))
  filter_upwards [prod_mem_nhds hx ht, hn] with p hp hn'
  exact (hΦ.hasDerivWithinAt p.1 hp.1 p.2 hp.2).hasDerivAt hn'

theorem hasFDerivAt_flow_jointly_of_isLocalFlow
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    (hA_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (Φ ⟨x₀, τ⟩)‖ ≤ M)
    (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) :
    HasFDerivAt Φ
      (((variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x₀, s⟩) (t₀ := t₀)
            hT hM hMT
            ((hΦ.continuousOn_fderiv_along_orbit hf_C1 x₀
              (Metric.mem_closedBall_self (le_of_lt (by exact_mod_cast hr)))).mono hsub)
            hA_bd (Ioo_subset_Icc_self ht))).coprod
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ ⟨x₀, t⟩))))
      (x₀, t) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  exact hΦ.hasFDerivAt_of_space (closedBall_mem_nhds _ hr')
    (mem_of_superset (Icc_mem_nhds ht.1 ht.2) hsub)
    (hf_C1.continuousOn.continuousAt univ_mem)
    (hasFDerivAt_flow_at_initial_of_isLocalFlow hΦ hf_C1 hT hM hMT hsub hA_bd hr
      (Ioo_subset_Icc_self ht))

end MainTheorem

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
