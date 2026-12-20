/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.ODE.Uniqueness
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.FiniteOrder
import Mathlib.Analysis.ODE.Gronwall

noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable local instance variationalAugmentedEndNormedAddCommGroup :
    NormedAddCommGroup
      ((E × (E →L[ℝ] E)) →L[ℝ] (E × (E →L[ℝ] E))) :=
  ContinuousLinearMap.toNormedAddCommGroup

section OrbitEquality

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ}
  {Φ : E × ℝ → E}

omit [CompleteSpace E] in
/-- The original flow and the projected augmented flow agree for as long
as both are defined. Only the reference orbit needs a smooth vector field. -/
theorem IsLocalFlow.eqOn_fst_augmented
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    {R : ℝ≥0} {p₀ : E × (E →L[ℝ] E)} {l u : ℝ}
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ p₀ R l u aΦ)
    {x : E} {A : E →L[ℝ] E} (hx : x ∈ closedBall x₀ r) (hp : (x, A) ∈ closedBall p₀ R)
    {J : Set ℝ} (hJ : OrdConnected J) (ht₀ : t₀ ∈ J)
    (hs : J ⊆ Icc tmin tmax) (hs' : J ⊆ Icc l u)
    (hf : ∀ t ∈ J, ContDiffAt ℝ 1 (uncurry f) (t, Φ (x, t))) :
    EqOn (fun t => Φ (x, t)) (fun t => (aΦ ((x, A), t)).1) J := by
  have h : IsIntegralCurveOn (fun t => Φ (x, t)) f (Icc tmin tmax) := hΦ.hasDerivWithinAt x hx
  refine (h.mono hs).eqOn_of_contDiffAt_along
    ((haΦ.integralCurveOn_fst_augmented hp).mono hs') hJ ht₀ ?_ hf
  rw [hΦ.apply_initial _ hx, haΦ.apply_initial _ hp]

omit [CompleteSpace E] in
theorem orbit_eq_of_augmentedFlow_isLocalFlow
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {R_aug : ℝ≥0} {tmin_a tmax_a : ℝ}
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ (x₀, ContinuousLinearMap.id ℝ E) R_aug
      tmin_a tmax_a aΦ)
    {x : E} (hx_Φ : x ∈ closedBall x₀ (r : ℝ))
    (hx_a : (x, ContinuousLinearMap.id ℝ E) ∈ closedBall
      ((x₀, ContinuousLinearMap.id ℝ E) : E × (E →L[ℝ] E)) (R_aug : ℝ))
    (ht₀_Φ : t₀ ∈ Ioo tmin tmax) (ht₀_a : t₀ ∈ Ioo tmin_a tmax_a) :
    (fun s => Φ ⟨x, s⟩) =ᶠ[𝓝 t₀]
      (fun s => (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1) := by
  have h := hΦ.eqOn_fst_augmented haΦ hx_Φ hx_a
    (ordConnected_Icc.inter ordConnected_Icc) ⟨hΦ.t₀_mem_Icc, haΦ.t₀_mem_Icc⟩
    inter_subset_left inter_subset_right (fun _ _ => hf_C1.contDiffAt univ_mem)
  exact h.eventuallyEq_of_mem (inter_mem (Icc_mem_nhds ht₀_Φ.1 ht₀_Φ.2)
    (Icc_mem_nhds ht₀_a.1 ht₀_a.2))

end OrbitEquality

section SmoothnessInheritance

variable {f : ℝ → E → E} {x₀ : E} {t₀ : ℝ}

omit [CompleteSpace E] in
theorem contDiffOn_fromAugmentedFlow_inherits
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    {ρ_a ρ : ℝ≥0} {T_a T : ℝ}
    (hρ_le : (ρ : ℝ) ≤ (ρ_a : ℝ)) (hT_le : T ≤ T_a)
    (haΦ_C1 : ContDiffOn ℝ 1 aΦ
      ((ball ((x₀, ContinuousLinearMap.id ℝ E) : E × (E →L[ℝ] E))
          (ρ_a : ℝ)) ×ˢ Ioo (t₀ - T_a) (t₀ + T_a))) :
    ContDiffOn ℝ 1 (fromAugmentedFlow aΦ)
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  apply contDiffOn_fromAugmentedFlow (k := 1) haΦ_C1
  rintro ⟨x,t⟩ ⟨hx, ht⟩
  refine ⟨?_, Ioo_subset_Ioo (by linarith) (by linarith) ht⟩
  simpa only [mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
    (ball_subset_ball hρ_le hx)

end SmoothnessInheritance

section OrbitEqualityIcc

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ}
  {Φ : E × ℝ → E}

omit [CompleteSpace E] in
theorem orbit_eq_Icc_of_augmentedFlow_isLocalFlow
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {R_aug : ℝ≥0} {tmin_a tmax_a : ℝ}
    {aΦ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)}
    (haΦ : IsLocalFlow (augmentedVectorField f) t₀ (x₀, ContinuousLinearMap.id ℝ E) R_aug
      tmin_a tmax_a aΦ)
    {x : E} (hx_Φ : x ∈ closedBall x₀ (r : ℝ))
    (hx_a : (x, ContinuousLinearMap.id ℝ E) ∈ closedBall
      ((x₀, ContinuousLinearMap.id ℝ E) : E × (E →L[ℝ] E)) (R_aug : ℝ))
    {T : ℝ} (hT_sub_Φ : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    (hT_sub_a : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin_a tmax_a)
    (ht₀_Ioo : t₀ ∈ Ioo (t₀ - T) (t₀ + T))
    {r₀ : ℝ} {K : ℝ≥0}
    (h_Φ_in : ∀ t ∈ Ioo (t₀ - T) (t₀ + T), Φ ⟨x, t⟩ ∈ closedBall x₀ r₀)
    (h_a_in : ∀ t ∈ Ioo (t₀ - T) (t₀ + T),
      (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), t⟩).1 ∈ closedBall x₀ r₀)
    (h_lip : ∀ t ∈ Ioo (t₀ - T) (t₀ + T),
      LipschitzOnWith K (f t) (closedBall x₀ r₀)) :
    EqOn (fun s => Φ ⟨x, s⟩)
      (fun s => (aΦ ⟨(x, ContinuousLinearMap.id ℝ E), s⟩).1)
      (Icc (t₀ - T) (t₀ + T)) := by
  have h₁ : IsIntegralCurveOn (fun s => Φ (x, s)) f (Icc tmin tmax) :=
    hΦ.hasDerivWithinAt x hx_Φ
  have h₂ := (haΦ.integralCurveOn_fst_augmented hx_a).mono hT_sub_a
  refine ODE_solution_unique_of_mem_Icc (v := f) (s := fun _ => closedBall x₀ r₀)
    h_lip ht₀_Ioo (h₁.mono hT_sub_Φ).continuousOn
    (fun t ht => (h₁.mono hT_sub_Φ t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)) h_Φ_in h₂.continuousOn
    (fun t ht => (h₂ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) h_a_in ?_
  rw [hΦ.apply_initial _ hx_Φ, haΦ.apply_initial _ hx_a]

end OrbitEqualityIcc

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
