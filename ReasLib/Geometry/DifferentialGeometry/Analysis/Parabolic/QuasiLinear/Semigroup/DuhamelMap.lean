/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.BoundedC0Semigroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

open Set Filter Topology MeasureTheory

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

noncomputable def duhamel (S : BoundedC0Semigroup X) (u₀ : X)
    (F : ℝ → X) (t : ℝ) : X :=
  S t u₀ + ∫ τ in (0 : ℝ)..t, S (t - τ) (F τ)

private noncomputable def duhamelKernelClipped (S : BoundedC0Semigroup X)
    (F : ℝ → X) (t τ : ℝ) : X :=
  S (max 0 (t - τ)) (F τ)

omit [CompleteSpace X] in
private lemma continuous_duhamelKernelClipped (S : BoundedC0Semigroup X)
    {F : ℝ → X} (hF : Continuous F) :
    Continuous (Function.uncurry (duhamelKernelClipped S F)) := by
  have h_inner : Continuous
      (fun p : ℝ × ℝ => (max 0 (p.1 - p.2), F p.2)) := by
    refine Continuous.prodMk ?_ (hF.comp continuous_snd)
    exact continuous_const.max (continuous_fst.sub continuous_snd)
  have h_maps : ∀ p : ℝ × ℝ,
      (max 0 (p.1 - p.2), F p.2) ∈ Set.Ici (0 : ℝ) ×ˢ Set.univ := by
    intro p
    exact ⟨Set.mem_Ici.mpr (le_max_left _ _), Set.mem_univ _⟩
  have h_comp :=
    (S.continuousOn_uncurry).comp_continuous h_inner h_maps
  exact h_comp

omit [CompleteSpace X] in
theorem duhamel_zero (S : BoundedC0Semigroup X) (u₀ : X) (F : ℝ → X) :
    duhamel S u₀ F 0 = u₀ := by
  unfold duhamel
  rw [intervalIntegral.integral_same, add_zero]
  rw [S.apply_zero]
  rfl

omit [CompleteSpace X] in
theorem duhamel_integrable_of_continuousOn (S : BoundedC0Semigroup X) {F : ℝ → X}
    {t : ℝ} (ht : 0 ≤ t) (hF : ContinuousOn F (Icc 0 t)) :
    IntervalIntegrable (fun τ => S (t - τ) (F τ)) volume 0 t :=
  ContinuousOn.intervalIntegrable_of_Icc ht (S.continuousOn_uncurry.comp
    ((continuousOn_const.sub continuousOn_id).prodMk hF)
    (fun _ hτ => ⟨sub_nonneg.mpr hτ.2, mem_univ _⟩))

omit [CompleteSpace X] in
theorem duhamel_integrable (S : BoundedC0Semigroup X) {F : ℝ → X}
    (hF : Continuous F) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun τ => S (t - τ) (F τ))
      MeasureTheory.volume 0 t := by
  exact duhamel_integrable_of_continuousOn S ht hF.continuousOn

omit [CompleteSpace X] in
theorem duhamel_continuousOn (S : BoundedC0Semigroup X) (u₀ : X)
    {F : ℝ → X} (hF : Continuous F) :
    ContinuousOn (duhamel S u₀ F) (Set.Ici 0) := by
  have h_first_cont : ContinuousOn (fun t : ℝ => S t u₀) (Set.Ici 0) :=
    S.continuousOn_apply u₀
  have h_clip_eq : ∀ t : ℝ, 0 ≤ t →
      duhamel S u₀ F t =
        S t u₀ +
          ∫ τ in (0 : ℝ)..t, duhamelKernelClipped S F t τ := by
    intro t ht
    unfold duhamel
    congr 1
    refine intervalIntegral.integral_congr ?_
    intro τ hτ
    rw [Set.uIcc_of_le ht] at hτ
    have h_nn : 0 ≤ t - τ := sub_nonneg.mpr hτ.2
    change S (t - τ) (F τ) = duhamelKernelClipped S F t τ
    unfold duhamelKernelClipped
    rw [max_eq_right h_nn]
  have h_int_cont :
      Continuous (fun t : ℝ =>
        ∫ τ in (0 : ℝ)..t, duhamelKernelClipped S F t τ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := MeasureTheory.volume) (a₀ := (0 : ℝ))
      (continuous_duhamelKernelClipped S hF) continuous_id
  intro t₀ ht₀
  have h_t₀_nn : 0 ≤ t₀ := Set.mem_Ici.mp ht₀
  have h_clipped_cont : ContinuousWithinAt
      (fun t : ℝ =>
        S t u₀ +
          ∫ τ in (0 : ℝ)..t, duhamelKernelClipped S F t τ)
      (Set.Ici 0) t₀ := by
    have h1 := h_first_cont t₀ ht₀
    have h2 : ContinuousWithinAt
        (fun t : ℝ =>
          ∫ τ in (0 : ℝ)..t, duhamelKernelClipped S F t τ)
        (Set.Ici 0) t₀ :=
      h_int_cont.continuousWithinAt
    exact h1.add h2
  apply h_clipped_cont.congr_of_eventuallyEq
  · rw [Filter.eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici (0 : ℝ), self_mem_nhdsWithin, ?_⟩
    intro t ht
    exact h_clip_eq t (Set.mem_Ici.mp ht)
  · exact h_clip_eq t₀ h_t₀_nn

/-- Positive times for which the entire integration interval lies in the forcing domain. -/
def duhamelDomain (U : Set ℝ) : Set ℝ := {t | 0 < t ∧ Icc 0 t ⊆ U}

theorem duhamelDomain_subset {U : Set ℝ} : duhamelDomain U ⊆ U :=
  fun _ ht => ht.2 (right_mem_Icc.mpr ht.1.le)

theorem Icc_subset_duhamelDomain {ε T : ℝ} {U : Set ℝ}
    (hε : 0 < ε) (hTU : Icc 0 T ⊆ U) : Icc ε T ⊆ duhamelDomain U :=
  fun _ ht => ⟨hε.trans_le ht.1, (Icc_subset_Icc_right ht.2).trans hTU⟩

theorem isOpen_duhamelDomain {U : Set ℝ} (hU : IsOpen U) : IsOpen (duhamelDomain U) := by
  refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hU.mem_nhds (duhamelDomain_subset ht))
  filter_upwards [Ioo_mem_nhds ht.1 hu] with s hs
  refine ⟨hs.1, fun x hx => ?_⟩
  rcases le_total x t with h | h
  · exact ht.2 ⟨hx.1, h⟩
  · exact hsub ⟨hl.trans_le h, hx.2.trans_lt hs.2⟩

namespace BoundedC0Semigroup

/-- The dual action on the functional is scalar multiplication by an exponential.
This is meaningful on a real Banach space without a choice of basis. -/
def IsEigenfunctional (S : BoundedC0Semigroup X) (ℓ : X →L[ℝ] ℝ) (a : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∀ v : X, ℓ (S s v) = Real.exp (-a * s) * ℓ v

namespace IsEigenfunctional

variable {S : BoundedC0Semigroup X} {ℓ : X →L[ℝ] ℝ} {a : ℝ}

theorem apply_duhamel (h : S.IsEigenfunctional ℓ a) (u₀ : X)
    {F : ℝ → X} {t : ℝ} (ht : 0 ≤ t) (hF : ContinuousOn F (Icc 0 t)) :
    ℓ (duhamel S u₀ F t) = Real.exp (-a * t) * ℓ u₀ +
      ∫ s in (0 : ℝ)..t, Real.exp (-a * (t - s)) * ℓ (F s) := by
  rw [duhamel, map_add, h t ht, ← ℓ.intervalIntegral_comp_comm
    (duhamel_integrable_of_continuousOn S ht hF)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  exact h _ (sub_nonneg.mpr hs.2) _

theorem apply_duhamel_factor (h : S.IsEigenfunctional ℓ a) (u₀ : X)
    {F : ℝ → X} {t : ℝ} (ht : 0 ≤ t) (hF : ContinuousOn F (Icc 0 t)) :
    ℓ (duhamel S u₀ F t) = Real.exp (-a * t) *
      (ℓ u₀ + ∫ s in (0 : ℝ)..t, Real.exp (a * s) * ℓ (F s)) := by
  rw [h.apply_duhamel u₀ ht hF, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [← mul_assoc, ← Real.exp_add, show -a * t + a * s = -a * (t - s) by ring]

/-- Each mode solves the scalar forced ODE, even for a forcing defined only on an open set. -/
theorem hasDerivAt_apply_duhamel (h : S.IsEigenfunctional ℓ a) (u₀ : X)
    {F : ℝ → X} {U : Set ℝ} (hU : IsOpen U) (hF : ContinuousOn F U)
    {t : ℝ} (ht : t ∈ duhamelDomain U) :
    HasDerivAt (fun s => ℓ (duhamel S u₀ F s)) (-a * ℓ (duhamel S u₀ F t) + ℓ (F t)) t := by
  let f := fun s => Real.exp (a * s) * ℓ (F s)
  have hc : ContinuousOn f U :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (ℓ.continuous.comp_continuousOn hF)
  have htU := duhamelDomain_subset ht
  have hi : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, f r) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable_of_Icc ht.1.le (hc.mono ht.2))
      (hc.stronglyMeasurableAtFilter hU t htU) (hc.continuousAt (hU.mem_nhds htU))
  have hd : HasDerivAt (fun s => -a * s) (-a) t := by
    simpa using (hasDerivAt_id (𝕜 := ℝ) t).const_mul (-a)
  have he : (fun s => ℓ (duhamel S u₀ F s)) =ᶠ[𝓝 t]
      fun s => Real.exp (-a * s) * (ℓ u₀ + ∫ r in (0 : ℝ)..s, f r) := by
    filter_upwards [(isOpen_duhamelDomain hU).mem_nhds ht] with s hs
    exact h.apply_duhamel_factor u₀ hs.1.le (hF.mono hs.2)
  have hp := (hd.exp.mul (hi.const_add (ℓ u₀))).congr_of_eventuallyEq he
  rw [h.apply_duhamel_factor u₀ ht.1.le (hF.mono ht.2)]
  convert hp using 1
  change -a * (_ * (_ + ∫ r in (0 : ℝ)..t, f r)) + ℓ (F t) =
    _ + Real.exp (-a * t) * (Real.exp (a * t) * ℓ (F t))
  rw [← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add, show -a * t + a * t = 0 by ring,
    Real.exp_zero, one_mul]
  ring

end IsEigenfunctional
end BoundedC0Semigroup

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
