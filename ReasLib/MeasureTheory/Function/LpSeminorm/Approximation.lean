/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.MeasureTheory.Function.LpSeminorm.Restriction
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Passing from compact support to Lᵖ convergence -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X}
  {p : ℝ≥0∞} {l : Filter ι}

/-- Uniform convergence with a common support of finite measure implies
convergence of every Lᵖ seminorm, including the essential supremum. -/
theorem TendstoUniformlyOn.tendsto_eLpNorm_sub
    {g : ι → X → F} {f : X → F} {K : Set X} (h : TendstoUniformlyOn g f l K)
    (hK : MeasurableSet K) (hμ : μ K ≠ ∞)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (g i - f) (μ.restrict K))
    (hs : ∀ᶠ i in l, ∀ x ∉ K, g i x = f x) :
    Tendsto (fun i => eLpNorm (g i - f) p μ) l (𝓝 0) := by
  have hfin := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr (ENNReal.toReal_nonneg (a := p))) hμ
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal r * μ K ^ p.toReal⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero, zero_mul] using ENNReal.Tendsto.mul_const
      (ENNReal.continuous_ofReal.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto (Or.inr hfin)
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨r, hr, hrε⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (ENNReal.tendsto_nhds_zero.mp ht ε hε)).exists
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h r hr, hm, hs] with i hi hi₁ hi₂
  rw [eLpNorm_eq_restrict_of_ae_zero_off (f := g i - f) hK.nullMeasurableSet
    (Eventually.of_forall fun x hx => sub_eq_zero.mpr (hi₂ x hx))]
  refine (eLpNorm_le_of_ae_enorm_bound (C := ENNReal.ofReal r) hi₁ ?_).trans ?_
  · filter_upwards [ae_restrict_mem hK] with x hx
    rw [Pi.sub_apply, ← ofReal_norm, ← dist_eq_norm, dist_comm]
    exact ENNReal.ofReal_le_ofReal (hi x hx).le
  · simpa only [Measure.restrict_apply_univ, smul_eq_mul] using hrε

namespace MeasureTheory

variable [TopologicalSpace X] [BorelSpace X] [NormalSpace X] [R1Space X]
  [NormedSpace ℝ F] [WeaklyLocallyCompactSpace X] [μ.Regular] {f : X → F}

/-- A uniform Lᵖ error estimate reduces a limit to continuous functions
with compact support. The estimates need only hold eventually. -/
theorem MemLp.tendsto_zero_of_dense (hf : MemLp f p μ) (hp : p ≠ ∞)
    {A : ι → (X → F) → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbound : ∀ᶠ i in l, ∀ g, MemLp g p μ →
      A i f ≤ C * eLpNorm (f - g) p μ + A i g)
    (hlim : ∀ g, Continuous g → HasCompactSupport g → MemLp g p μ →
      Tendsto (fun i => A i g) l (𝓝 0)) :
    Tendsto (fun i => A i f) l (𝓝 0) := by
  have hi : Tendsto id (𝓝[>] (0 : ℝ≥0∞)) (𝓝 0) := nhdsWithin_le_nhds
  have ht : Tendsto (fun r => C * r + r) (𝓝[>] (0 : ℝ≥0∞)) (𝓝 0) := by
    simpa only [id_eq, mul_zero, add_zero] using (ENNReal.Tendsto.const_mul hi (Or.inr hC)).add hi
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨r, hr, hrε⟩ := ((show ∀ᶠ r : ℝ≥0∞ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (ENNReal.tendsto_nhds_zero.mp ht ε hε)).exists
  obtain ⟨g, hgc, hfg, hg, hgm⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le hp
    (show 0 < r from hr).ne'
  filter_upwards [hbound, ENNReal.tendsto_nhds_zero.mp (hlim g hg hgc hgm) r hr] with i hi' hi''
  exact (hi' g hgm).trans ((add_le_add (mul_le_mul_right hfg _) hi'').trans hrε)

end MeasureTheory
