/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Lp.ContinuousOn
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.LipschitzW1
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem lineDeriv_extension_ae_fderiv
    {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℝ} {C : ℝ≥0}
    (hg : LipschitzWith C g) (hfg : EqOn f g Ω) (i : Fin d) :
    (fun x => lineDeriv ℝ g x (EuclideanSpace.single i 1))
      =ᵐ[volume.restrict Ω]
        (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  filter_upwards [ae_restrict_mem hΩ.measurableSet,
    ae_mono Measure.restrict_le_self hg.ae_differentiableAt] with x hx hdx
  have hloc : f =ᶠ[𝓝 x] g := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hfg hy
  rw [hdx.lineDeriv_eq_fderiv, hloc.fderiv_eq]

theorem hasWeakPartialDeriv_fderiv_of_lipschitzOnWith
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} {C : ℝ≥0}
    (hf : LipschitzOnWith C f Ω) (i : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) f Ω := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  refine (hasWeakPart_of_lip (Omega := Ω) hg i).congr_ae ?_
    (lineDeriv_extension_ae_fderiv hΩ hg hfg i)
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  exact (hfg hx).symm

theorem memLp_top_fderiv_of_lipschitzOnWith
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} {C : ℝ≥0}
    (hf : LipschitzOnWith C f Ω) (i : Fin d) :
    MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) ∞
      (volume.restrict Ω) := by
  obtain ⟨g, hg, hfg⟩ := hf.extend_real
  exact (memLp_congr_ae (lineDeriv_extension_ae_fderiv hΩ hg hfg i)).mp
    (hg.memLp_lineDeriv (μ := volume.restrict Ω) (EuclideanSpace.single i 1))

theorem memLp_fderiv_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f)
    (p : ℝ≥0∞) (i : Fin d) :
    MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single i 1)) p
      (volume.restrict Ω) := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by
      simpa only [Measure.restrict_apply_univ] using
        (measure_mono (μ := (volume : Measure E))
          (subset_closure : Ω ⊆ closure Ω)).trans_lt hΩc.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hf.exists_lipschitzOnWith_of_compact hΩc
  exact (memLp_top_fderiv_of_lipschitzOnWith hΩ (hC.mono subset_closure) i).mono_exponent
    le_top

theorem memW1p_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f) (p : ℝ≥0∞) :
    DeGiorgi.MemW1p p f Ω := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by
      simpa only [Measure.restrict_apply_univ] using
        (measure_mono (μ := (volume : Measure E))
          (subset_closure : Ω ⊆ closure Ω)).trans_lt hΩc.measure_lt_top⟩
  refine ⟨(hf.continuousOn.memLp_top_of_subset_isCompact hΩc hΩ.measurableSet
    subset_closure).mono_exponent le_top, ?_⟩
  obtain ⟨C, hC⟩ := hf.exists_lipschitzOnWith_of_compact hΩc
  intro i
  exact ⟨fun x => fderiv ℝ f x (EuclideanSpace.single i 1),
    memLp_fderiv_of_locallyLipschitzOn hΩ hΩc hf p i,
    hasWeakPartialDeriv_fderiv_of_lipschitzOnWith hΩ (hC.mono subset_closure) i⟩

private theorem locallyLipschitzOn_exp_neg
    {s : Set E} {f : E → ℝ} (hf : LocallyLipschitzOn s f) :
    LocallyLipschitzOn s (fun x => Real.exp (-f x)) := by
  have hcont : ContDiff ℝ 1 (fun t : ℝ => Real.exp (-t)) := contDiff_id.neg.exp
  have he : LocallyLipschitz (fun t : ℝ => Real.exp (-t)) := hcont.locallyLipschitz
  apply locallyLipschitzOn_iff_restrict.mpr
  exact he.comp hf.restrict

private theorem fderiv_exp_neg_ae
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ} {C : ℝ≥0}
    (hf : LipschitzOnWith C f Ω) (i : Fin d) :
    (fun x => fderiv ℝ (fun y => Real.exp (-f y)) x (EuclideanSpace.single i 1))
      =ᵐ[volume.restrict Ω]
        (fun x => -Real.exp (-f x) * fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  filter_upwards [ae_restrict_mem hΩ.measurableSet,
    hf.ae_differentiableWithinAt (μ := volume) hΩ.measurableSet] with x hx hdx
  have hd : DifferentiableAt ℝ f x := hdx.differentiableAt (hΩ.mem_nhds hx)
  simpa only [Pi.neg_apply, smul_apply,
    neg_apply, smul_eq_mul, mul_neg, neg_mul] using
      congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
        hd.hasFDerivAt.neg.exp.fderiv

theorem hasWeakPartialDeriv_exp_neg_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f) (i : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => -Real.exp (-f x) * fderiv ℝ f x (EuclideanSpace.single i 1))
      (fun x => Real.exp (-f x)) Ω := by
  obtain ⟨C, hC⟩ := hf.exists_lipschitzOnWith_of_compact hΩc
  have he := locallyLipschitzOn_exp_neg hf
  obtain ⟨D, hD⟩ := he.exists_lipschitzOnWith_of_compact hΩc
  exact (hasWeakPartialDeriv_fderiv_of_lipschitzOnWith hΩ
    (hD.mono subset_closure) i).congr_ae (Filter.EventuallyEq.rfl)
      (fderiv_exp_neg_ae hΩ (hC.mono subset_closure) i)

theorem memLp_exp_neg_mul_fderiv_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f)
    (p : ℝ≥0∞) (i : Fin d) :
    MemLp
      (fun x => -Real.exp (-f x) * fderiv ℝ f x (EuclideanSpace.single i 1))
      p (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := hf.exists_lipschitzOnWith_of_compact hΩc
  exact (memLp_congr_ae (fderiv_exp_neg_ae hΩ (hC.mono subset_closure) i)).mp
    (memLp_fderiv_of_locallyLipschitzOn hΩ hΩc (locallyLipschitzOn_exp_neg hf) p i)

theorem memW1p_exp_neg_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f) (p : ℝ≥0∞) :
    DeGiorgi.MemW1p p (fun x => Real.exp (-f x)) Ω :=
  memW1p_of_locallyLipschitzOn hΩ hΩc (locallyLipschitzOn_exp_neg hf) p

end DifferentialGeometry.Analysis.Sobolev.Euclidean

open DifferentialGeometry.Analysis.Sobolev.Euclidean

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The gradient of a locally Lipschitz function of compact support is a
weak gradient in every exponent, including infinity. -/
noncomputable def MemW1pWitness.of_locallyLipschitz_hasCompactSupport
    {u : E → ℝ} (hu : LocallyLipschitz u) (hc : HasCompactSupport u)
    (p : ℝ≥0∞) {Ω : Set E} (hΩ : IsOpen Ω) : MemW1pWitness p u Ω := by
  have hC := (hu.exists_lipschitzWith_of_hasCompactSupport hc).choose_spec
  refine ⟨(hu.continuous.memLp_of_hasCompactSupport hc).restrict Ω, gradient u, ?_, ?_⟩
  · intro i
    simp only [gradient_apply_eq_fderiv_single]
    refine (memLp_top_fderiv_of_lipschitzOnWith hΩ hC.lipschitzOnWith i)
      |>.mono_exponent_of_measure_support_ne_top (s := tsupport u) ?_ hc.measure_lt_top.ne le_top
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ hx]
    rfl
  · intro i
    simp only [gradient_apply_eq_fderiv_single]
    exact hasWeakPartialDeriv_fderiv_of_lipschitzOnWith hΩ hC.lipschitzOnWith i

@[simp] theorem MemW1pWitness.of_locallyLipschitz_hasCompactSupport_weakGrad
    {u : E → ℝ} (hu : LocallyLipschitz u) (hc : HasCompactSupport u)
    (p : ℝ≥0∞) {Ω : Set E} (hΩ : IsOpen Ω) :
    (of_locallyLipschitz_hasCompactSupport hu hc p hΩ).weakGrad = gradient u := rfl

end DeGiorgi
