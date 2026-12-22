/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion
public import ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusJet
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedMap
import all ReasLib.Optimization.DFP.TwoPhaseControls.MixedExpansion.IndependentRadiusNormalForm
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Domain for the normalized raw projections

`mixedRawProjectionDomain` requires a nonzero radius, control magnitude below
one quarter, positive physical input and first-leg spectral factors, and a
nonzero first-leg low-gradient factor. Continuity at radius zero gives these
conditions on punctured neighborhoods, and compactness makes the radius bound
uniform over `parameterSet β B`. The first displacement denominator is also
positive on the projection domain.
-/

public section

noncomputable section

open Filter
open scoped EuclideanSpace Matrix Topology

namespace DFP.TwoLeg.Mixed

/-- The local domain on which both normalized raw steps have their canonical
    positive metric factors and a nonzero low-gradient factor. -/
@[expose]
def mixedRawProjectionDomain (θ : ℝ × ℝ × ℝ) (r : ℝ) : Prop :=
  r ≠ 0 ∧ |θ.1| < (1 / 4 : ℝ) ∧
    0 < (input θ r).2.1 ∧ 0 < (input θ r).2.2 ∧
    0 < (independentRadiusFirstSpectral (θ, r)).1 ∧
    0 < (independentRadiusFirstSpectral (θ, r)).2 ∧
    (independentRadiusFirstGradient (θ, r)).1 ≠ 0

/-- Near every bounded mixed parameter, either the radius is zero or all canonical
    raw-projection side conditions hold simultaneously. -/
lemma mixedRawProjectionDomain_eventually (β B : ℝ) (hβ_small : β < 1 / 4)
    {θ : ℝ × ℝ × ℝ} (hθ : θ ∈ parameterSet β B) :
    ∀ᶠ z in 𝓝 (θ, (0 : ℝ)), z.2 = 0 ∨ mixedRawProjectionDomain z.1 z.2 := by
  -- The parameter-set bound persists under a small perturbation of the base point.
  have hcontrol : |θ.1| < (1 / 4 : ℝ) :=
    parameterSetControlAbsLt β B hβ_small hθ
  have hstrip : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, (0 : ℝ)),
      |z.1.1| < (1 / 4 : ℝ) := by
    have hc : ContinuousAt
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ |z.1.1|) (θ, 0) := by
      fun_prop
    exact hc.eventually (Iio_mem_nhds hcontrol)
  -- Both physical input coordinates remain positive because their base values are two and one.
  have hinput : ContinuousAt
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ input z.1 z.2) (θ, 0) :=
    (input_uncurry_contDiffAt 0 θ).continuousAt
  have hpcont : ContinuousAt
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ (input z.1 z.2).2.1) (θ, 0) :=
    continuousAt_fst.comp (continuousAt_snd.comp hinput)
  have hhcont : ContinuousAt
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ (input z.1 z.2).2.2) (θ, 0) :=
    continuousAt_snd.comp (continuousAt_snd.comp hinput)
  have hp : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      0 < (input z.1 z.2).2.1 := by
    apply hpcont.eventually
    have hbase :
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ (input z.1 z.2).2.1) (θ, 0) = 2 := by
      change (input θ 0).2.1 = 2
      rw [mixedInput_zero]
    rw [hbase]
    exact Ioi_mem_nhds (by norm_num)
  have hh : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      0 < (input z.1 z.2).2.2 := by
    apply hhcont.eventually
    have hbase :
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦ (input z.1 z.2).2.2) (θ, 0) = 1 := by
      change (input θ 0).2.2 = 1
      rw [mixedInput_zero]
    rw [hbase]
    exact Ioi_mem_nhds (by norm_num)
  -- Analyticity of the normalized first-step factors keeps both spectral entries positive.
  have hspectral := (independentRadiusFirstSpectral_analyticAt θ).continuousAt
  have hlowCont : ContinuousAt
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
        (independentRadiusFirstSpectral z).1) (θ, 0) :=
    continuousAt_fst.comp hspectral
  have hhighCont : ContinuousAt
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
        (independentRadiusFirstSpectral z).2) (θ, 0) :=
    continuousAt_snd.comp hspectral
  have hlow : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      0 < (independentRadiusFirstSpectral z).1 := by
    apply hlowCont.eventually
    have hbase :
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
          (independentRadiusFirstSpectral z).1) (θ, 0) = 2 := by
      exact congrArg Prod.fst (independentRadiusFirstSpectral_zero θ)
    rw [hbase]
    exact Ioi_mem_nhds (by norm_num)
  have hhigh : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      0 < (independentRadiusFirstSpectral z).2 := by
    apply hhighCont.eventually
    have hbase :
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
          (independentRadiusFirstSpectral z).2) (θ, 0) = 1 := by
      exact congrArg Prod.snd (independentRadiusFirstSpectral_zero θ)
    rw [hbase]
    exact Ioi_mem_nhds (by norm_num)
  -- The normalized low-gradient factor stays nonzero around its unit base value.
  have hgradient := (independentRadiusFirstGradient_analyticAt θ).continuousAt
  have hgradientLow : ContinuousAt
      (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
        (independentRadiusFirstGradient z).1) (θ, 0) :=
    continuousAt_fst.comp hgradient
  have hnonzero : ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      (independentRadiusFirstGradient z).1 ≠ 0 := by
    have hbase :
        (fun z : (ℝ × ℝ × ℝ) × ℝ ↦
          (independentRadiusFirstGradient z).1) (θ, 0) = 1 := by
      simp only [independentRadiusFirstGradient_zero]
    have hnear : ∀ᶠ y : ℝ in 𝓝
        ((fun z : (ℝ × ℝ × ℝ) × ℝ ↦
          (independentRadiusFirstGradient z).1) (θ, 0)), y ≠ 0 := by
      simpa only [hbase] using eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)
    exact hgradientLow.eventually hnear
  -- Assemble the common certificate, retaining zero as the removable branch.
  filter_upwards [hstrip, hp, hh, hlow, hhigh, hnonzero]
    with z hzstrip hpz hhz hlowz hhighz hnonzeroz
  by_cases hr : z.2 = 0
  · exact Or.inl hr
  · exact Or.inr ⟨hr, hzstrip, hpz, hhz, hlowz, hhighz, hnonzeroz⟩

/-- A bounded mixed parameter set admits one common radius tube for the raw projection
    side conditions. -/
lemma mixedRawProjectionDomain_uniformTube
    (β B : ℝ) (hβ_small : β < 1 / 4) (_hB : 0 ≤ B) :
    ∃ δ₀ > 0, ∀ θ ∈ parameterSet β B, ∀ r : ℝ, |r| < δ₀ →
      r = 0 ∨ mixedRawProjectionDomain θ r := by
  -- Swap the product coordinates so the compactness lemma controls the radius.
  have hpointwise : ∀ θ ∈ parameterSet β B,
      ∀ᶠ z : ℝ × (ℝ × ℝ × ℝ) in 𝓝 (0, θ),
        z.1 = 0 ∨ mixedRawProjectionDomain z.2 z.1 := by
    intro θ hθ
    have hlocal := mixedRawProjectionDomain_eventually β B hβ_small hθ
    rw [nhds_swap]
    change ∀ᶠ z : (ℝ × ℝ × ℝ) × ℝ in 𝓝 (θ, 0),
      z.2 = 0 ∨ mixedRawProjectionDomain z.1 z.2
    exact hlocal
  obtain ⟨δ₀, hδ₀, htube⟩ :=
    IsCompact.exists_pos_forall_of_eventually_nhds_zero
      (X := ℝ) (Y := ℝ × ℝ × ℝ)
      (P := fun r θ ↦ r = 0 ∨ mixedRawProjectionDomain θ r)
      (parameterSet_isCompact β B) hpointwise
  refine ⟨δ₀, hδ₀, ?_⟩
  intro θ hθ r hr
  simpa only [Real.norm_eq_abs] using htube θ hθ r hr

/-- The first raw-step denominator is strictly positive on the punctured projection
    domain, so the first normalized displacement can be used without a removable
    denominator branch. -/
lemma mixedFirstDisplacement_denominator_pos
    {θ : ℝ × ℝ × ℝ} {r : ℝ}
    (hdomain : mixedRawProjectionDomain θ r) :
    0 < 1 + 2 * θ.1 * r + r ^ 2 := by
  rcases hdomain with ⟨_, hb, _, _, _, _, _⟩
  rcases (abs_lt.mp hb) with ⟨hbneg, hbpos⟩
  nlinarith [sq_nonneg (r + θ.1)]

end DFP.TwoLeg.Mixed
