/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
Source: https://github.com/abenenson/rellich-kondrachov
-/

module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Lᵖ maps for comparable measures

For an almost everywhere measurable map with pushforward bounded by a finite
multiple of the target measure, composition is a bounded linear map on `L^p`.
Its norm is at most one if the pushforward is bounded by the target measure.

This file packages a common pattern used in manifold analysis: if two measures are comparable
up to a scalar multiple (`ν ≤ c • μ` with `c ≠ ∞`), then any `L^p(μ)` function is also in `L^p(ν)`,
and the identity map induces a bounded linear operator `Lp E p μ →L[ℝ] Lp E p ν`.

If the measures are mutually comparable (`ν ≤ c₁ • μ` and `μ ≤ c₂ • ν`), we get a continuous linear
equivalence between `Lp` spaces, and compactness of operators can be transported across it.

-/

@[expose] public section

namespace MeasureTheory

open scoped ENNReal

namespace Lp

noncomputable section

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The identity on representatives as a linear map between comparable measures. -/
noncomputable def changeMeasureₗ {c : ℝ≥0∞} (hc : c ≠ ∞) (hν : ν ≤ c • μ) :
    Lp E p μ →ₗ[ℝ] Lp E p ν :=
  (LpToLpOfMeasureLeSMul hc hν).toLinearMap

section Pullback

variable {β : Type*} [MeasurableSpace β] {ρ : Measure β}
  {φ : β → α} (hφ : AEMeasurable φ ρ) {c : ℝ≥0∞}

include hφ

private lemma preserves_mk : MeasurePreserving (hφ.mk φ) ρ (ρ.map φ) :=
  ⟨hφ.measurable_mk, Measure.map_congr hφ.ae_eq_mk.symm⟩

/-- Pull back along an almost everywhere measurable map with bounded pushforward. -/
@[no_expose]
noncomputable def compOfMapLeSMul (hφ : AEMeasurable φ ρ) (hc : c ≠ ∞) (h : ρ.map φ ≤ c • μ) :
    Lp E p μ →L[ℝ] Lp E p ρ :=
  (compMeasurePreservingₗᵢ ℝ _ (preserves_mk hφ)).toContinuousLinearMap.comp
    (LpToLpOfMeasureLeSMul hc h)

lemma coeFn_compOfMapLeSMul (hc : c ≠ ∞) (h : ρ.map φ ≤ c • μ) (f : Lp E p μ) :
    compOfMapLeSMul hφ hc h f =ᵐ[ρ] f ∘ φ := by
  refine (coeFn_compMeasurePreserving (LpToLpOfMeasureLeSMul hc h f)
    (preserves_mk hφ)).trans ?_
  filter_upwards [Measure.tendsto_ae_map hφ (coeFn_LpToLpOfMeasureLeSMul hc h f),
    hφ.ae_eq_mk] with y hy he
  simp only [Function.comp_apply, ← he]
  exact hy

lemma norm_compOfMapLeSMul_le (hc : c ≠ ∞) (h : ρ.map φ ≤ c • μ) :
    ‖(compOfMapLeSMul hφ hc h : Lp E p μ →L[ℝ] Lp E p ρ)‖ ≤
      c.toReal ^ (1 / p).toReal := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  change ‖compMeasurePreserving _ (preserves_mk hφ) (LpToLpOfMeasureLeSMul hc h f)‖ ≤ _
  rw [norm_compMeasurePreserving]
  exact (LpToLpOfMeasureLeSMul hc h).le_of_opNorm_le (norm_LpToLpOfMeasureLeSMul_le hc h) f

end Pullback

set_option linter.unusedVariables false in
/-- The identity map as a continuous linear map `Lp E p μ →L[ℝ] Lp E p ν`
under the bound `ν ≤ c • μ`. The exponent hypothesis is retained for compatibility. -/
noncomputable def changeMeasureL {c : ℝ≥0∞} (hc : c ≠ ∞) (hν : ν ≤ c • μ) (hp : p ≠ ∞) :
    Lp E p μ →L[ℝ] Lp E p ν :=
  LpToLpOfMeasureLeSMul hc hν

lemma changeMeasureL_coeFn_ae_eq {c : ℝ≥0∞} (hc : c ≠ ∞) (hν : ν ≤ c • μ)
    (hp : p ≠ ∞) (f : Lp E p μ) :
    (changeMeasureL (E := E) (p := p) hc hν hp f : α → E) =ᵐ[ν] f :=
  coeFn_LpToLpOfMeasureLeSMul hc hν f

lemma changeMeasureL_congr {c : ℝ≥0∞} (hc₁ hc₂ : c ≠ ∞) (hν₁ hν₂ : ν ≤ c • μ) (hp₁ hp₂ : p ≠ ∞) :
    changeMeasureL (μ := μ) (ν := ν) (E := E) (p := p) hc₁ hν₁ hp₁ =
      changeMeasureL (μ := μ) (ν := ν) (E := E) (p := p) hc₂ hν₂ hp₂ := by
  refine ContinuousLinearMap.ext ?_
  intro f
  refine MeasureTheory.Lp.ext (μ := ν) (E := E) (p := p) ?_
  have h₁ :
      (changeMeasureL (μ := μ) (ν := ν) (E := E) (p := p) hc₁ hν₁ hp₁ f : α → E) =ᵐ[ν] f :=
    changeMeasureL_coeFn_ae_eq (μ := μ) (ν := ν) (E := E) (p := p) hc₁ hν₁ hp₁ f
  have h₂ :
      (changeMeasureL (μ := μ) (ν := ν) (E := E) (p := p) hc₂ hν₂ hp₂ f : α → E) =ᵐ[ν] f :=
    changeMeasureL_coeFn_ae_eq (μ := μ) (ν := ν) (E := E) (p := p) hc₂ hν₂ hp₂ f
  exact h₁.trans h₂.symm

/-!
## Mutual comparability: `Lp` equivalence

If we have *both* `ν ≤ c₁ • μ` and `μ ≤ c₂ • ν` (with finite constants), then the identity
map gives a continuous linear equivalence between the two `Lp` spaces.
-/

/-- If `ν ≤ c₁ • μ` and `μ ≤ c₂ • ν` (with `c₁, c₂ ≠ ∞`) and `p ≠ ∞`,
then the identity map induces a continuous linear equivalence
`Lp E p μ ≃L[ℝ] Lp E p ν`. -/
noncomputable def changeMeasureEquiv {c₁ c₂ : ℝ≥0∞} (hc₁ : c₁ ≠ ∞) (hc₂ : c₂ ≠ ∞)
    (hν : ν ≤ c₁ • μ) (hμ : μ ≤ c₂ • ν) (hp : p ≠ ∞) :
    Lp E p μ ≃L[ℝ] Lp E p ν := by
  classical
  let fwd : Lp E p μ →L[ℝ] Lp E p ν :=
    changeMeasureL (μ := μ) (ν := ν) (E := E) (p := p) hc₁ hν hp
  let bwd : Lp E p ν →L[ℝ] Lp E p μ :=
    changeMeasureL (μ := ν) (ν := μ) (E := E) (p := p) hc₂ hμ hp
  refine
    ContinuousLinearEquiv.equivOfInverse'
      (f₁ := fwd) (f₂ := bwd) ?_ ?_
  · apply ContinuousLinearMap.ext
    intro g
    apply Lp.ext
    exact (changeMeasureL_coeFn_ae_eq hc₁ hν hp (bwd g)).trans
      ((Measure.absolutelyContinuous_of_le_smul hν).ae_eq
        (changeMeasureL_coeFn_ae_eq hc₂ hμ hp g))
  · apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    exact (changeMeasureL_coeFn_ae_eq hc₂ hμ hp (fwd f)).trans
      ((Measure.absolutelyContinuous_of_le_smul hμ).ae_eq
        (changeMeasureL_coeFn_ae_eq hc₁ hν hp f))

lemma changeMeasureEquiv_coeFn_ae_eq {c₁ c₂ : ℝ≥0∞} (hc₁ : c₁ ≠ ∞) (hc₂ : c₂ ≠ ∞)
    (hν : ν ≤ c₁ • μ) (hμ : μ ≤ c₂ • ν) (hp : p ≠ ∞) (f : Lp E p μ) :
    (changeMeasureEquiv (μ := μ) (ν := ν) (E := E) (p := p)
      hc₁ hc₂ hν hμ hp f : α → E) =ᵐ[ν] f := by
  -- Unfold `changeMeasureEquiv` and use the defining `changeMeasureL` coherence lemma.
  classical
  -- The forward map is `changeMeasureL`; it is a.e. equal to the identity under `ν`.
  simp [changeMeasureEquiv,
    changeMeasureL_coeFn_ae_eq (μ := μ) (ν := ν) (E := E) (p := p) hc₁ hν hp]
/-!
## Compactness transport

Pre- and post-composition by continuous linear equivalences preserves compactness.
-/

lemma isCompactOperator_comp_continuousLinearEquiv_iff {F : Type*} [TopologicalSpace F]
    [AddCommMonoid F] [Module ℝ F] (e : Lp E p μ ≃L[ℝ] Lp E p ν) (T : Lp E p ν →L[ℝ] F) :
    IsCompactOperator (T.comp e.toContinuousLinearMap) ↔ IsCompactOperator T := by
  constructor
  · intro h
    have h' : IsCompactOperator ((T.comp e.toContinuousLinearMap) ∘ e.symm.toContinuousLinearMap) :=
      h.comp_clm (e.symm.toContinuousLinearMap)
    have hcomp : ((⇑T ∘ ⇑e) ∘ ⇑e.symm) = (⇑T : Lp E p ν → F) := by
      funext x
      simp [Function.comp]
    -- `h'` is stated in terms of coercions, so rewrite it to recover compactness of `T`.
    change IsCompactOperator ((⇑T ∘ ⇑e) ∘ ⇑e.symm) at h'
    rwa [hcomp] at h'
  · intro h
    exact h.comp_clm (e.toContinuousLinearMap)

end

end Lp

end MeasureTheory
