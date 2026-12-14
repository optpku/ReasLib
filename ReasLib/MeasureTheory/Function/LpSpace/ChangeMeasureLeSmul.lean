/-
Copyright (c) 2026 Adam Benenson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Benenson
-/

module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Lᵖ maps for comparable measures

Transfer `L^p` spaces across comparable measures.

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

omit [NormedSpace ℝ E] [Fact (1 ≤ p)] in
private lemma memLp_changeMeasure {c : ℝ≥0∞} (hc : c ≠ ∞) (hν : ν ≤ c • μ) (f : Lp E p μ) :
    MeasureTheory.MemLp (fun x : α => f x) p ν := by
  have hfμ : MeasureTheory.MemLp (fun x : α => f x) p μ := by
    simpa using (MeasureTheory.Lp.memLp f)
  exact
    MeasureTheory.MemLp.of_measure_le_smul
      (μ := μ) (μ' := ν) (p := p) (f := fun x : α => f x) hc hν hfμ

private noncomputable def changeMeasureFun {c : ℝ≥0∞} (hc : c ≠ ∞) (hν : ν ≤ c • μ) (f : Lp E p μ) :
    Lp E p ν :=
  (memLp_changeMeasure (μ := μ) (ν := ν) (p := p) hc hν f).toLp fun x : α => f x

omit [NormedSpace ℝ E] [Fact (1 ≤ p)] in
private lemma changeMeasureFun_coe {c : ℝ≥0∞} (hc : c ≠ ∞) (hν : ν ≤ c • μ) (f : Lp E p μ) :
    (changeMeasureFun (μ := μ) (ν := ν) (p := p) hc hν f : α → E) =ᵐ[ν] f := by
    simpa [changeMeasureFun] using
      (MeasureTheory.MemLp.coeFn_toLp (memLp_changeMeasure (μ := μ) (ν := ν) (p := p) hc hν f))

/-- The identity map as a linear map `Lp E p μ →ₗ[ℝ] Lp E p ν` under a measure bound `ν ≤ c • μ`. -/
@[no_expose]
noncomputable def changeMeasureₗ {c : ℝ≥0∞} (hc : c ≠ ∞) (hν : ν ≤ c • μ) :
    Lp E p μ →ₗ[ℝ] Lp E p ν where
  toFun := changeMeasureFun (μ := μ) (ν := ν) (p := p) hc hν
  map_add' f g := by
    apply Lp.ext
    have habs := Measure.absolutelyContinuous_of_le_smul hν
    filter_upwards [changeMeasureFun_coe hc hν (f + g), changeMeasureFun_coe hc hν f,
      changeMeasureFun_coe hc hν g, habs.ae_eq (Lp.coeFn_add f g),
      Lp.coeFn_add (changeMeasureFun hc hν f) (changeMeasureFun hc hν g)]
      with x hsum hf hg hsource htarget
    exact hsum.trans (by simpa only [Pi.add_apply, hf, hg, htarget] using hsource)
  map_smul' r f := by
    apply Lp.ext
    have habs := Measure.absolutelyContinuous_of_le_smul hν
    filter_upwards [changeMeasureFun_coe hc hν (r • f), changeMeasureFun_coe hc hν f,
      habs.ae_eq (Lp.coeFn_smul r f), Lp.coeFn_smul r (changeMeasureFun hc hν f)]
      with x hsmul hf hsource htarget
    exact hsmul.trans (by simpa only [RingHom.id_apply, Pi.smul_apply, hf, htarget] using hsource)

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
