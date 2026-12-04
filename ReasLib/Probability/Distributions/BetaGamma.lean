/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/
module

public import ReasLib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The beta–gamma relationship

Splitting an independent unit-rate gamma variable of shape `a + b` in the
proportions `U` and `1 - U`, where `U` has beta law with shapes `a` and
`b`, gives independent unit-rate gamma variables of shapes `a` and `b`.
Conversely, the sum of such a gamma pair is independent of the ratio of
its first component to the sum. These laws follow from a change of variables
between the beta–gamma product law and the gamma product law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 15 and 24.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace ProbabilityTheory

/-- Under the canonical `beta × gamma` product source, the first
coordinate has the Beta law. -/
theorem betaGammaProdSource_fst_hasLaw
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    HasLaw Prod.fst (betaMeasure θ₁ θ₂)
      ((betaMeasure θ₁ θ₂).prod (gammaMeasure (θ₁ + θ₂) 1)) := by
  have : IsProbabilityMeasure (gammaMeasure (θ₁ + θ₂) 1) :=
    isProbabilityMeasure_gammaMeasure (add_pos hθ₁ hθ₂) zero_lt_one
  -- on a product source, the first projection preserves the first factor.
  exact
    (measurePreserving_fst
      (μ := betaMeasure θ₁ θ₂) (ν := gammaMeasure (θ₁ + θ₂) 1)).hasLaw

/-- Under the canonical `beta × gamma` product source, the second
coordinate has the Gamma law with shape `θ₁ + θ₂`. -/
theorem betaGammaProdSource_snd_hasLaw
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    HasLaw Prod.snd (gammaMeasure (θ₁ + θ₂) 1)
      ((betaMeasure θ₁ θ₂).prod (gammaMeasure (θ₁ + θ₂) 1)) := by
  have : IsProbabilityMeasure (betaMeasure θ₁ θ₂) := isProbabilityMeasureBeta hθ₁ hθ₂
  have : IsProbabilityMeasure (gammaMeasure (θ₁ + θ₂) 1) :=
    isProbabilityMeasure_gammaMeasure (add_pos hθ₁ hθ₂) zero_lt_one
  -- the second projection likewise preserves the second factor of the product law.
  exact
    (measurePreserving_snd
      (μ := betaMeasure θ₁ θ₂) (ν := gammaMeasure (θ₁ + θ₂) 1)).hasLaw

/-- The canonical Beta and Gamma coordinates are independent under
their product source measure. -/
theorem betaGammaProdSource_indepFun
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    IndepFun Prod.fst Prod.snd
      ((betaMeasure θ₁ θ₂).prod (gammaMeasure (θ₁ + θ₂) 1)) := by
  have : IsProbabilityMeasure (betaMeasure θ₁ θ₂) := isProbabilityMeasureBeta hθ₁ hθ₂
  have : IsProbabilityMeasure (gammaMeasure (θ₁ + θ₂) 1) :=
    isProbabilityMeasure_gammaMeasure (add_pos hθ₁ hθ₂) zero_lt_one
  -- product measures make the two coordinate projections independent.
  simpa using
    (indepFun_prod (μ := betaMeasure θ₁ θ₂) (ν := gammaMeasure (θ₁ + θ₂) 1)
      measurable_id measurable_id :
      IndepFun (fun p : ℝ × ℝ ↦ p.1) (fun p : ℝ × ℝ ↦ p.2)
        ((betaMeasure θ₁ θ₂).prod (gammaMeasure (θ₁ + θ₂) 1)))

/-- The Beta/Gamma splitting map
`(b, z) ↦ (bz, (1 - b)z)`. -/
private def betaGammaSplit (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * p.2, (1 - p.1) * p.2)

/-- The inverse ratio/sum map
`(x, y) ↦ (x / (x + y), x + y)`. -/
private def gammaPairRatioSum (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / (p.1 + p.2), p.1 + p.2)

/-- The open strip supporting the canonical `beta × gamma` source
measure. -/
private def betaGammaStrip : Set (ℝ × ℝ) :=
  Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi 0

/-- The open positive quadrant supporting the Gamma-pair target
measure. -/
private def gammaQuadrant : Set (ℝ × ℝ) :=
  Set.Ioi (0 : ℝ) ×ˢ Set.Ioi 0

/-- The ambient Lebesgue product measure on `ℝ × ℝ`. -/
private def planeMeasure : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod (volume : Measure ℝ)

/-- The raw `beta × gamma` density before restricting to the open
strip support. -/
private def betaGammaSourceDensity (θ₁ θ₂ : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  betaPDF θ₁ θ₂ p.1 * gammaPDF (θ₁ + θ₂) 1 p.2

/-- The raw Gamma-pair density before restricting to the positive
quadrant support. -/
private def gammaPairTargetDensity (θ₁ θ₂ : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  gammaPDF θ₁ 1 q.1 * gammaPDF θ₂ 1 q.2

/-- The Beta density is measurable as an `ℝ≥0∞`-valued function. -/
private lemma measurableBetaPDF (θ₁ θ₂ : ℝ) : Measurable (betaPDF θ₁ θ₂) := by
  -- `betaPDF` is the `ENNReal.ofReal` lift of the measurable real-valued pdf.
  simpa [betaPDF] using! ENNReal.measurable_ofReal.comp (measurable_betaPDFReal θ₁ θ₂)

/-- The unit-rate Gamma density is measurable as an
`ℝ≥0∞`-valued function. -/
private lemma measurableGammaPDFUnitRate (θ : ℝ) : Measurable (gammaPDF θ 1) := by
  -- `gammaPDF` is likewise the `ENNReal.ofReal` lift of the measurable real-valued
  -- Gamma density.
  simpa [gammaPDF] using! ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal θ 1)

/-- Applying the ratio/sum map after the Beta/Gamma split gives the identity on
`(0, 1) × (0, ∞)`. -/
private lemma gammaPairRatioSum_betaGammaSplit
    {p : ℝ × ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi 0) :
    gammaPairRatioSum (betaGammaSplit p) = p := by
  rcases hp with ⟨hp₁, hp₂⟩
  rcases hp₁ with ⟨hb0, hb1⟩
  have hz : 0 < p.2 := hp₂
  -- positive total mass lets the denominator cancel in the first coordinate.
  ext
  · dsimp [gammaPairRatioSum, betaGammaSplit]
    have hsum : p.1 * p.2 + (1 - p.1) * p.2 = p.2 := by
      ring
    rw [hsum, mul_div_cancel_right₀ p.1 hz.ne']
  · dsimp [gammaPairRatioSum, betaGammaSplit]
    ring

/-- Applying the Beta/Gamma split after the ratio/sum map gives the identity on
`(0, ∞) × (0, ∞)`. -/
private lemma betaGammaSplit_gammaPairRatioSum
    {q : ℝ × ℝ} (hq : q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi 0) :
    betaGammaSplit (gammaPairRatioSum q) = q := by
  rcases hq with ⟨hq₁, hq₂⟩
  have hsum : 0 < q.1 + q.2 := add_pos hq₁ hq₂
  -- positive Gamma coordinates make the rational inverse formulas well-defined.
  ext
  · dsimp [gammaPairRatioSum, betaGammaSplit]
    field_simp [hsum.ne']
  · dsimp [gammaPairRatioSum, betaGammaSplit]
    field_simp [hsum.ne']
    ring

/-- The second coordinate vanishes on a `planeMeasure`-null set. -/
private lemma ae_snd_ne_zero_plane : ∀ᵐ p : ℝ × ℝ ∂ planeMeasure, p.2 ≠ 0 := by
  -- the horizontal axis is Lebesgue-null, so it does not affect density rewrites.
  rw [planeMeasure, Measure.ae_prod_iff_ae_ae]
  · refine Filter.Eventually.of_forall ?_
    intro x
    rw [ae_iff]
    simp
  · exact measurable_snd (measurableSet_singleton 0).compl

/-- The first coordinate vanishes on a `planeMeasure`-null set. -/
private lemma ae_fst_ne_zero_plane : ∀ᵐ p : ℝ × ℝ ∂ planeMeasure, p.1 ≠ 0 := by
  -- the vertical axis is also Lebesgue-null, so the target density can be
  -- restricted to the open quadrant without changing the measure.
  change ∀ᵐ p : ℝ × ℝ ∂ ((volume : Measure ℝ).prod volume), p.1 ∈ ({0} : Set ℝ)ᶜ
  rw [Measure.ae_prod_iff_ae_ae (measurable_fst (measurableSet_singleton 0).compl)]
  have hzero : ∀ᵐ x ∂ (volume : Measure ℝ), x ∈ ({0} : Set ℝ)ᶜ := by
    rw [ae_iff]
    simp
  filter_upwards [hzero] with x hx
  exact Filter.Eventually.of_forall fun _ ↦ hx

/-- The canonical `beta × gamma` product law is one `withDensity`
measure over `planeMeasure`, with the support cut down to the open strip. -/
private lemma betaGammaProd_eq_withDensity_strip
    (θ₁ θ₂ : ℝ) :
    ((betaMeasure θ₁ θ₂).prod (gammaMeasure (θ₁ + θ₂) 1)) =
      planeMeasure.withDensity (Set.indicator betaGammaStrip (betaGammaSourceDensity θ₁ θ₂)) := by
  -- rewrite the product measure into one ambient `withDensity`, then remove the
  -- null boundary line `z = 0` and the already-zero Beta boundary outside `(0,1)`.
  rw [betaMeasure, gammaMeasure, planeMeasure,
    prod_withDensity (measurableBetaPDF θ₁ θ₂) (measurableGammaPDFUnitRate (θ₁ + θ₂))]
  apply withDensity_congr_ae
  filter_upwards [ae_snd_ne_zero_plane] with p hp2
  by_cases hmem : p ∈ betaGammaStrip
  · rw [Set.indicator_of_mem hmem]
    simp [betaGammaSourceDensity]
  · rw [Set.indicator_of_notMem hmem]
    rcases lt_or_gt_of_ne hp2 with hp2neg | hp2pos
    · -- on the negative half-line, the Gamma density already vanishes.
      simp [gammaPDF_of_neg hp2neg]
    · -- with `p.2 > 0`, being outside the strip means the Beta coordinate lies
      -- outside `(0,1)`, where the Beta density vanishes.
      by_cases hp1le : p.1 ≤ 0
      · simp [betaPDF_eq_zero_of_nonpos hp1le]
      · have hp1ge : 1 ≤ p.1 := by
          have hp10 : 0 < p.1 := lt_of_not_ge hp1le
          by_cases hp1lt : p.1 < 1
          · exfalso
            exact hmem ⟨⟨hp10, hp1lt⟩, hp2pos⟩
          · exact le_of_not_gt hp1lt
        simp [betaPDF_eq_zero_of_one_le hp1ge]

/-- The Gamma-pair product law is one `withDensity` measure over
`planeMeasure`, with the support cut down to the open quadrant. -/
private lemma gammaPairProd_eq_withDensity_quadrant
    (θ₁ θ₂ : ℝ) :
    ((gammaMeasure θ₁ 1).prod (gammaMeasure θ₂ 1)) =
      planeMeasure.withDensity (Set.indicator gammaQuadrant (gammaPairTargetDensity θ₁ θ₂)) := by
  -- after rewriting the product as one ambient `withDensity`, only the null axes
  -- remain to be removed from the Gamma support.
  rw [gammaMeasure, gammaMeasure, planeMeasure,
    prod_withDensity (measurableGammaPDFUnitRate θ₁) (measurableGammaPDFUnitRate θ₂)]
  apply withDensity_congr_ae
  filter_upwards [ae_fst_ne_zero_plane, ae_snd_ne_zero_plane] with q hq1 hq2
  by_cases hmem : q ∈ gammaQuadrant
  · rw [Set.indicator_of_mem hmem]
    simp [gammaPairTargetDensity]
  · rw [Set.indicator_of_notMem hmem]
    rcases lt_or_gt_of_ne hq1 with hq1neg | hq1pos
    · -- if the first coordinate is negative, the first Gamma density is zero.
      simp [gammaPDF_of_neg hq1neg]
    · -- otherwise the second coordinate must be negative, since both coordinates are
      -- nonzero and the point lies outside the open quadrant.
      rcases lt_or_gt_of_ne hq2 with hq2neg | hq2pos
      · simp [gammaPDF_of_neg hq2neg]
      · exfalso
        exact hmem ⟨hq1pos, hq2pos⟩

/-- The split map is injective on the open strip because
`gammaPairRatioSum` is a right inverse there. -/
private lemma betaGammaSplit_injOn_strip : Set.InjOn betaGammaSplit betaGammaStrip := by
  -- apply the explicit inverse `gammaPairRatioSum` to both sides of an equality on
  -- the strip.
  intro p hp q hq hpq
  calc
    p = gammaPairRatioSum (betaGammaSplit p) := by
      symm
      exact gammaPairRatioSum_betaGammaSplit hp
    _ = gammaPairRatioSum (betaGammaSplit q) := by rw [hpq]
    _ = q := gammaPairRatioSum_betaGammaSplit hq

/-- The split map sends the open strip exactly onto the positive
quadrant. -/
private lemma betaGammaSplit_image_strip : betaGammaSplit '' betaGammaStrip = gammaQuadrant := by
  -- positivity of both split coordinates gives the forward inclusion, and the
  -- explicit inverse `gammaPairRatioSum` gives the reverse inclusion.
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with ⟨⟨hb0, hb1⟩, hz⟩
    constructor
    · exact mul_pos hb0 hz
    · exact mul_pos (sub_pos.mpr hb1) hz
  · intro hq
    refine ⟨gammaPairRatioSum q, ?_, betaGammaSplit_gammaPairRatioSum hq⟩
    rcases hq with ⟨hq₁, hq₂⟩
    have hsum : 0 < q.1 + q.2 := add_pos hq₁ hq₂
    constructor
    · constructor
      · exact div_pos hq₁ hsum
      · have hlt : q.1 < q.1 + q.2 := lt_add_of_pos_right q.1 hq₂
        have hfrac :
            q.1 / (q.1 + q.2) < (q.1 + q.2) / (q.1 + q.2) :=
          div_lt_div_of_pos_right hlt hsum
        simpa [hsum.ne'] using! hfrac
    · exact hsum

/-- The explicit derivative of the split map. -/
private def betaGammaSplitFDeriv (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.prod
    (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (-(p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) + (1 - p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The split map has the expected derivative everywhere, hence in
particular on the open strip. -/
private lemma betaGammaSplit_hasFDerivAt (p : ℝ × ℝ) :
    HasFDerivAt betaGammaSplit (betaGammaSplitFDeriv p) p := by
  have hMul :
      HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * q.2)
        (p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    -- differentiate the first split coordinate `q₁ q₂` by the product rule.
    simpa [mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc] using!
      ((hasFDerivAt_fst (p := p)).mul (hasFDerivAt_snd (p := p)))
  have hOneMinus :
      HasFDerivAt (fun q : ℝ × ℝ ↦ 1 - q.1) (-ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    -- the affine factor `1 - q₁` differentiates to `-fst`.
    have hconst :
        HasFDerivAt (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (0 : (ℝ × ℝ) →L[ℝ] ℝ) p :=
      hasFDerivAt_const (1 : ℝ) p
    simpa using! hconst.sub (hasFDerivAt_fst (p := p))
  have hSecondRaw :
      HasFDerivAt (Prod.snd * fun q : ℝ × ℝ ↦ 1 - q.1)
        (-(p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) + (1 - p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    -- differentiate the second split coordinate `q₂ * (1 - q₁)` by the product
    -- rule in the spelling that Lean produces directly.
    simpa using ((hasFDerivAt_snd (p := p)).mul hOneMinus)
  have hPair :
      HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 * q.2, q.2 * (1 - q.1)))
        ((p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (-(p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
            (1 - p.1) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    hMul.prodMk hSecondRaw
  show HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 * q.2, (1 - q.1) * q.2)) (betaGammaSplitFDeriv p) p
  -- combine the two coordinate derivatives into the derivative of the pair-valued
  -- split map.
  simpa [betaGammaSplitFDeriv, mul_comm, neg_smul] using hPair

/-- The strip-restricted split map uses the same derivative, since the
ambient derivative already exists. -/
private lemma betaGammaSplit_hasFDerivWithinAt
    {p : ℝ × ℝ} (_hp : p ∈ betaGammaStrip) :
    HasFDerivWithinAt betaGammaSplit (betaGammaSplitFDeriv p) betaGammaStrip p := by
  -- once the ambient derivative is known, the within-derivative is immediate.
  exact (betaGammaSplit_hasFDerivAt p).hasFDerivWithinAt

/-- A fixed basis on `ℝ × ℝ` used to compute the Jacobian
determinant of the split derivative. -/
private def pairBasis : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)

/-- The derivative matrix of the split map in the standard pair basis
is the textbook `2 × 2` Jacobian matrix. -/
private lemma betaGammaSplitFDeriv_matrix (p : ℝ × ℝ) :
    LinearMap.toMatrix pairBasis pairBasis (betaGammaSplitFDeriv p).toLinearMap =
      !![p.2, p.1; -p.2, 1 - p.1] := by
  -- evaluate the derivative on the two basis vectors and read off the resulting
  -- matrix entries.
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, pairBasis, betaGammaSplitFDeriv, Pi.basisFun_repr,
      LinearEquiv.finTwoArrow]

/-- The Jacobian determinant of the split derivative is exactly the
second source coordinate. -/
private lemma betaGammaSplitFDeriv_det (p : ℝ × ℝ) :
    (betaGammaSplitFDeriv p).det = p.2 := by
  -- after expressing the derivative in the standard `2 × 2` matrix form, the
  -- determinant reduces to the elementary formula `z (1 - b) - b (-z) = z`.
  change LinearMap.det (betaGammaSplitFDeriv p).toLinearMap = p.2
  rw [← LinearMap.det_toMatrix pairBasis (betaGammaSplitFDeriv p).toLinearMap,
    betaGammaSplitFDeriv_matrix, Matrix.det_fin_two]
  simp
  ring_nf

/-- The split map is measurable because both coordinates are
built from measurable arithmetic operations. -/
private lemma measurable_betaGammaSplit : Measurable betaGammaSplit := by
  unfold betaGammaSplit
  fun_prop

/-- The strip support is measurable. -/
private lemma measurableSet_betaGammaStrip : MeasurableSet betaGammaStrip :=
  measurableSet_Ioo.prod measurableSet_Ioi

/-- The positive quadrant support is measurable. -/
private lemma measurableSet_gammaQuadrant : MeasurableSet gammaQuadrant :=
  measurableSet_Ioi.prod measurableSet_Ioi

/-- Points in the open strip are sent into the positive quadrant by
the split map. -/
private lemma betaGammaSplit_mem_quadrant
    {p : ℝ × ℝ} (hp : p ∈ betaGammaStrip) :
    betaGammaSplit p ∈ gammaQuadrant := by
  rcases hp with ⟨⟨hb0, hb1⟩, hz⟩
  -- both split coordinates are positive because `b ∈ (0, 1)` and `z > 0`.
  exact ⟨mul_pos hb0 hz, mul_pos (sub_pos.mpr hb1) hz⟩

/-- On the strip, the `beta × gamma` source density collapses to the
common Gamma-product normal form with the Beta constant already rewritten through `beta`. -/
private lemma betaGammaSourceDensity_eq_of_mem_strip
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {p : ℝ × ℝ} (hp : p ∈ betaGammaStrip) :
    betaGammaSourceDensity θ₁ θ₂ p =
      ENNReal.ofReal
        ((1 / (Real.Gamma θ₁ * Real.Gamma θ₂)) *
          p.1 ^ (θ₁ - 1) * (1 - p.1) ^ (θ₂ - 1) *
          p.2 ^ (θ₁ + θ₂ - 1) * Real.exp (-p.2)) := by
  rcases hp with ⟨⟨hb0, hb1⟩, hz⟩
  have hBeta_pos : 0 < beta θ₁ θ₂ := beta_pos hθ₁ hθ₂
  have hGammaSum_pos : 0 < Real.Gamma (θ₁ + θ₂) := Real.Gamma_pos_of_pos (add_pos hθ₁ hθ₂)
  have hGammaθ₁_ne : Real.Gamma θ₁ ≠ 0 := (Real.Gamma_pos_of_pos hθ₁).ne'
  have hGammaθ₂_ne : Real.Gamma θ₂ ≠ 0 := (Real.Gamma_pos_of_pos hθ₂).ne'
  have hGammaSum_ne : Real.Gamma (θ₁ + θ₂) ≠ 0 := hGammaSum_pos.ne'
  have hBeta_nonneg :
      0 ≤ (1 / beta θ₁ θ₂) * p.1 ^ (θ₁ - 1) * (1 - p.1) ^ (θ₂ - 1) := by
    have hInv_nonneg : 0 ≤ 1 / beta θ₁ θ₂ := by
      exact one_div_nonneg.mpr hBeta_pos.le
    have hPow_nonneg : 0 ≤ p.1 ^ (θ₁ - 1) := Real.rpow_nonneg (le_of_lt hb0) _
    have hPowOne_nonneg : 0 ≤ (1 - p.1) ^ (θ₂ - 1) := by
      exact Real.rpow_nonneg (sub_nonneg.mpr (le_of_lt hb1)) _
    exact mul_nonneg (mul_nonneg hInv_nonneg hPow_nonneg) hPowOne_nonneg
  have hGamma_nonneg :
      0 ≤ 1 ^ (θ₁ + θ₂) / Real.Gamma (θ₁ + θ₂) * p.2 ^ (θ₁ + θ₂ - 1) * Real.exp (-(1 * p.2)) := by
    have hInv_nonneg : 0 ≤ 1 ^ (θ₁ + θ₂) / Real.Gamma (θ₁ + θ₂) := by
      rw [Real.one_rpow]
      exact one_div_nonneg.mpr hGammaSum_pos.le
    have hPow_nonneg : 0 ≤ p.2 ^ (θ₁ + θ₂ - 1) := Real.rpow_nonneg (le_of_lt hz) _
    have hExp_nonneg : 0 ≤ Real.exp (-(1 * p.2)) := by positivity
    exact mul_nonneg (mul_nonneg hInv_nonneg hPow_nonneg) hExp_nonneg
  have hconst :
      (1 / beta θ₁ θ₂) * (1 ^ (θ₁ + θ₂) / Real.Gamma (θ₁ + θ₂)) =
        1 / (Real.Gamma θ₁ * Real.Gamma θ₂) := by
    -- the Beta normalization constant is already defined as the Gamma ratio.
    rw [beta, Real.one_rpow]
    field_simp [hGammaθ₁_ne, hGammaθ₂_ne, hGammaSum_ne]
  -- rewrite both densities on their positive support and then collapse the
  -- constants to the common Gamma-product normalization.
  rw [betaGammaSourceDensity, betaPDF_of_pos_lt_one hb0 hb1, gammaPDF_of_nonneg hz.le]
  rw [← ENNReal.ofReal_mul hBeta_nonneg]
  congr 1
  calc
    ((1 / beta θ₁ θ₂) * p.1 ^ (θ₁ - 1) * (1 - p.1) ^ (θ₂ - 1)) *
        (1 ^ (θ₁ + θ₂) / Real.Gamma (θ₁ + θ₂) * p.2 ^ (θ₁ + θ₂ - 1) *
          Real.exp (-(1 * p.2)))
      = ((1 / beta θ₁ θ₂) * (1 ^ (θ₁ + θ₂) / Real.Gamma (θ₁ + θ₂))) *
          p.1 ^ (θ₁ - 1) * (1 - p.1) ^ (θ₂ - 1) *
          p.2 ^ (θ₁ + θ₂ - 1) * Real.exp (-p.2) := by
            ring_nf
    _ = ((1 / (Real.Gamma θ₁ * Real.Gamma θ₂)) *
          p.1 ^ (θ₁ - 1) * (1 - p.1) ^ (θ₂ - 1) *
          p.2 ^ (θ₁ + θ₂ - 1) * Real.exp (-p.2)) := by
            rw [hconst]

/-- After composing with the split map, the target Gamma-pair density
has the expected strip normal form before the Jacobian factor is inserted. -/
private lemma gammaPairTargetDensity_split_eq_of_mem_strip
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁)
    {p : ℝ × ℝ} (hp : p ∈ betaGammaStrip) :
    gammaPairTargetDensity θ₁ θ₂ (betaGammaSplit p) =
      ENNReal.ofReal
        ((1 / (Real.Gamma θ₁ * Real.Gamma θ₂)) *
          p.1 ^ (θ₁ - 1) * (1 - p.1) ^ (θ₂ - 1) *
          p.2 ^ (θ₁ + θ₂ - 2) * Real.exp (-p.2)) := by
  rcases hp with ⟨⟨hb0, hb1⟩, hz⟩
  have hb_nonneg : 0 ≤ p.1 := le_of_lt hb0
  have h1b_nonneg : 0 ≤ 1 - p.1 := sub_nonneg.mpr (le_of_lt hb1)
  have hz_nonneg : 0 ≤ p.2 := le_of_lt hz
  have hfirst_nonneg :
      0 ≤ 1 ^ θ₁ / Real.Gamma θ₁ * (p.1 * p.2) ^ (θ₁ - 1) * Real.exp (-(1 * (p.1 * p.2))) := by
    have hInv_nonneg : 0 ≤ 1 ^ θ₁ / Real.Gamma θ₁ := by
      rw [Real.one_rpow]
      exact one_div_nonneg.mpr (Real.Gamma_pos_of_pos hθ₁).le
    have hPow_nonneg : 0 ≤ (p.1 * p.2) ^ (θ₁ - 1) := by positivity
    have hExp_nonneg : 0 ≤ Real.exp (-(1 * (p.1 * p.2))) := by positivity
    exact mul_nonneg (mul_nonneg hInv_nonneg hPow_nonneg) hExp_nonneg
  have hpow :
      p.2 ^ ((θ₁ - 1) + (θ₂ - 1)) = p.2 ^ (θ₁ + θ₂ - 2) := by
    congr 1
    ring
  have hexp :
      Real.exp (-(p.1 * p.2) + -((1 - p.1) * p.2)) = Real.exp (-p.2) := by
    congr 1
    ring
  -- rewrite both Gamma factors on the positive quadrant and factor the `b`, `1-b`,
  -- and `z` powers into the same normal form as the source density.
  change gammaPDF θ₁ 1 (p.1 * p.2) * gammaPDF θ₂ 1 ((1 - p.1) * p.2) =
    ENNReal.ofReal
      ((1 / (Real.Gamma θ₁ * Real.Gamma θ₂)) *
        p.1 ^ (θ₁ - 1) * (1 - p.1) ^ (θ₂ - 1) *
        p.2 ^ (θ₁ + θ₂ - 2) * Real.exp (-p.2))
  rw [gammaPDF_of_nonneg (show 0 ≤ p.1 * p.2 by positivity),
    gammaPDF_of_nonneg (show 0 ≤ (1 - p.1) * p.2 by positivity)]
  rw [← ENNReal.ofReal_mul hfirst_nonneg]
  congr 1
  calc
    (1 ^ θ₁ / Real.Gamma θ₁ * (p.1 * p.2) ^ (θ₁ - 1) * Real.exp (-(1 * (p.1 * p.2)))) *
        (1 ^ θ₂ / Real.Gamma θ₂ * ((1 - p.1) * p.2) ^ (θ₂ - 1) *
          Real.exp (-(1 * ((1 - p.1) * p.2))))
      = ((1 / Real.Gamma θ₁) * (p.1 ^ (θ₁ - 1) * p.2 ^ (θ₁ - 1)) *
            Real.exp (-(p.1 * p.2))) *
          ((1 / Real.Gamma θ₂) * ((1 - p.1) ^ (θ₂ - 1) * p.2 ^ (θ₂ - 1)) *
            Real.exp (-((1 - p.1) * p.2))) := by
              rw [Real.one_rpow, Real.one_rpow, Real.mul_rpow hb_nonneg hz_nonneg,
                Real.mul_rpow h1b_nonneg hz_nonneg]
              simp
    _ = ((1 / (Real.Gamma θ₁ * Real.Gamma θ₂)) *
          p.1 ^ (θ₁ - 1) * (1 - p.1) ^ (θ₂ - 1) *
          (p.2 ^ (θ₁ - 1) * p.2 ^ (θ₂ - 1)) *
          (Real.exp (-(p.1 * p.2)) * Real.exp (-((1 - p.1) * p.2)))) := by
            ring
    _ = ((1 / (Real.Gamma θ₁ * Real.Gamma θ₂)) *
          p.1 ^ (θ₁ - 1) * (1 - p.1) ^ (θ₂ - 1) *
          p.2 ^ ((θ₁ - 1) + (θ₂ - 1)) *
          Real.exp (-(p.1 * p.2) + -((1 - p.1) * p.2))) := by
            rw [← Real.rpow_add hz (θ₁ - 1) (θ₂ - 1), ← Real.exp_add]
    _ = ((1 / (Real.Gamma θ₁ * Real.Gamma θ₂)) *
          p.1 ^ (θ₁ - 1) * (1 - p.1) ^ (θ₂ - 1) *
          p.2 ^ (θ₁ + θ₂ - 2) * Real.exp (-p.2)) := by
            rw [hpow, hexp]

/-- On the strip, the Jacobian-weighted target density agrees exactly
with the source density. -/
private lemma betaGammaWeightedTarget_eq_source_of_mem_strip
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {p : ℝ × ℝ} (hp : p ∈ betaGammaStrip) :
    ENNReal.ofReal |(betaGammaSplitFDeriv p).det| *
        gammaPairTargetDensity θ₁ θ₂ (betaGammaSplit p) =
      betaGammaSourceDensity θ₁ θ₂ p := by
  have hp' := hp
  rcases hp with ⟨_, hz⟩
  have hz_nonneg : 0 ≤ p.2 := le_of_lt hz
  have hpow :
      p.2 * p.2 ^ (θ₁ + θ₂ - 2) = p.2 ^ (θ₁ + θ₂ - 1) := by
    calc
      p.2 * p.2 ^ (θ₁ + θ₂ - 2)
        = p.2 ^ (1 : ℝ) * p.2 ^ (θ₁ + θ₂ - 2) := by rw [Real.rpow_one]
      _ = p.2 ^ ((1 : ℝ) + (θ₁ + θ₂ - 2)) := by
            rw [← Real.rpow_add hz 1 (θ₁ + θ₂ - 2)]
      _ = p.2 ^ (θ₁ + θ₂ - 1) := by
            congr 1
            ring
  -- once the target density is in strip normal form, the Jacobian determinant adds
  -- the missing factor `z`, turning the target integrand into the source density.
  rw [gammaPairTargetDensity_split_eq_of_mem_strip θ₁ θ₂ hθ₁ hp',
    betaGammaSourceDensity_eq_of_mem_strip θ₁ θ₂ hθ₁ hθ₂ hp',
    betaGammaSplitFDeriv_det, abs_of_pos hz]
  rw [← ENNReal.ofReal_mul hz_nonneg]
  congr 1
  calc
    p.2 *
        ((1 / (Real.Gamma θ₁ * Real.Gamma θ₂)) *
          p.1 ^ (θ₁ - 1) * (1 - p.1) ^ (θ₂ - 1) *
          p.2 ^ (θ₁ + θ₂ - 2) * Real.exp (-p.2))
      = ((1 / (Real.Gamma θ₁ * Real.Gamma θ₂)) *
          p.1 ^ (θ₁ - 1) * (1 - p.1) ^ (θ₂ - 1) *
          (p.2 * p.2 ^ (θ₁ + θ₂ - 2)) * Real.exp (-p.2)) := by
            ring
    _ = ((1 / (Real.Gamma θ₁ * Real.Gamma θ₂)) *
          p.1 ^ (θ₁ - 1) * (1 - p.1) ^ (θ₂ - 1) *
          p.2 ^ (θ₁ + θ₂ - 1) * Real.exp (-p.2)) := by
            rw [hpow]

/-- For positive shapes θ₁ and θ₂, splitting a Beta proportion and an independent unit-rate
Gamma total of shape θ₁ + θ₂ by (b,z) ↦ (bz,(1-b)z) gives the product of the unit-rate
Gamma laws of shapes θ₁ and θ₂. -/
theorem map_betaGammaSplit_eq_prod_gamma
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    (((betaMeasure θ₁ θ₂).prod (gammaMeasure (θ₁ + θ₂) 1)).map
      (fun p : ℝ × ℝ ↦ (p.1 * p.2, (1 - p.1) * p.2))) =
      (gammaMeasure θ₁ 1).prod (gammaMeasure θ₂ 1) := by
  -- Apply the Jacobian formula on the strip where the split map is injective.
  have hchange :
      ∀ s : Set (ℝ × ℝ),
        ∫⁻ y in betaGammaSplit '' betaGammaStrip,
            Set.indicator s (gammaPairTargetDensity θ₁ θ₂) y ∂ planeMeasure
          = ∫⁻ x in betaGammaStrip,
              ENNReal.ofReal |(betaGammaSplitFDeriv x).det| *
                Set.indicator s (gammaPairTargetDensity θ₁ θ₂) (betaGammaSplit x)
              ∂ planeMeasure := by
    intro s
    simpa [planeMeasure] using
      MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
        (μ := ((volume : Measure ℝ).prod (volume : Measure ℝ))) (s := betaGammaStrip) (f := betaGammaSplit)
        (f' := betaGammaSplitFDeriv) measurableSet_betaGammaStrip
        (fun x hx ↦ betaGammaSplit_hasFDerivWithinAt hx) betaGammaSplit_injOn_strip
        (Set.indicator s (gammaPairTargetDensity θ₁ θ₂))
  -- rewrite both product measures as ambient `withDensity` measures, apply the
  -- Jacobian formula on the strip, and use the weighted density identity to match the source.
  rw [betaGammaProd_eq_withDensity_strip, gammaPairProd_eq_withDensity_quadrant]
  apply Measure.ext
  intro s hs
  change (Measure.map betaGammaSplit
      (planeMeasure.withDensity (Set.indicator betaGammaStrip (betaGammaSourceDensity θ₁ θ₂)))) s =
    (planeMeasure.withDensity (Set.indicator gammaQuadrant (gammaPairTargetDensity θ₁ θ₂))) s
  rw [Measure.map_apply measurable_betaGammaSplit hs, withDensity_apply _ (hs.preimage measurable_betaGammaSplit),
    withDensity_apply _ hs]
  calc
    ∫⁻ x in betaGammaSplit ⁻¹' s,
        Set.indicator betaGammaStrip (betaGammaSourceDensity θ₁ θ₂) x ∂ planeMeasure
      = ∫⁻ x in betaGammaStrip,
          ENNReal.ofReal |(betaGammaSplitFDeriv x).det| *
            Set.indicator s (gammaPairTargetDensity θ₁ θ₂) (betaGammaSplit x) ∂ planeMeasure := by
            rw [← lintegral_indicator (hs.preimage measurable_betaGammaSplit),
              ← lintegral_indicator measurableSet_betaGammaStrip]
            refine lintegral_congr_ae (Filter.Eventually.of_forall ?_)
            intro x
            by_cases hx : x ∈ betaGammaStrip
            · by_cases hxs : betaGammaSplit x ∈ s
              · simpa [hx, hxs] using
                  (betaGammaWeightedTarget_eq_source_of_mem_strip θ₁ θ₂ hθ₁ hθ₂ hx).symm
              · simp [hx, hxs]
            · simp [hx]
    _ = ∫⁻ y in gammaQuadrant, Set.indicator s (gammaPairTargetDensity θ₁ θ₂) y ∂ planeMeasure := by
          simpa [betaGammaSplit_image_strip] using (hchange s).symm
    _ = ∫⁻ y in s, Set.indicator gammaQuadrant (gammaPairTargetDensity θ₁ θ₂) y ∂ planeMeasure := by
          rw [← lintegral_indicator measurableSet_gammaQuadrant, ← lintegral_indicator hs]
          congr 1
          ext y
          by_cases hyq : y ∈ gammaQuadrant <;> by_cases hys : y ∈ s <;>
            simp [hyq, hys]

section

variable {Ω : Type*} [MeasurableSpace Ω]
variable (P : Measure Ω) {B Z : Ω → ℝ} {r s : ℝ}
variable (hr : 0 < r) (hs : 0 < s)
variable (hB : HasLaw B (betaMeasure r s) P)
variable (hZ : HasLaw Z (gammaMeasure (r + s) 1) P)
variable (hBZ : IndepFun B Z P)

include hr hs hB hZ hBZ

/-- For positive shapes `r` and `s`, splitting an independent Beta proportion `B` of shapes
`r, s` and unit-rate Gamma total `Z` of shape `r + s` gives the joint law of two independent
unit-rate Gamma variables of shapes `r` and `s`, in that order. -/
theorem hasLaw_betaGammaSplit :
    HasLaw (fun ω ↦ (B ω * Z ω, (1 - B ω) * Z ω))
      ((gammaMeasure r 1).prod (gammaMeasure s 1)) P := by
  have : IsProbabilityMeasure (betaMeasure r s) := isProbabilityMeasureBeta hr hs
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hSplit : HasLaw betaGammaSplit ((gammaMeasure r 1).prod (gammaMeasure s 1))
      ((betaMeasure r s).prod (gammaMeasure (r + s) 1)) :=
    ⟨measurable_betaGammaSplit.aemeasurable, map_betaGammaSplit_eq_prod_gamma r s hr hs⟩
  exact hSplit.fun_comp (hBZ.hasLaw_prod hB hZ)

/-- For positive shapes `r` and `s`, if the Beta proportion `B` of shapes `r, s` and the
unit-rate Gamma total `Z` of shape `r + s` are independent, then `B * Z` has the unit-rate
Gamma law of shape `r`. -/
theorem hasLaw_betaGammaSplit_fst :
    HasLaw (fun ω ↦ B ω * Z ω) (gammaMeasure r 1) P := by
  have : IsProbabilityMeasure (gammaMeasure s 1) := isProbabilityMeasure_gammaMeasure hs zero_lt_one
  exact (measurePreserving_fst (μ := gammaMeasure r 1) (ν := gammaMeasure s 1)).fun_comp_hasLaw
    (hasLaw_betaGammaSplit P hr hs hB hZ hBZ)

/-- For positive shapes `r` and `s`, if the Beta proportion `B` of shapes `r, s` and the
unit-rate Gamma total `Z` of shape `r + s` are independent, then `(1 - B) * Z` has the
unit-rate Gamma law of shape `s`. -/
theorem hasLaw_betaGammaSplit_snd :
    HasLaw (fun ω ↦ (1 - B ω) * Z ω) (gammaMeasure s 1) P := by
  have : IsProbabilityMeasure (gammaMeasure r 1) := isProbabilityMeasure_gammaMeasure hr zero_lt_one
  have : IsProbabilityMeasure (gammaMeasure s 1) := isProbabilityMeasure_gammaMeasure hs zero_lt_one
  exact (measurePreserving_snd (μ := gammaMeasure r 1) (ν := gammaMeasure s 1)).fun_comp_hasLaw
    (hasLaw_betaGammaSplit P hr hs hB hZ hBZ)

/-- For positive shapes `r` and `s`, an independent Beta proportion `B` of shapes `r, s`
and unit-rate Gamma total `Z` of shape `r + s` yield independent split coordinates
`B * Z` and `(1 - B) * Z`. -/
theorem indepFun_betaGammaSplit :
    IndepFun (fun ω ↦ B ω * Z ω) (fun ω ↦ (1 - B ω) * Z ω) P := by
  have : IsProbabilityMeasure (betaMeasure r s) := isProbabilityMeasureBeta hr hs
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  exact (indepFun_iff_hasLaw_prodMk_prod
    (hasLaw_betaGammaSplit_fst P hr hs hB hZ hBZ)
    (hasLaw_betaGammaSplit_snd P hr hs hB hZ hBZ)).2
      (hasLaw_betaGammaSplit P hr hs hB hZ hBZ)

end

/-- The ratio/sum map sends the independent Gamma pair to the
product `betaMeasure θ₁ θ₂ × gammaMeasure (θ₁ + θ₂) 1`. -/
theorem map_gammaPair_toRatioSum_eq_prod_beta_gamma
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    (((gammaMeasure θ₁ 1).prod (gammaMeasure θ₂ 1)).map
      (fun p : ℝ × ℝ ↦ (p.1 / (p.1 + p.2), p.1 + p.2))) =
      (betaMeasure θ₁ θ₂).prod (gammaMeasure (θ₁ + θ₂) 1) := by
  let betaGamma : Measure (ℝ × ℝ) := (betaMeasure θ₁ θ₂).prod (gammaMeasure (θ₁ + θ₂) 1)
  let gammaPair : Measure (ℝ × ℝ) := (gammaMeasure θ₁ 1).prod (gammaMeasure θ₂ 1)
  let split : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 * p.2, (1 - p.1) * p.2)
  let ratioSum : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 / (p.1 + p.2), p.1 + p.2)
  have : IsProbabilityMeasure (gammaMeasure (θ₁ + θ₂) 1) :=
    isProbabilityMeasure_gammaMeasure (add_pos hθ₁ hθ₂) zero_lt_one
  have hsplit_meas : Measurable split := by
    -- the split map is built from measurable arithmetic operations.
    fun_prop
  have hratioSum_meas : Measurable ratioSum := by
    -- the ratio/sum map is likewise measurable on `ℝ × ℝ`.
    fun_prop
  have hratio_split :
      (fun p : ℝ × ℝ ↦ ratioSum (split p)) =ᵐ[betaGamma] fun p ↦ p := by
    have hpos :
        ∀ᵐ z ∂ gammaMeasure (θ₁ + θ₂) 1, 0 < z :=
      ae_pos_gammaMeasure_unitRate (θ₁ + θ₂) (add_pos hθ₁ hθ₂)
    have hMeas :
        MeasurableSet {p : ℝ × ℝ | ratioSum (split p) = p} := by
      exact measurableSet_eq_fun (hratioSum_meas.comp hsplit_meas) measurable_id
    change ∀ᵐ p ∂ betaGamma, ratioSum (split p) = p
    rw [Measure.ae_prod_iff_ae_ae hMeas]
    refine Filter.Eventually.of_forall ?_
    intro b
    filter_upwards [hpos] with z hz
    -- when the Gamma coordinate is strictly positive, `ratioSum` is a right
    -- inverse to the split map.
    ext
    · dsimp [ratioSum, split]
      have hzsum : b * z + (1 - b) * z = z := by
        ring
      rw [hzsum, mul_div_cancel_right₀ b hz.ne']
    · dsimp [ratioSum, split]
      ring
  -- rewrite the Gamma pair measure through the split pushforward and then compose
  -- with the almost-sure inverse relation on the Beta/Gamma source.
  calc
    gammaPair.map ratioSum = (betaGamma.map split).map ratioSum := by
      rw [map_betaGammaSplit_eq_prod_gamma θ₁ θ₂ hθ₁ hθ₂]
    _ = betaGamma.map (ratioSum ∘ split) := by
      rw [Measure.map_map hratioSum_meas hsplit_meas]
    _ = betaGamma.map id := by
      simpa [Function.comp] using! (Measure.map_congr hratio_split :
        Measure.map (fun p : ℝ × ℝ ↦ ratioSum (split p)) betaGamma = Measure.map id betaGamma)
    _ = betaGamma := by
      simp

end ProbabilityTheory
