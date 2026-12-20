/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.LargeDeviations.Varadhan
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# Large deviations under exponential tilting

Exponential tilting reweights `μ_ε` by `exp (φ / ε)` and normalizes to a
probability measure. If the original family satisfies a large deviations principle
with good rate `I`, a continuous potential with integrable weights and negligible
upper exponential tails preserves the principle. The new rate at `x` is the gap
between the supremum of `φ - I` and its value at `x`. The proof uses Varadhan's
lemma to identify the logarithmic limit of the normalizing factor.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 23.
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal Topology Pointwise

noncomputable section

universe u

namespace ProbabilityTheory

variable {E : Type u}

/-- The tilted rate at `x` is the extended-real gap between the global supremum
of `φ - I` and its value at `x`, converted to `ℝ≥0∞`. -/
@[expose] def tiltedRateFunction (I : E → ENNReal) (φ : E → ℝ) : E → ENNReal :=
  fun x ↦
    (sSup (Set.range fun z : E ↦ ((φ z : EReal) - (I z : EReal))) -
      (((φ x : EReal) - (I x : EReal)))).toENNReal

/-- The tilted rate is given pointwise by the shifted supremum
`sup_z (φ z - I z) - (φ x - I x)` in `EReal`, converted by `EReal.toENNReal`. -/
theorem tiltedRateFunction_def (I : E → ENNReal) (φ : E → ℝ) (x : E) :
    tiltedRateFunction I φ x =
      (sSup (Set.range fun z : E ↦ ((φ z : EReal) - (I z : EReal))) -
        (((φ x : EReal) - (I x : EReal)))).toENNReal := by
  -- Proof comment: `tiltedRateFunction` was defined by exactly this shifted-supremum formula.
  rfl

/-- For each `ε > 0`, tilt `μ ε` by the exponential weight `exp (φ / ε)` and normalize it
to a probability measure, using integrability of the weight. -/
@[expose] def tiltedProbabilityMeasureFamily [MeasurableSpace E]
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ)
    (h_integrable :
      ∀ ε : PositiveParameter, Integrable (fun x ↦ Real.exp (φ x / (ε : ℝ))) (μ ε : Measure E)) :
    PositiveProbabilityFamily E :=
  fun ε ↦
    ⟨(μ ε : Measure E).tilted (fun x ↦ φ x / (ε : ℝ)),
      MeasureTheory.isProbabilityMeasure_tilted (h_integrable ε)⟩

/-- The underlying measure at index `ε` is the exponential tilt of `μ ε` by
the potential `φ / ε`. -/
theorem tiltedProbabilityMeasureFamily_apply [MeasurableSpace E]
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ)
    (h_integrable :
      ∀ ε : PositiveParameter, Integrable (fun x ↦ Real.exp (φ x / (ε : ℝ))) (μ ε : Measure E))
    (ε : PositiveParameter) :
    (tiltedProbabilityMeasureFamily μ φ h_integrable ε : Measure E) =
      (μ ε : Measure E).tilted (fun x ↦ φ x / (ε : ℝ)) := rfl

/-- The scaled logarithmic mass of a set under the tilted family is the
restricted Laplace exponent minus the common normalizing constant. -/
private theorem tiltedScaledLogMass_eq_restrictedLaplaceExponent_sub_normalizer [MeasurableSpace E]
    (μ : PositiveProbabilityFamily E) (φ : E → ℝ)
    (h_integrable :
      ∀ ε : PositiveParameter, Integrable (fun x ↦ Real.exp (φ x / (ε : ℝ))) (μ ε : Measure E))
    (s : Set E) (ε : PositiveParameter) :
    scaledLogMassAlong
        (fun ε ↦ (tiltedProbabilityMeasureFamily μ φ h_integrable ε : Measure E)) id s ε =
      ((ε : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict s)) -
        ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε) := by
  let numerator : ℝ≥0∞ :=
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict s)
  have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
    exact_mod_cast le_of_lt ε.2
  have hNormalizerPos :
      0 < ∫ x, Real.exp (φ x / (ε : ℝ)) ∂(μ ε : Measure E) := by
    -- Proof comment: the exponential weight is strictly positive everywhere, so its integral is
    -- strictly positive as soon as the function is integrable.
    exact MeasureTheory.integral_exp_pos (h_integrable ε)
  have hNormalizerEq :
      ENNReal.ofReal (∫ x, Real.exp (φ x / (ε : ℝ)) ∂(μ ε : Measure E)) =
        varadhanLaplaceFunctional μ φ ε := by
    -- Proof comment: the Laplace functional is precisely the `lintegral` version of the
    -- same exponential integral.
    rw [varadhanLaplaceFunctional_def]
    exact ofReal_integral_eq_lintegral_ofReal (h_integrable ε) (ae_of_all _ fun _ ↦ by positivity)
  have hMass :
      (tiltedProbabilityMeasureFamily μ φ h_integrable ε : Measure E) s =
        numerator * (varadhanLaplaceFunctional μ φ ε)⁻¹ := by
    -- Proof comment: `Measure.tilted_apply` rewrites the tilted mass as a restricted integral of
    -- the exponential density divided by the common normalizer, and the constant denominator then
    -- factors out of the restricted integral.
    have hIntegrand :
        (fun a : E ↦
          ENNReal.ofReal
            (Real.exp (φ a / (ε : ℝ)) / ∫ x, Real.exp (φ x / (ε : ℝ)) ∂(μ ε : Measure E))) =
          fun a : E ↦
            ENNReal.ofReal (Real.exp (φ a / (ε : ℝ))) *
              (ENNReal.ofReal (∫ x, Real.exp (φ x / (ε : ℝ)) ∂(μ ε : Measure E)))⁻¹ := by
      funext a
      rw [ENNReal.ofReal_div_of_pos hNormalizerPos, div_eq_mul_inv]
    rw [tiltedProbabilityMeasureFamily_apply, tilted_apply]
    simp_rw [hIntegrand]
    rw [lintegral_mul_const'' _ (((h_integrable ε).1.aemeasurable.ennreal_ofReal).restrict)]
    rw [← hNormalizerEq]
  have hScaledMass :
      scaledLogMassAlong
          (fun ε ↦ (tiltedProbabilityMeasureFamily μ φ h_integrable ε : Measure E)) id s ε =
        ((ε : ℝ) : EReal) * ENNReal.log (numerator * (varadhanLaplaceFunctional μ φ ε)⁻¹) := by
    -- Proof comment: apply the scaled-log operator to the mass identity from `hMass`.
    simpa [scaledLogMassAlong_def] using
      congrArg (fun m : ℝ≥0∞ ↦ ((ε : ℝ) : EReal) * ENNReal.log m) hMass
  -- Proof comment: after taking logarithms, the product from `hMass` becomes a sum, and the
  -- inverse normalizer contributes the subtraction term.
  calc
    scaledLogMassAlong
        (fun ε ↦ (tiltedProbabilityMeasureFamily μ φ h_integrable ε : Measure E)) id s ε
      = ((ε : ℝ) : EReal) * ENNReal.log (numerator * (varadhanLaplaceFunctional μ φ ε)⁻¹) :=
        hScaledMass
    _ = ((ε : ℝ) : EReal) *
          (ENNReal.log numerator + ENNReal.log ((varadhanLaplaceFunctional μ φ ε)⁻¹)) := by
          rw [ENNReal.log_mul_add]
    _ = ((ε : ℝ) : EReal) * ENNReal.log numerator +
          ((ε : ℝ) : EReal) * ENNReal.log ((varadhanLaplaceFunctional μ φ ε)⁻¹) := by
          rw [EReal.left_distrib_of_nonneg_of_ne_top hε (by simp)]
    _ = ((ε : ℝ) : EReal) * ENNReal.log numerator -
          ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε) := by
          rw [ENNReal.log_inv, sub_eq_add_neg, ← mul_neg]
    _ = ((ε : ℝ) : EReal) *
          ENNReal.log
            (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict s)) -
        ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε) := by
          rfl

/-- After coercing back to `EReal`, the tilted rate is the nonnegative
part of the shifted gap `S - (φ x - I x)`. -/
private theorem tiltedRateFunction_coe_ereal
    (I : E → ENNReal) (φ : E → ℝ) (x : E) :
    ((tiltedRateFunction I φ x : ENNReal) : EReal) =
      max 0
        (sSup (Set.range fun z : E ↦ ((φ z : EReal) - (I z : EReal))) -
          (((φ x : EReal) - (I x : EReal)))) := by
  -- Proof comment: coercing `toENNReal` back to `EReal` returns the positive part `max 0 _`.
  rw [tiltedRateFunction_def, EReal.coe_toENNReal_eq_max]

/-- The source supremum dominates each pointwise value of `φ - I`, so
the shifted gap `S - (φ x - I x)` is nonnegative whenever `S` is not `⊥`. -/
private theorem sourceSup_sub_sourcePoint_nonneg
    (I : E → ENNReal) (φ : E → ℝ)
    (hS_bot :
      sSup (Set.range fun z : E ↦ ((φ z : EReal) - (I z : EReal))) ≠ ⊥)
    (x : E) :
    0 ≤
      sSup (Set.range fun z : E ↦ ((φ z : EReal) - (I z : EReal))) -
        (((φ x : EReal) - (I x : EReal))) := by
  -- Proof comment: the pointwise value at `x` belongs to the defining range of the supremum, so
  -- `φ x - I x ≤ S`; this is exactly the same as the shifted gap being nonnegative.
  have hPoint_ne_top : (((φ x : EReal) - (I x : EReal))) ≠ ⊤ := by
    -- Proof comment: the finite real term `φ x` prevents the difference from reaching `⊤`.
    rw [sub_eq_add_neg, add_comm]
    exact
      (EReal.add_ne_top_iff_ne_top_left (x := -((I x : EReal))) (y := (φ x : EReal))
        (by simp) (by simp)).2 (by simp)
  rw [EReal.sub_nonneg (.inr hPoint_ne_top) (.inl hS_bot)]
  exact le_sSup ⟨x, rfl⟩

/-- Once the source-gap nonnegativity is available, coercing the tilted
rate back to `EReal` recovers the exact shifted gap `S - (φ x - I x)`. -/
private theorem tiltedRateFunction_coe_ereal_eq_sourceSup_sub
    (I : E → ENNReal) (φ : E → ℝ)
    (hS_bot :
      sSup (Set.range fun z : E ↦ ((φ z : EReal) - (I z : EReal))) ≠ ⊥)
    (x : E) :
    ((tiltedRateFunction I φ x : ENNReal) : EReal) =
      sSup (Set.range fun z : E ↦ ((φ z : EReal) - (I z : EReal))) -
        (((φ x : EReal) - (I x : EReal))) := by
  -- Proof comment: the previous lemma turns the `max 0 _` formula from
  -- `tiltedRateFunction_coe_ereal` into the exact source-gap identity.
  rw [tiltedRateFunction_coe_ereal, max_eq_right]
  exact sourceSup_sub_sourcePoint_nonneg (I := I) (φ := φ) hS_bot x

/-- The tilted rate function is lower semicontinuous because it is the
composition of `toENNReal` with the lower semicontinuous extended-real gap
`S + (I - φ)`. -/
private theorem lowerSemicontinuous_tiltedRateFunction [TopologicalSpace E]
    (I : E → ENNReal) (φ : E → ℝ)
    (hI_good : IsGoodRateFunction I) (hφ : Continuous φ) :
    LowerSemicontinuous (tiltedRateFunction I φ) := by
  let S : EReal := sSup (Set.range fun z : E ↦ ((φ z : EReal) - (I z : EReal)))
  by_cases hS_bot : S = ⊥
  · -- Proof comment: if `S = ⊥`, then every shifted gap is already `⊥`, so the tilted rate is
    -- identically `0` after applying `toENNReal`.
    have hZero : tiltedRateFunction I φ = fun _ : E ↦ (0 : ENNReal) := by
      funext x
      simp [tiltedRateFunction_def, S, hS_bot]
    rw [hZero]
    exact lowerSemicontinuous_const
  · have hI_ereal : LowerSemicontinuous fun x : E ↦ (I x : EReal) :=
      -- Proof comment: coerce the original good rate function to `EReal`.
      continuous_coe_ennreal_ereal.comp_lowerSemicontinuous hI_good.lowerSemicontinuous
        (fun _ _ hxy ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 hxy)
    have hNegPhi : LowerSemicontinuous fun x : E ↦ -((φ x : EReal)) :=
      -- Proof comment: the negated continuous potential is still continuous, hence lower
      -- semicontinuous.
      (continuous_neg.comp (continuous_coe_real_ereal.comp hφ)).lowerSemicontinuous
    have hShift :
        LowerSemicontinuous fun x : E ↦ (I x : EReal) + -((φ x : EReal)) := by
      -- Proof comment: add the coerced rate and the negated potential; addition is continuous at
      -- these points because the second summand is always a finite real.
      refine hI_ereal.add' hNegPhi ?_
      intro x
      exact EReal.continuousAt_add (by simp) (by simp)
    have hShift_ne_bot :
        ∀ x : E, (I x : EReal) + -((φ x : EReal)) ≠ ⊥ := by
      -- Proof comment: neither summand is `⊥`, so their sum cannot be `⊥`.
      intro x
      exact (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ennreal_ne_bot (I x), by simp⟩)
    have hCore :
        LowerSemicontinuous fun x : E ↦ S + ((I x : EReal) + -((φ x : EReal))) := by
      -- Proof comment: now add the constant `S`; the only bad point for `EReal`-addition would
      -- be `(⊥, ⊤)`, excluded by `hS_bot`.
      refine lowerSemicontinuous_const.add' hShift ?_
      intro x
      exact EReal.continuousAt_add (.inr (hShift_ne_bot x)) (.inl hS_bot)
    have hCoreToENN :
        LowerSemicontinuous
          (fun x : E ↦ (S + ((I x : EReal) + -((φ x : EReal)))).toENNReal) := by
      -- Proof comment: apply the monotone continuous map `EReal.toENNReal` to the extended-real
      -- core.
      exact Continuous.comp_lowerSemicontinuous EReal.continuous_toENNReal hCore
        (fun _ _ hxy ↦ EReal.toENNReal_le_toENNReal hxy)
    have hRewrite :
        tiltedRateFunction I φ = fun x : E ↦ (S + ((I x : EReal) + -((φ x : EReal)))).toENNReal := by
      -- Proof comment: normalize the owner definition to the stable `S + (I - φ)` form used by
      -- `hCoreToENN`.
      funext x
      rw [tiltedRateFunction_def]
      change
        (S + -(((φ x : EReal) + -((I x : EReal))))).toENNReal =
          (S + ((I x : EReal) + -((φ x : EReal)))).toENNReal
      congr 1
      calc
        S + -(((φ x : EReal) + -((I x : EReal))))
          = S + (-((φ x : EReal)) - (-((I x : EReal)))) := by
              rw [EReal.neg_add (.inl (by simp)) (.inl (by simp))]
        _ = S + (-((φ x : EReal)) + (I x : EReal)) := by
              simp [sub_eq_add_neg]
        _ = S + ((I x : EReal) + -((φ x : EReal))) := by
              simp [add_assoc, add_comm]
    -- Proof comment: rewrite `tiltedRateFunction` to the `EReal` core `S + (I - φ)` and compose
    -- with the monotone continuous map `EReal.toENNReal`.
    rw [hRewrite]
    exact hCoreToENN

/-- The global supremum of `φ - I` is above `⊥` because the LDP upper bound on the whole
space forces the rate `I` to be finite at some point. -/
private theorem sourceSup_ne_bot_of_hasLargeDeviationsPrinciple
    [TopologicalSpace E] [MeasurableSpace E]
    (μ : PositiveProbabilityFamily E) (I : E → ENNReal) (φ : E → ℝ)
    (hLDP : HasLargeDeviationsPrinciple μ I) :
    sSup (Set.range fun z : E ↦ ((φ z : EReal) - (I z : EReal))) ≠ ⊥ := by
  have hClosedUniv :
      (0 : EReal) ≤ -sInf ((fun x ↦ (I x : EReal)) '' (Set.univ : Set E)) := by
    -- Proof comment: the original LDP upper bound on `Set.univ` compares the constant logarithmic
    -- mass `0` with the global infimum of the source rate.
    have hMassUniv :
        scaledLogMassAlong (fun ε ↦ (μ ε : Measure E)) id Set.univ = fun _ : PositiveParameter ↦ 0 := by
      funext ε
      simp [scaledLogMassAlong_def]
    simpa [hMassUniv] using (hLDP.closed_upper_bound (C := Set.univ) isClosed_univ)
  have hRateFinite : ∃ x : E, I x ≠ ⊤ := by
    -- Proof comment: if every rate value were `⊤`, then the infimum on `Set.univ` would also be
    -- `⊤`, contradicting `hClosedUniv`.
    by_contra hAll
    push Not at hAll
    have hNonempty : Nonempty E := (μ ⟨1, by simpa using zero_lt_one⟩).nonempty
    have hImageTop :
        ((fun x ↦ (I x : EReal)) '' (Set.univ : Set E)) = ({(⊤ : EReal)} : Set EReal) := by
      ext y
      constructor
      · rintro ⟨x, -, rfl⟩
        simp [hAll x]
      · intro hy
        rcases hNonempty with ⟨x⟩
        simp at hy
        subst hy
        exact ⟨x, Set.mem_univ x, by simp [hAll x]⟩
    have hInfTop :
        sInf ((fun x ↦ (I x : EReal)) '' (Set.univ : Set E)) = (⊤ : EReal) := by
      rw [hImageTop]
      simp
    have hClosedUnivTop : (0 : EReal) ≤ -(⊤ : EReal) := by
      rw [← hInfTop]
      exact hClosedUniv
    simpa using hClosedUnivTop
  rcases hRateFinite with ⟨x, hx⟩
  have hPoint_ne_bot : ((φ x : EReal) - (I x : EReal)) ≠ ⊥ := by
    -- Proof comment: a finite real minus a finite-or-`∞` rate is `⊥` only when the rate itself is
    -- `⊤`, ruled out by `hx`.
    simp [sub_eq_add_neg, hx]
  -- Proof comment: the pointwise source value at `x` belongs to the defining range of the
  -- supremum, so that supremum cannot drop to `⊥`.
  intro hS_bot
  have hPoint_le :
      ((φ x : EReal) - (I x : EReal)) ≤
        sSup (Set.range fun z : E ↦ ((φ z : EReal) - (I z : EReal))) := by
    exact le_sSup ⟨x, rfl⟩
  have : ((φ x : EReal) - (I x : EReal)) = ⊥ := by
    exact le_antisymm (by simpa [hS_bot] using hPoint_le) bot_le
  exact hPoint_ne_bot this

/-- When the global supremum `S` of `φ - I` is finite, the negative infimum
of the tilted rate over a set equals the supremum of `φ - I` on that set minus `S`. -/
private theorem neg_sInf_tiltedRateImage_eq_sourceSup_sub
    (I : E → ENNReal) (φ : E → ℝ) (s : Set E)
    (hS_ne_bot :
      sSup (Set.range fun z : E ↦ ((φ z : EReal) - (I z : EReal))) ≠ ⊥)
    (hS_ne_top :
      sSup (Set.range fun z : E ↦ ((φ z : EReal) - (I z : EReal))) ≠ ⊤) :
    -sInf ((fun x ↦ ((tiltedRateFunction I φ x : ENNReal) : EReal)) '' s) =
      sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' s)) -
        sSup (Set.range fun z : E ↦ ((φ z : EReal) - (I z : EReal))) := by
  let S : EReal := sSup (Set.range fun z : E ↦ ((φ z : EReal) - (I z : EReal)))
  let sourceImage : Set EReal := ((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' s)
  have hImage :
      ((fun x ↦ ((tiltedRateFunction I φ x : ENNReal) : EReal)) '' s) = {S} - sourceImage := by
    -- Proof comment: pointwise, the tilted rate is exactly the translated gap `S - (φ - I)`.
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine Set.mem_sub.2 ?_
      refine ⟨S, by simp, ((φ x : EReal) - (I x : EReal)), ?_, ?_⟩
      · exact ⟨x, hx, rfl⟩
      · simpa [S] using
          (tiltedRateFunction_coe_ereal_eq_sourceSup_sub
            (I := I) (φ := φ) hS_ne_bot x).symm
    · intro hy
      rcases Set.mem_sub.1 hy with ⟨z, hz, w, hw, hEq⟩
      have hzS : z = S := by simpa using hz
      rcases hw with ⟨x, hx, rfl⟩
      subst hzS
      refine ⟨x, hx, ?_⟩
      calc
        ((tiltedRateFunction I φ x : ENNReal) : EReal)
          = S - (((φ x : EReal) - (I x : EReal))) := by
              simpa [S] using
                (tiltedRateFunction_coe_ereal_eq_sourceSup_sub
                  (I := I) (φ := φ) hS_ne_bot x)
        _ = y := hEq
  let shiftedImage : Set EReal := (fun a : EReal ↦ S - a) '' sourceImage
  have hShifted : {S} - sourceImage = shiftedImage := by
    simpa [shiftedImage] using (Set.singleton_sub (a := S) (t := sourceImage))
  have hInfShifted : sInf shiftedImage = S - sSup sourceImage := by
    have hLower :
        S - sSup sourceImage ≤ sInf shiftedImage := by
      refine le_sInf ?_
      rintro y ⟨a, ha, rfl⟩
      exact EReal.sub_le_sub le_rfl (le_sSup ha)
    have hSupLe : sSup sourceImage ≤ S - sInf shiftedImage := by
      refine sSup_le ?_
      intro a ha
      have hInfLe : sInf shiftedImage ≤ S - a := by
        exact sInf_le ⟨a, ha, rfl⟩
      exact
        (EReal.le_sub_iff_add_le (a := a) (b := sInf shiftedImage) (c := S)
          (Or.inr hS_ne_bot) (Or.inr hS_ne_top)).2 <| by
            have hAdd :
                sInf shiftedImage + a ≤ S := by
              exact
                (EReal.le_sub_iff_add_le (a := sInf shiftedImage) (b := a) (c := S)
                  (Or.inr hS_ne_bot) (Or.inr hS_ne_top)).1 hInfLe
            simpa [add_comm] using hAdd
    have hUpper :
        sInf shiftedImage ≤ S - sSup sourceImage := by
      exact
        (EReal.le_sub_iff_add_le (a := sInf shiftedImage) (b := sSup sourceImage) (c := S)
          (Or.inr hS_ne_bot) (Or.inr hS_ne_top)).2 <| by
            have hAdd :
                sSup sourceImage + sInf shiftedImage ≤ S := by
              exact
                (EReal.le_sub_iff_add_le (a := sSup sourceImage) (b := sInf shiftedImage) (c := S)
                  (Or.inr hS_ne_bot) (Or.inr hS_ne_top)).1 hSupLe
            simpa [add_comm] using hAdd
    exact le_antisymm hUpper hLower
  -- Proof comment: once the image is written as a translated source image, the infimum is the
  -- translated supremum `S - sSup(sourceImage)`, and negating that difference yields the desired
  -- `sourceSup - S` form.
  calc
    -sInf ((fun x ↦ ((tiltedRateFunction I φ x : ENNReal) : EReal)) '' s)
      = -sInf ({S} - sourceImage) := by rw [hImage]
    _ = -sInf shiftedImage := by rw [hShifted]
    _ = -(S - sSup sourceImage) := by rw [hInfShifted]
    _ = sSup sourceImage - S := by
          calc
            -(S - sSup sourceImage) = -S + sSup sourceImage := by
              exact
                EReal.neg_sub (x := S) (y := sSup sourceImage)
                  (Or.inl hS_ne_bot) (Or.inl hS_ne_top)
            _ = sSup sourceImage - S := by
              rw [add_comm]
              rfl
    _ = sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' s)) - S := by
      simp [sourceImage]

/-- Exponential tilting by a continuous potential `φ` with integrable weights
and negligible upper exponential tails preserves the large deviations principle. If the original
family has good rate `I`, the tilted rate is the supremum gap of `φ - I`, converted to `ℝ≥0∞`. -/
theorem hasLargeDeviationsPrinciple_tilted
    [TopologicalSpace E] [MeasurableSpace E]
    (μ : PositiveProbabilityFamily E) (I : E → ENNReal) (φ : E → ℝ)
    (hI_good : IsGoodRateFunction I)
    (hLDP : HasLargeDeviationsPrinciple μ I)
    (hφ : Continuous φ)
    (h_integrable :
      ∀ ε : PositiveParameter, Integrable (fun x ↦ Real.exp (φ x / (ε : ℝ))) (μ ε : Measure E))
    (h_tail :
      sInf (Set.range fun M : {M : ℝ // 0 < M} ↦
        Filter.limsup
          (fun ε : PositiveParameter ↦
            ((ε : ℝ) : EReal) * ENNReal.log
              (∫⁻ x, ENNReal.ofReal (Real.exp (φ x / (ε : ℝ))) ∂((μ ε : Measure E).restrict
                {x | M.1 ≤ φ x})))
          positiveParameterFilter) = ⊥) :
    HasLargeDeviationsPrinciple
      (tiltedProbabilityMeasureFamily μ φ h_integrable)
      (tiltedRateFunction I φ) := by
  let S : EReal := sSup (Set.range fun z : E ↦ ((φ z : EReal) - (I z : EReal)))
  let numerator : Set E → PositiveParameter → EReal := fun s ε ↦
    ((ε : ℝ) : EReal) *
      ENNReal.log
        (∫⁻ y, ENNReal.ofReal (Real.exp (φ y / (ε : ℝ))) ∂((μ ε : Measure E).restrict s))
  let normalizer : PositiveParameter → EReal := fun ε ↦
    ((ε : ℝ) : EReal) * ENNReal.log (varadhanLaplaceFunctional μ φ ε)
  let tiltedMass : Set E → PositiveParameter → EReal := fun s ε ↦
    scaledLogMassAlong
      (fun ε ↦ (tiltedProbabilityMeasureFamily μ φ h_integrable ε : Measure E)) id s ε
  have hTiltedMass :
      ∀ s : Set E, tiltedMass s = fun ε ↦ numerator s ε + (-normalizer ε) := by
    intro s
    -- Proof comment: the tilted logarithmic mass is the restricted Laplace numerator minus the
    -- common normalizing constant from the tilt.
    funext ε
    simpa [tiltedMass, numerator, normalizer, sub_eq_add_neg] using
      (tiltedScaledLogMass_eq_restrictedLaplaceExponent_sub_normalizer
        (μ := μ) (φ := φ) h_integrable (s := s) (ε := ε))
  have hOpenNumerator :
      ∀ {U : Set E}, IsOpen U →
        sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' U)) ≤
          Filter.liminf (numerator U) positiveParameterFilter := by
    intro U hU
    -- Proof comment: the numerator lower bound is now available directly on restricted measures.
    simpa using
      (sSup_sub_rate_le_liminf_restrictedLaplace
        (μ := μ) (I := I) (φ := φ) hLDP hφ h_integrable (U := U) hU)
  have hClosedNumerator :
      ∀ {C : Set E}, IsClosed C →
        Filter.limsup (numerator C) positiveParameterFilter ≤
          sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' C)) := by
    intro C hC
    -- Proof comment: the closed numerator upper bound is assembled by the left/middle/tail
    -- decomposition proved above on restricted measures.
    simpa using
      (limsup_restrictedLaplace_le_sSup_sub_rate
        (μ := μ) (I := I) (φ := φ) hLDP hφ hC h_tail)
  have hNormalizer :
      Tendsto
          normalizer positiveParameterFilter (𝓝 S) := by
    have hLowerSup :
        S ≤ Filter.liminf normalizer positiveParameterFilter := by
      -- Proof comment: specialize the open numerator lower bound to `Set.univ`.
      simpa [S, normalizer, numerator, varadhanLaplaceFunctional_def] using
        (hOpenNumerator (U := Set.univ) isOpen_univ)
    have hUpperSup :
        Filter.limsup normalizer positiveParameterFilter ≤ S := by
      -- Proof comment: specialize the closed numerator upper bound to `Set.univ`.
      simpa [S, normalizer, numerator, varadhanLaplaceFunctional_def] using
        (hClosedNumerator (C := Set.univ) isClosed_univ)
    -- Proof comment: the numerator lower and upper bounds agree on `Set.univ`, so the common
    -- logarithmic normalizer converges to `S`.
    exact tendsto_of_le_liminf_of_limsup_le hLowerSup hUpperSup
  have hS_ne_bot : S ≠ ⊥ := by
    -- Proof comment: the source supremum is nondegenerate, so the tilted rate can be rewritten
    -- without the intermediate `max 0` branch.
    simpa [S] using
      (sourceSup_ne_bot_of_hasLargeDeviationsPrinciple
        (μ := μ) (I := I) (φ := φ) hLDP)
  have hNormalizerLiminf :
      Filter.liminf normalizer positiveParameterFilter = S := by
    -- Proof comment: convergence of the normalizer identifies both one-sided asymptotic bounds
    -- with the common limit `S`.
    exact Filter.Tendsto.liminf_eq hNormalizer
  have hNormalizerLimsup :
      Filter.limsup normalizer positiveParameterFilter = S := by
    exact Filter.Tendsto.limsup_eq hNormalizer
  have hNormalizer_lt_top :
      Filter.limsup normalizer positiveParameterFilter < ⊤ :=
    limsup_varadhanLaplaceFunctional_lt_top μ φ (by
      simpa only [varadhanTailLaplaceFunctional_def] using h_tail)
  have hNumeratorLimsup_ne_top (C : Set E) :
      Filter.limsup (numerator C) positiveParameterFilter ≠ ⊤ := by
    apply ne_of_lt
    refine (Filter.limsup_le_limsup (Eventually.of_forall ?_)).trans_lt hNormalizer_lt_top
    intro ε
    have hε : (0 : EReal) ≤ ((ε : ℝ) : EReal) := by
      exact_mod_cast le_of_lt ε.2
    dsimp only [numerator, normalizer]
    rw [varadhanLaplaceFunctional_def]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.log_le_log (lintegral_mono' Measure.restrict_le_self le_rfl)) hε
  have hS_ne_top : S ≠ ⊤ := by
    rw [← hNormalizerLimsup]
    exact ne_of_lt hNormalizer_lt_top
  have hNegNormalizerLiminf :
      Filter.liminf (fun ε : PositiveParameter ↦ -normalizer ε) positiveParameterFilter = -S := by
    -- Proof comment: negating the convergent normalizer swaps `limsup` and `liminf`.
    change Filter.liminf (-normalizer) positiveParameterFilter = -S
    rw [EReal.liminf_neg, hNormalizerLimsup]
  have hNegNormalizerLimsup :
      Filter.limsup (fun ε : PositiveParameter ↦ -normalizer ε) positiveParameterFilter = -S := by
    change Filter.limsup (-normalizer) positiveParameterFilter = -S
    rw [EReal.limsup_neg, hNormalizerLiminf]
  refine
    { lowerSemicontinuous :=
        lowerSemicontinuous_tiltedRateFunction (I := I) (φ := φ) hI_good hφ
      open_lower_bound := ?_
      closed_upper_bound := ?_ }
  · intro U hU
    -- Proof comment: rewrite the tilted logarithmic mass as numerator minus normalizer, then add
    -- the open numerator lower bound to the limiting negative normalizer.
    calc
      -sInf ((fun x ↦ ((tiltedRateFunction I φ x : ENNReal) : EReal)) '' U)
        = sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' U)) - S := by
            simpa [S] using
              (neg_sInf_tiltedRateImage_eq_sourceSup_sub
                (I := I) (φ := φ) (s := U) hS_ne_bot hS_ne_top)
      _ = sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' U)) + (-S) := by
            rw [sub_eq_add_neg]
      _ = sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' U)) +
            Filter.liminf (fun ε : PositiveParameter ↦ -normalizer ε) positiveParameterFilter := by
            rw [hNegNormalizerLiminf]
      _ ≤ Filter.liminf (numerator U) positiveParameterFilter +
            Filter.liminf (fun ε : PositiveParameter ↦ -normalizer ε) positiveParameterFilter := by
            gcongr
            exact hOpenNumerator hU
      _ ≤ Filter.liminf (fun ε : PositiveParameter ↦ numerator U ε + (-normalizer ε))
            positiveParameterFilter := by
            simpa only [Pi.add_def] using
              (EReal.le_liminf_add
                (u := numerator U) (v := fun ε : PositiveParameter ↦ -normalizer ε)
                (f := positiveParameterFilter))
      _ = Filter.liminf (tiltedMass U) positiveParameterFilter := by
            rw [(hTiltedMass U).symm]
  · intro C hC
    have hClosedAdd :
        Filter.limsup (fun ε : PositiveParameter ↦ numerator C ε + (-normalizer ε))
            positiveParameterFilter ≤
          Filter.limsup (numerator C) positiveParameterFilter +
            Filter.limsup (fun ε : PositiveParameter ↦ -normalizer ε) positiveParameterFilter := by
      -- Proof comment: after isolating one finite tail cutoff, the closed numerator limsup is not
      -- `⊤`, so `EReal.limsup_add_le` applies to the numerator-minus-normalizer decomposition.
      change Filter.limsup (numerator C + (fun ε ↦ -normalizer ε)) positiveParameterFilter ≤ _
      refine EReal.limsup_add_le ?_ ?_
      · right
        rw [hNegNormalizerLimsup]
        simpa [hS_ne_bot]
      · left
        exact hNumeratorLimsup_ne_top C
    -- Proof comment: combine the closed numerator upper bound with the limiting negative
    -- normalizer and then rewrite the right-hand side back to the tilted-rate image.
    calc
      Filter.limsup (tiltedMass C) positiveParameterFilter
        = Filter.limsup (fun ε : PositiveParameter ↦ numerator C ε + (-normalizer ε))
            positiveParameterFilter := by
              rw [hTiltedMass C]
      _ ≤ Filter.limsup (numerator C) positiveParameterFilter +
            Filter.limsup (fun ε : PositiveParameter ↦ -normalizer ε) positiveParameterFilter :=
          hClosedAdd
      _ = Filter.limsup (numerator C) positiveParameterFilter - S := by
            rw [hNegNormalizerLimsup, sub_eq_add_neg]
      _ ≤ sSup (((fun x ↦ ((φ x : EReal) - (I x : EReal))) '' C)) - S := by
            simpa [add_comm, sub_eq_add_neg] using
              add_le_add_left (hClosedNumerator hC) (-S)
      _ = -sInf ((fun x ↦ ((tiltedRateFunction I φ x : ENNReal) : EReal)) '' C) := by
            symm
            simpa [S] using
              (neg_sInf_tiltedRateImage_eq_sourceSup_sub
                (I := I) (φ := φ) (s := C) hS_ne_bot hS_ne_top)

end ProbabilityTheory
