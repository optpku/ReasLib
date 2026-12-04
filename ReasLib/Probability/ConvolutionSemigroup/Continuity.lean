/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.ConvolutionSemigroup
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Order.LeftRight

/-!
# Weak continuity at positive times for convolution semigroups

Weak convergence of the time-zero increments to the Dirac law at zero gives
right-continuity at positive times on second-countable pseudometrizable
Borel additive monoids with continuous addition. In finite-dimensional real
coordinate space, characteristic functions also give left-continuity. The two
one-sided limits give weak continuity at every positive time.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 14.
-/

public section

open Filter MeasureTheory
open scoped MeasureTheory Topology

namespace IsContinuousConvolutionSemigroup

/-- On a second-countable pseudometrizable Borel additive monoid with continuous addition,
a convolution semigroup converging weakly to the Dirac mass at zero is weakly right-continuous
at each positive time. -/
theorem tendstoWithinAt_Ici_of_pos {E : Type*} [AddMonoid E] [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [TopologicalSpace.PseudoMetrizableSpace E] [ContinuousAdd E]
    {ν : NNReal → ProbabilityMeasure E} [IsContinuousConvolutionSemigroup ν]
    {t : NNReal} (_ht : 0 < t) :
    Tendsto ν (𝓝[Set.Ici t] t) (𝓝 (ν t)) := by
  -- Proof comment: write `ν s` as `ν t * ν (s - t)` on `Ici t` and use continuity of
  -- convolution together with the defining continuity at `0`.
  have hsub_subtype :
      Tendsto (fun s : Set.Ici t ↦ s.1 - t) (𝓝 ⟨t, by simp⟩) (𝓝 0) := by
    apply NNReal.tendsto_coe.1
    have hcont : Continuous fun s : Set.Ici t ↦ ((s.1 : NNReal) : ℝ) - (t : ℝ) :=
      (NNReal.continuous_coe.comp continuous_subtype_val).sub continuous_const
    have hcoe :
        (fun s : Set.Ici t ↦ (((s.1 - t : NNReal) : ℝ))) =
          fun s : Set.Ici t ↦ ((s.1 : NNReal) : ℝ) - t := by
      funext s
      exact NNReal.coe_sub s.property
    have hsub_real :
        Tendsto (fun s : Set.Ici t ↦ ((s.1 : NNReal) : ℝ) - t) (𝓝 ⟨t, by simp⟩) (𝓝 0) := by
      convert hcont.continuousAt.tendsto using 1
      simp
    simpa [hcoe] using hsub_real
  have hsub :
      Tendsto (fun s : NNReal ↦ s - t) (𝓝[Set.Ici t] t) (𝓝 0) := by
    rw [tendsto_nhdsWithin_iff_subtype (show t ∈ Set.Ici t by simp)]
    simpa only [Set.restrict_def] using hsub_subtype
  have hpair :
      Tendsto (fun u : NNReal ↦ (ν t, ν u)) (𝓝 0)
        (𝓝 (ν t, diracProba (0 : E))) := by
    exact tendsto_const_nhds.prodMk_nhds (IsContinuousConvolutionSemigroup.tendsto_zero (ν := ν))
  have hmul :
      Tendsto (fun u : NNReal ↦ ν t * ν u) (𝓝 0)
        (𝓝 (ν t * diracProba (0 : E))) :=
    ProbabilityMeasure.continuous_mul |>.continuousAt.tendsto.comp hpair
  have hconv :
      Tendsto (fun s : NNReal ↦ ν (t + (s - t))) (𝓝[Set.Ici t] t)
        (𝓝 (ν t * diracProba (0 : E))) := by
    simpa only [Function.comp_def, IsConvolutionSemigroup.convolution_eq] using hmul.comp hsub
  have hrewrite : (fun s : NNReal ↦ ν (t + (s - t))) =ᶠ[𝓝[Set.Ici t] t] ν := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : t ≤ s := hs
    simp [add_tsub_cancel_of_le hs']
  have hlimit : ν t * diracProba (0 : E) = ν t := by
    rw [← ProbabilityMeasure.one_eq_diracProba, mul_one]
  simpa [hlimit] using hconv.congr' hrewrite

section

variable {d : ℕ}
variable {ν : NNReal → ProbabilityMeasure (Fin d → ℝ)} [IsContinuousConvolutionSemigroup ν]

/-- The canonical continuous linear equivalence from the real `L²` model `PiLp 2` to
`Fin d → ℝ`. -/
private noncomputable abbrev finPiLpEquiv :
    PiLp 2 (fun _ : Fin d ↦ ℝ) ≃L[ℝ] (Fin d → ℝ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)

/-- The pushforward of a probability measure on `Fin d → ℝ` to its Euclidean `PiLp 2` model
along the inverse coordinate equivalence. -/
private noncomputable abbrev mapToPiLp (μ : ProbabilityMeasure (Fin d → ℝ)) :
    ProbabilityMeasure (PiLp 2 (fun _ : Fin d ↦ ℝ)) :=
  μ.map finPiLpEquiv.symm.continuous.measurable.aemeasurable

/-- The pushed-forward law at time `t`, viewed as a measure on the
`PiLp` Euclidean model. -/
private noncomputable abbrev piLpLaw (t : NNReal) : Measure (PiLp 2 (fun _ : Fin d ↦ ℝ)) :=
  ((mapToPiLp (d := d) (ν t) : ProbabilityMeasure (PiLp 2 (fun _ : Fin d ↦ ℝ))) :
    Measure (PiLp 2 (fun _ : Fin d ↦ ℝ)))

/-- The characteristic function of the pushed-forward law at time
`t`. -/
private noncomputable abbrev piLpChar (t : NNReal) (ξ : PiLp 2 (fun _ : Fin d ↦ ℝ)) : ℂ :=
  charFun (piLpLaw (ν := ν) (d := d) t) ξ

/-- Mapping a probability measure to the `PiLp` model and back along
the canonical linear equivalence recovers the original measure. -/
private lemma mapFromPiLp_mapToPiLp (μ : ProbabilityMeasure (Fin d → ℝ)) :
    (mapToPiLp (d := d) μ).map finPiLpEquiv.continuous.measurable.aemeasurable = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  change (((μ : Measure (Fin d → ℝ)).map finPiLpEquiv.symm).map finPiLpEquiv) =
    (μ : Measure (Fin d → ℝ))
  rw [Measure.map_map finPiLpEquiv.continuous.measurable
    finPiLpEquiv.symm.continuous.measurable]
  have hcomp : (finPiLpEquiv (d := d)) ∘ (finPiLpEquiv (d := d)).symm = id := by
    funext x
    exact finPiLpEquiv.apply_symm_apply x
  rw [hcomp, Measure.map_id]

/-- The semigroup law is preserved after pushing the measures to the
`PiLp` Euclidean model. -/
private lemma mapToPiLp_convolution_eq_toMeasure (a b : NNReal) :
    piLpLaw (ν := ν) (d := d) (a + b) =
      piLpLaw (ν := ν) (d := d) a ∗ piLpLaw (ν := ν) (d := d) b := by
  -- Proof comment: `toLp` is linear, so it commutes with additive convolution.
  change ((ν (a + b) : Measure (Fin d → ℝ)).map finPiLpEquiv.symm.toContinuousLinearMap) =
    ((ν a : Measure (Fin d → ℝ)).map finPiLpEquiv.symm.toContinuousLinearMap) ∗
      ((ν b : Measure (Fin d → ℝ)).map finPiLpEquiv.symm.toContinuousLinearMap)
  rw [IsConvolutionSemigroup.convolution_eq_toMeasure (ν := ν) a b,
    Measure.map_conv_continuousLinearMap finPiLpEquiv.symm.toContinuousLinearMap]

/-- At each frequency, the characteristic function of the pushed-forward law at time `a + b`
is the product of the characteristic functions at times `a` and `b`. -/
private lemma piLpChar_add (a b : NNReal) (ξ : PiLp 2 (fun _ : Fin d ↦ ℝ)) :
    piLpChar (ν := ν) (d := d) (a + b) ξ =
      piLpChar (ν := ν) (d := d) a ξ * piLpChar (ν := ν) (d := d) b ξ := by
  simpa [piLpChar, MeasureTheory.charFun_conv] using
    congrArg (fun μ : Measure (PiLp 2 (fun _ : Fin d ↦ ℝ)) ↦ charFun μ ξ)
      (mapToPiLp_convolution_eq_toMeasure (ν := ν) (d := d) a b)

/-- If the time increments `u n` converge to `0`, then the
characteristic functions of the mapped increment laws converge pointwise to `1`. -/
private lemma incrementCharFun_tendsto_one {u : ℕ → NNReal} (hu : Tendsto u atTop (𝓝 0))
    (ξ : PiLp 2 (fun _ : Fin d ↦ ℝ)) :
    Tendsto (fun n ↦ piLpChar (ν := ν) (d := d) (u n) ξ) atTop (𝓝 1) := by
  -- Proof comment: compose the defining weak continuity at `0` with the increment sequence,
  -- push the result to the Euclidean `PiLp` model, and then read off pointwise convergence of
  -- characteristic functions there.
  have hν :
      Tendsto (fun n ↦ ν (u n)) atTop
        (𝓝 (diracProba (0 : Fin d → ℝ))) :=
    IsContinuousConvolutionSemigroup.tendsto_zero (ν := ν) |>.comp hu
  have hmap :
      Tendsto (fun n ↦ mapToPiLp (d := d) (ν (u n))) atTop
        (𝓝 (mapToPiLp (d := d) (diracProba (0 : Fin d → ℝ)))) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n ↦ ν (u n)) (diracProba (0 : Fin d → ℝ)) hν finPiLpEquiv.symm.continuous
  have hchar := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hmap) ξ
  have hdirac :
      charFun (Measure.map finPiLpEquiv.symm (↑(diracProba (0 : Fin d → ℝ)))) ξ = 1 := by
    change charFun ((Measure.dirac (0 : Fin d → ℝ)).map finPiLpEquiv.symm) ξ = 1
    simp only [Measure.map_dirac, finPiLpEquiv.symm.map_zero, charFun_dirac,
      inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  change Tendsto (fun n ↦ piLpChar (ν := ν) (u n) ξ) atTop
    (𝓝 (charFun (Measure.map finPiLpEquiv.symm (↑(diracProba (0 : Fin d → ℝ)))) ξ)) at hchar
  rwa [hdirac] at hchar

/-- A continuous convolution semigroup of laws on `Fin d → ℝ` is weakly left-continuous at a
positive time. -/
private lemma tendstoWithinAt_Iic_of_pos {t : NNReal} (_ht : 0 < t) :
    Tendsto ν (𝓝[Set.Iic t] t) (𝓝 (ν t)) := by
  -- Proof comment: on the left we use `ν t = ν (s n) * ν (t - s n)` and divide by the increment
  -- characteristic function in the Euclidean `PiLp` model, where it is eventually nonzero.
  rw [Filter.tendsto_iff_seq_tendsto]
  intro s hs
  have hs_mem : ∀ᶠ n in atTop, s n ≤ t :=
    hs.eventually self_mem_nhdsWithin
  have hs_to_nhds : Tendsto s atTop (𝓝 t) :=
    hs.mono_right nhdsWithin_le_nhds
  have hs_real : Tendsto (fun n ↦ ((s n : NNReal) : ℝ)) atTop (𝓝 (t : ℝ)) :=
    NNReal.tendsto_coe.2 hs_to_nhds
  have hsub_real :
      Tendsto (fun n ↦ (t : ℝ) - ((s n : NNReal) : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (t : ℝ)) atTop (𝓝 (t : ℝ))).sub hs_real
  have hsub_eventually :
      (fun n ↦ (t : ℝ) - ((s n : NNReal) : ℝ)) =ᶠ[atTop]
        fun n ↦ ((t - s n : NNReal) : ℝ) := by
    filter_upwards [hs_mem] with n hn
    exact (NNReal.coe_sub hn).symm
  have hsub :
      Tendsto (fun n ↦ t - s n) atTop (𝓝 0) :=
    NNReal.tendsto_coe.1 (hsub_real.congr' hsub_eventually)
  have hmap :
      Tendsto
        (fun n ↦ mapToPiLp (d := d) (ν (s n))) atTop
        (𝓝 (mapToPiLp (d := d) (ν t))) := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.2
    intro ξ
    have hincr := incrementCharFun_tendsto_one (ν := ν) (d := d) hsub ξ
    have hinv :
        Tendsto
          (fun n ↦ (piLpChar (ν := ν) (d := d) (t - s n) ξ)⁻¹)
          atTop (𝓝 1) := by
      simpa using hincr.inv₀ one_ne_zero
    have hmul :
        Tendsto
          (fun n ↦ piLpChar (ν := ν) (d := d) t ξ *
            (piLpChar (ν := ν) (d := d) (t - s n) ξ)⁻¹)
          atTop
          (𝓝 (piLpChar (ν := ν) (d := d) t ξ)) := by
      simpa using tendsto_const_nhds.mul hinv
    have hnonzero :
        ∀ᶠ n in atTop, piLpChar (ν := ν) (d := d) (t - s n) ξ ≠ 0 :=
      hincr.eventually (eventually_ne_nhds one_ne_zero)
    have hrewrite :
        (fun n ↦ piLpChar (ν := ν) (d := d) (s n) ξ) =ᶠ[atTop]
          fun n ↦ piLpChar (ν := ν) (d := d) t ξ *
            (piLpChar (ν := ν) (d := d) (t - s n) ξ)⁻¹ := by
      filter_upwards [hs_mem, hnonzero] with n hn hne
      have hfactor :
          piLpChar (ν := ν) (d := d) t ξ =
            piLpChar (ν := ν) (d := d) (s n) ξ * piLpChar (ν := ν) (d := d) (t - s n) ξ := by
        simpa [add_tsub_cancel_of_le hn] using
          piLpChar_add (ν := ν) (d := d) (s n) (t - s n) ξ
      exact (eq_mul_inv_iff_mul_eq₀ hne).2 hfactor.symm
    exact hmul.congr' hrewrite.symm
  have hback := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n ↦ mapToPiLp (d := d) (ν (s n))) (mapToPiLp (d := d) (ν t))
    hmap finPiLpEquiv.continuous
  simpa only [mapFromPiLp_mapToPiLp, Function.comp_def] using hback

/-- A convolution semigroup of laws on `Fin d → ℝ` that converges weakly to the Dirac mass at
zero is weakly continuous at every positive time. -/
theorem continuousAt_of_pos {t : NNReal} (ht : 0 < t) :
    ContinuousAt ν t := by
  -- Proof comment: once the left and right within-limits are available, ordinary continuity is
  -- exactly their conjunction on the ordered time line.
  rw [continuousAt_iff_continuous_left_right]
  exact ⟨tendstoWithinAt_Iic_of_pos (ν := ν) ht, tendstoWithinAt_Ici_of_pos (ν := ν) ht⟩

end

end IsContinuousConvolutionSemigroup
