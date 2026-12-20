/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PathVariation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Tactic.Ring

/-!
# Stieltjes measures of dyadic square variation

A continuous dyadic square-variation witness is increasing and starts at zero.
Its Lebesgue–Stieltjes measure has finite mass on each interval `[0, T]`,
where the mass equals the witness evaluated at `T`. The module also chooses a
bracket and its measure for paths in the continuous square-variation class.

Integrals of constants and finite linear combinations of prefix indicators reduce
to linear combinations of bracket values.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Topology

noncomputable section

/-- For a continuous monotone path starting at zero, integrating one against its
Stieltjes measure on `[0, T]` recovers the path value at `T`. -/
private lemma stieltjesFunction_measure_realizes_path
    (V : ContinuousMap NNReal ℝ) (hmono : Monotone V) (hzero : V 0 = 0) :
    ∀ T : NNReal, V T = ∫ _ in Set.Icc 0 T, (1 : ℝ) ∂((hmono.stieltjesFunction).measure) := by
  intro T
  have hright : Function.rightLim V T = V T := by
    -- Proof comment: continuity removes the right-limit correction in the Stieltjes function.
    let hVcontWithinT : ContinuousWithinAt V (Set.Ici T) T :=
      (V.continuous.continuousAt).continuousWithinAt
    exact hVcontWithinT.rightLim_eq
  have hleft : Function.leftLim (hmono.stieltjesFunction) 0 = 0 := by
    -- Proof comment: continuity at the left endpoint identifies the Stieltjes left limit with the
    -- actual initial value `V 0 = 0`.
    have hleft_eval :
        Function.leftLim (hmono.stieltjesFunction) 0 = hmono.stieltjesFunction 0 :=
      leftLim_eq_of_isBot isBot_bot
    have hright0 : Function.rightLim V 0 = 0 := by
      let hVcontWithin0 : ContinuousWithinAt V (Set.Ici (0 : NNReal)) 0 :=
        (V.continuous.continuousAt).continuousWithinAt
      simpa [hzero] using hVcontWithin0.rightLim_eq
    have hzero_eval : hmono.stieltjesFunction 0 = 0 := by
      rw [Monotone.stieltjesFunction_eq]
      exact hright0
    exact hleft_eval.trans hzero_eval
  have hnonneg : 0 ≤ V T := by
    -- Proof comment: monotonicity and the normalization `V 0 = 0` force the path to stay
    -- nonnegative on `[0, ∞)`.
    rw [← hzero]
    exact hmono bot_le
  have hmass :
      ((hmono.stieltjesFunction).measure).real (Set.Icc 0 T) = V T := by
    -- Proof comment: `measure_Icc` computes the interval mass by the endpoint increment of the
    -- associated Stieltjes function.
    rw [measureReal_def, StieltjesFunction.measure_Icc]
    simp [Monotone.stieltjesFunction_eq, hright, hleft, hnonneg]
  simpa using hmass.symm

/-- A continuous monotone path starting at `0` admits a Stieltjes-measure
realization on intervals `Set.Icc 0 T`. -/
private lemma stieltjesMeasure_of_monotonePath_zero
    (V : ContinuousMap NNReal ℝ) (hmono : Monotone V) (hzero : V 0 = 0) :
    ∃ μ : Measure NNReal, ∀ T : NNReal, V T = ∫ _ in Set.Icc 0 T, (1 : ℝ) ∂μ :=
  ⟨hmono.stieltjesFunction.measure, stieltjesFunction_measure_realizes_path V hmono hzero⟩

/-- The Lebesgue–Stieltjes measure of a continuous dyadic square-variation witness. -/
def squareVariationStieltjesMeasure
    {G VG : ContinuousMap NNReal ℝ} (hVG : HasSquareVariationAlong G VG) : Measure NNReal :=
  ((((HasSquareVariationAlong.zero_and_monotone hVG).2).stieltjesFunction).measure)

/-- The canonical Stieltjes measure attached to `VG` realizes `VG` on
intervals `Set.Icc 0 T`. -/
lemma squareVariationStieltjesMeasure_realizes_path
    {G VG : ContinuousMap NNReal ℝ} (hVG : HasSquareVariationAlong G VG) :
    ∀ T : NNReal,
      VG T = ∫ _ in Set.Icc 0 T, (1 : ℝ) ∂(squareVariationStieltjesMeasure hVG) := by
  obtain ⟨hzero, hmono⟩ := HasSquareVariationAlong.zero_and_monotone hVG
  simpa [squareVariationStieltjesMeasure] using
    stieltjesFunction_measure_realizes_path VG hmono hzero

/-- The canonical Stieltjes measure of `VG` has finite mass on each
interval `Set.Icc 0 T`. -/
lemma squareVariationStieltjesMeasure_Icc_lt_top
    {G VG : ContinuousMap NNReal ℝ} (hVG : HasSquareVariationAlong G VG) (T : NNReal) :
    squareVariationStieltjesMeasure hVG (Set.Icc 0 T) ≠ ⊤ := by
  obtain ⟨hzero, hmono⟩ := HasSquareVariationAlong.zero_and_monotone hVG
  have hright : Function.rightLim VG T = VG T := by
    exact (VG.continuous.continuousAt.continuousWithinAt).rightLim_eq
  have hleft : Function.leftLim (hmono.stieltjesFunction) 0 = 0 := by
    have hleft_eval :
        Function.leftLim (hmono.stieltjesFunction) 0 = hmono.stieltjesFunction 0 :=
      leftLim_eq_of_isBot isBot_bot
    have hright0 : Function.rightLim VG 0 = 0 := by
      simpa [hzero] using
        (VG.continuous.continuousAt.continuousWithinAt.rightLim_eq (a := (0 : NNReal)))
    have hzero_eval : hmono.stieltjesFunction 0 = 0 := by
      rw [Monotone.stieltjesFunction_eq]
      exact hright0
    exact hleft_eval.trans hzero_eval
  have hnonneg : 0 ≤ VG T := by
    rw [← hzero]
    exact hmono bot_le
  -- Proof comment: `measure_Icc` computes the mass explicitly as an `ENNReal.ofReal` value.
  rw [squareVariationStieltjesMeasure, StieltjesFunction.measure_Icc]
  simp [Monotone.stieltjesFunction_eq, hright, hleft]

/-- A chosen continuous dyadic square-variation witness admits the
canonical Stieltjes-measure realization attached to `VG`. -/
private lemma exists_stieltjesMeasure_of_hasSquareVariation
    (G : ContinuousMap NNReal ℝ) (VG : ContinuousMap NNReal ℝ) (hVG : HasSquareVariationAlong G VG) :
    ∃ μG : Measure NNReal,
      μG = squareVariationStieltjesMeasure hVG ∧
        ∀ T : NNReal, VG T = ∫ _ in Set.Icc 0 T, (1 : ℝ) ∂μG := by
  refine ⟨squareVariationStieltjesMeasure hVG, rfl, ?_⟩
  exact squareVariationStieltjesMeasure_realizes_path hVG

/-- The continuous dyadic square-variation bracket of a path in `𝒞_qv`,
characterized by the limits of its dyadic square sums. -/
def continuousSquareVariationBracket
    (G : ContinuousMap NNReal ℝ) (hG : G ∈ 𝒞_qv) : ContinuousMap NNReal ℝ :=
  Classical.choose ((mem_𝒞_qv_iff G).1 hG)

/-- The canonical dyadic bracket `⟨G⟩` is a square-variation witness of
`G`. -/
theorem continuousSquareVariationBracket_spec
    (G : ContinuousMap NNReal ℝ) (hG : G ∈ 𝒞_qv) :
    HasSquareVariationAlong G (continuousSquareVariationBracket G hG) :=
  Classical.choose_spec ((mem_𝒞_qv_iff G).1 hG)

/-- The canonical Stieltjes measure `d⟨G⟩` attached to the dyadic
bracket of `G`. -/
def continuousSquareVariationMeasure
    (G : ContinuousMap NNReal ℝ) (hG : G ∈ 𝒞_qv) : Measure NNReal :=
  squareVariationStieltjesMeasure (continuousSquareVariationBracket_spec G hG)

/-- The canonical Stieltjes measure of `VG` identifies the real mass of
`Set.Icc 0 T` with `VG T`. -/
lemma dyadicSquareVariationMeasure_real_Icc_eq
    {G VG : ContinuousMap NNReal ℝ} (hVG : HasSquareVariationAlong G VG)
    (T : NNReal) :
    (squareVariationStieltjesMeasure hVG).real (Set.Icc 0 T) = VG T := by
  simpa using (squareVariationStieltjesMeasure_realizes_path hVG T).symm

/-- Integrating a constant `c` over `[0, T]` against the Stieltjes measure of the
continuous square-variation witness `VG` gives `c * VG T`. -/
lemma dyadicSetIntegral_const_eq_mul_squareVariation
    {G VG : ContinuousMap NNReal ℝ} (hVG : HasSquareVariationAlong G VG)
    (T : NNReal) (c : ℝ) :
    ∫ _ in Set.Icc 0 T, c ∂(squareVariationStieltjesMeasure hVG) = c * VG T := by
  -- Proof comment: reduce the constant integral to the interval mass and rewrite that mass as
  -- the square-variation value `VG T`.
  rw [MeasureTheory.integral_const, smul_eq_mul]
  calc
    ((squareVariationStieltjesMeasure hVG).restrict (Set.Icc 0 T)).real Set.univ * c =
        (squareVariationStieltjesMeasure hVG).real (Set.Icc 0 T) * c := by
          simp
    _ = VG T * c := by
          rw [dyadicSquareVariationMeasure_real_Icc_eq hVG T]
    _ = c * VG T := by
          ring

/-- Integrating the prefix indicator `Set.Icc 0 τ` over `Set.Icc 0 T`
against the canonical Stieltjes measure of `VG` recovers `VG τ` whenever `τ ≤ T`. -/
lemma dyadicSetIntegral_indicator_Icc_eq_squareVariation
    {G VG : ContinuousMap NNReal ℝ} (hVG : HasSquareVariationAlong G VG)
    {τ T : NNReal} (hτT : τ ≤ T) :
    ∫ s in Set.Icc 0 T,
        Set.indicator (Set.Icc 0 τ) (fun _ ↦ (1 : ℝ)) s
          ∂(squareVariationStieltjesMeasure hVG) =
      VG τ := by
  have hinter :
      Set.Icc (0 : NNReal) T ∩ Set.Icc (0 : NNReal) τ = Set.Icc (0 : NNReal) τ := by
    ext s
    constructor
    · intro hs
      exact hs.2
    · intro hs
      exact ⟨⟨hs.1, le_trans hs.2 hτT⟩, hs⟩
  have hinter' :
      Set.Icc (0 : NNReal) τ ∩ Set.Icc (0 : NNReal) T = Set.Icc (0 : NNReal) τ := by
    rw [Set.inter_comm, hinter]
  -- Proof comment: collapse the outer restriction with the inner prefix indicator.
  calc
    ∫ s in Set.Icc 0 T, Set.indicator (Set.Icc 0 τ) (fun _ ↦ (1 : ℝ)) s
          ∂(squareVariationStieltjesMeasure hVG)
        = ∫ s, Set.indicator (Set.Icc 0 τ) (fun _ ↦ (1 : ℝ)) s
            ∂((squareVariationStieltjesMeasure hVG).restrict (Set.Icc 0 T)) := by
              rfl
    _ =
        ∫ s in Set.Icc 0 τ, (1 : ℝ)
          ∂((squareVariationStieltjesMeasure hVG).restrict (Set.Icc 0 T)) := by
          rw [MeasureTheory.integral_indicator measurableSet_Icc]
    _ = ∫ s in Set.Icc 0 τ, (1 : ℝ) ∂(squareVariationStieltjesMeasure hVG) := by
          simp [Measure.restrict_restrict, hinter']
    _ = VG τ := by
          simpa using (squareVariationStieltjesMeasure_realizes_path hVG τ).symm

/-- Integrating a finite prefix-step weight over `Set.Icc 0 T` against
the canonical Stieltjes measure of `VG` evaluates to the corresponding linear combination of
square-variation values. -/
lemma setIntegral_prefixStep_eq_linearCombination
    {ι : Type*} {G VG : ContinuousMap NNReal ℝ} (hVG : HasSquareVariationAlong G VG) (S : Finset ι)
    (τ : ι → NNReal) (a : ι → ℝ) (c : ℝ)
    (T : NNReal)
    (hτ : ∀ i ∈ S, τ i ≤ T) :
    ∫ s,
        (fun t ↦
          c + Finset.sum S (fun i ↦
            a i * Set.indicator (Set.Icc 0 (τ i)) (fun _ ↦ (1 : ℝ)) t)) s
          ∂((squareVariationStieltjesMeasure hVG).restrict (Set.Icc 0 T)) =
      c * VG T + Finset.sum S (fun i ↦ a i * VG (τ i)) := by
  let ν : Measure NNReal := (squareVariationStieltjesMeasure hVG).restrict (Set.Icc 0 T)
  have hconst :
      Integrable (fun _ : NNReal ↦ c) ν := by
    exact integrableOn_const (squareVariationStieltjesMeasure_Icc_lt_top hVG T)
  have hindicator :
      ∀ i : ι,
        Integrable
          (Set.indicator (Set.Icc 0 (τ i)) (fun _ : NNReal ↦ (1 : ℝ))) ν := by
    intro i
    have hone : Integrable (fun _ : NNReal ↦ (1 : ℝ)) ν :=
      integrableOn_const (squareVariationStieltjesMeasure_Icc_lt_top hVG T)
    exact hone.indicator measurableSet_Icc
  have htermInt :
      ∀ i ∈ S,
        Integrable
          (fun s : NNReal ↦
            a i * Set.indicator (Set.Icc 0 (τ i)) (fun _ : NNReal ↦ (1 : ℝ)) s) ν := by
    intro i hi
    exact (hindicator i).const_mul (a i)
  have hsum :
      Integrable
        (fun s : NNReal ↦
          Finset.sum S fun i ↦
            a i * Set.indicator (Set.Icc 0 (τ i)) (fun _ : NNReal ↦ (1 : ℝ)) s) ν := by
    exact integrable_finsetSum S htermInt
  have htermEval :
      ∀ i ∈ S,
        ∫ s, a i * Set.indicator (Set.Icc 0 (τ i)) (fun _ : NNReal ↦ (1 : ℝ)) s ∂ν =
          a i * VG (τ i) := by
    intro i hi
    calc
      ∫ s, a i * Set.indicator (Set.Icc 0 (τ i)) (fun _ ↦ (1 : ℝ)) s ∂ν =
          a i *
            ∫ s, Set.indicator (Set.Icc 0 (τ i)) (fun _ ↦ (1 : ℝ)) s ∂ν := by
              rw [integral_const_mul]
      _ = a i * VG (τ i) := by
            simpa [ν] using
              congrArg (fun r : ℝ ↦ a i * r)
                (dyadicSetIntegral_indicator_Icc_eq_squareVariation hVG (hτ i hi))
  -- Proof comment: expand the prefix-step integrand into its constant part plus finitely many
  -- indicator terms, then integrate termwise and rewrite each interval mass through `VG`.
  calc
    ∫ s,
        (fun t ↦
          c + Finset.sum S (fun i ↦
            a i * Set.indicator (Set.Icc 0 (τ i)) (fun _ ↦ (1 : ℝ)) t)) s ∂ν
        = ∫ s, (fun _ : NNReal ↦ c) s ∂ν +
            ∫ s,
              Finset.sum S fun i ↦
                a i * Set.indicator (Set.Icc 0 (τ i)) (fun _ ↦ (1 : ℝ)) s ∂ν := by
            change
              ∫ s,
                ((fun _ : NNReal ↦ c) s +
                  Finset.sum S fun i ↦
                    a i * Set.indicator (Set.Icc 0 (τ i)) (fun _ ↦ (1 : ℝ)) s) ∂ν =
                _ + _
            rw [integral_add hconst hsum]
    _ = c * VG T +
          ∫ s,
            Finset.sum S fun i ↦
              a i * Set.indicator (Set.Icc 0 (τ i)) (fun _ ↦ (1 : ℝ)) s ∂ν := by
            simpa [ν] using
              congrArg
                (fun r : ℝ ↦
                  r +
                    ∫ s,
                      Finset.sum S fun i ↦
                        a i * Set.indicator (Set.Icc 0 (τ i)) (fun _ ↦ (1 : ℝ)) s ∂ν)
                (dyadicSetIntegral_const_eq_mul_squareVariation hVG T c)
    _ = c * VG T + Finset.sum S fun i ↦
          ∫ s, a i * Set.indicator (Set.Icc 0 (τ i)) (fun _ ↦ (1 : ℝ)) s ∂ν := by
            rw [integral_finsetSum _ htermInt]
    _ = c * VG T + Finset.sum S (fun i ↦ a i * VG (τ i)) := by
          congr 1
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact htermEval i hi

end
