/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Moments.EmpiricalMean
public import ReasLib.Probability.LargeDeviations.FiniteAlphabetRate
public import ReasLib.Probability.Sanov
public import ReasLib.Probability.LargeDeviations.Basic
public import ReasLib.MeasureTheory.Measure.Measurability
import Mathlib.Tactic.Positivity

/-!
# Cramér's theorem for a finite alphabet

Let independent, identically distributed observations take values in a
finite alphabet, with each letter realized as a vector in a finite-dimensional
real space. The laws of the empirical means of the first `n + 1` realized
vectors satisfy a large deviations principle at speed `n + 1`. The proof
contracts Sanov's principle along the first-moment map and identifies the rate
with the Legendre transform of the log moment generating function.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 23.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

noncomputable section

universe u v

namespace ProbabilityTheory

/-- The reciprocal of the positive sample count `n + 1` is strictly positive. -/
private theorem reciprocalSucc_pos (n : ℕ) : 0 < ((n + 1 : ℝ)⁻¹) := by
  have hn : 0 < (n + 1 : ℝ) := by
    positivity
  simpa using inv_pos.mpr hn

/-- The positive reciprocal scale `(n + 1)⁻¹` for logarithmic masses at speed `n + 1`. -/
@[expose] def reciprocalSuccScale (n : ℕ) : PositiveParameter :=
  ⟨((n + 1 : ℝ)⁻¹), by exact reciprocalSucc_pos n⟩

/-- An a.e.-measurable independent sequence with common law `μ` admits
a measurable version that preserves both independence and the one-coordinate laws. -/
private theorem measurableIndependentVersionWithLaw {Ω : Type u} [MeasurableSpace Ω] {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : ProbabilityMeasure Ω)
    (μ : ProbabilityMeasure α) (X : ℕ → Ω → α)
    (hXmeas : ∀ n, AEMeasurable (X n) (P : Measure Ω))
    (hindep : iIndepFun X (P : Measure Ω))
    (hLaw : ∀ n, Measure.map (X n) (P : Measure Ω) = (μ : Measure α)) :
    ∃ Y : ℕ → Ω → α,
      (∀ n, Measurable (Y n)) ∧
      (∀ n, X n =ᵐ[(P : Measure Ω)] Y n) ∧
      iIndepFun Y (P : Measure Ω) ∧
      (∀ n, Measure.map (Y n) (P : Measure Ω) = (μ : Measure α)) := by
  let Y : ℕ → Ω → α := fun n ↦ (hXmeas n).mk (X n)
  have hYmeas : ∀ n, Measurable (Y n) := by
    intro n
    exact (hXmeas n).measurable_mk
  have hYae : ∀ n, X n =ᵐ[(P : Measure Ω)] Y n := by
    intro n
    exact (hXmeas n).ae_eq_mk
  have hYindep : iIndepFun Y (P : Measure Ω) := by
    exact hindep.congr hYae
  have hYlaw : ∀ n, Measure.map (Y n) (P : Measure Ω) = (μ : Measure α) := by
    intro n
    calc
      Measure.map (Y n) (P : Measure Ω) = Measure.map (X n) (P : Measure Ω) := by
        simpa using (Measure.map_congr (hYae n).symm)
      _ = (μ : Measure α) := hLaw n
  exact ⟨Y, hYmeas, hYae, hYindep, hYlaw⟩

/-- The KL infimum over a first-moment preimage is bounded by the
infimum of the contracted Sanov rate over the target set. -/
private theorem sInf_klDiv_firstMomentPreimage_le_sInf_sanovRate {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (μ : ProbabilityMeasure α) (v : α → Fin d → ℝ) (s : Set (Fin d → ℝ)) :
    sInf ((fun ν : ProbabilityMeasure α ↦
      (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal)) ''
        ((finiteAlphabetFirstMoment v) ⁻¹' s)) ≤
      sInf ((fun x : Fin d → ℝ ↦ (finiteAlphabetSanovRate μ v x : EReal)) '' s) := by
  -- rewrite the left-hand infimum back to the underlying `ENNReal` infimum, then
  -- compare it with each fiberwise Sanov infimum by the obvious subset inclusion.
  have hLeft :
      sInf ((fun ν : ProbabilityMeasure α ↦
        (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal)) ''
          ((finiteAlphabetFirstMoment v) ⁻¹' s)) =
        ((sInf ((fun ν : ProbabilityMeasure α ↦
          InformationTheory.klDiv (ν : Measure α) (μ : Measure α)) ''
            ((finiteAlphabetFirstMoment v) ⁻¹' s)) : ENNReal) : EReal) := by
    have hImage :
        ((fun ν : ProbabilityMeasure α ↦
          (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal)) ''
            ((finiteAlphabetFirstMoment v) ⁻¹' s)) =
          (((↑) : ENNReal → EReal) '' ((fun ν : ProbabilityMeasure α ↦
            InformationTheory.klDiv (ν : Measure α) (μ : Measure α)) ''
              ((finiteAlphabetFirstMoment v) ⁻¹' s))) := by
      ext y
      constructor
      · rintro ⟨ν, hν, rfl⟩
        exact ⟨InformationTheory.klDiv (ν : Measure α) (μ : Measure α), ⟨ν, hν, rfl⟩, rfl⟩
      · rintro ⟨r, ⟨ν, hν, hr⟩, rfl⟩
        exact ⟨ν, hν, by simpa using hr⟩
    rw [hImage, EReal.sInf_image_coe_ennreal]
  rw [hLeft]
  refine le_sInf ?_
  rintro _ ⟨x, hx, rfl⟩
  change ((sInf ((fun ν : ProbabilityMeasure α ↦
      InformationTheory.klDiv (ν : Measure α) (μ : Measure α)) ''
        ((finiteAlphabetFirstMoment v) ⁻¹' s)) : ENNReal) : EReal) ≤
    (((sInf ((fun ν : ProbabilityMeasure α ↦
        InformationTheory.klDiv (ν : Measure α) (μ : Measure α)) ''
          finiteAlphabetMomentFiber v x)) : ENNReal) : EReal)
  have hENN :
      sInf ((fun ν : ProbabilityMeasure α ↦
        InformationTheory.klDiv (ν : Measure α) (μ : Measure α)) ''
          ((finiteAlphabetFirstMoment v) ⁻¹' s)) ≤
        sInf ((fun ν : ProbabilityMeasure α ↦
          InformationTheory.klDiv (ν : Measure α) (μ : Measure α)) ''
            finiteAlphabetMomentFiber v x) := by
    refine le_sInf ?_
    rintro _ ⟨ν, hνfiber, rfl⟩
    have hPreimage :
        ν ∈ (finiteAlphabetFirstMoment v) ⁻¹' s := by
      change finiteAlphabetFirstMoment v ν ∈ s
      have hνx : finiteAlphabetFirstMoment v ν = x := by
        simpa [finiteAlphabetMomentFiber] using hνfiber
      simpa [hνx] using hx
    exact sInf_le ⟨ν, hPreimage, rfl⟩
  exact_mod_cast hENN

/-- Every point in the first-moment preimage contributes an upper bound
for the contracted Sanov rate at its image. -/
private theorem sInf_sanovRate_le_sInf_klDiv_firstMomentPreimage {α : Type v}
    [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (μ : ProbabilityMeasure α) (v : α → Fin d → ℝ) (s : Set (Fin d → ℝ)) :
    sInf ((fun x : Fin d → ℝ ↦ (finiteAlphabetSanovRate μ v x : EReal)) '' s) ≤
      sInf ((fun ν : ProbabilityMeasure α ↦
        (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal)) ''
          ((finiteAlphabetFirstMoment v) ⁻¹' s)) := by
  refine le_sInf ?_
  rintro _ ⟨ν, hνs, rfl⟩
  have hFiber :
      ν ∈ finiteAlphabetMomentFiber v (finiteAlphabetFirstMoment v ν) := by
    simp [finiteAlphabetMomentFiber]
  have hPointwise :
      finiteAlphabetSanovRate μ v (finiteAlphabetFirstMoment v ν) ≤
        InformationTheory.klDiv (ν : Measure α) (μ : Measure α) := by
    exact sInf_le ⟨ν, hFiber, rfl⟩
  -- evaluate the target infimum at the realized first moment of `ν`, then use the
  -- defining fiberwise infimum bound.
  exact
    le_trans
      (sInf_le ⟨finiteAlphabetFirstMoment v ν, hνs, rfl⟩)
      (by
        have hPointwiseE :
            (finiteAlphabetSanovRate μ v (finiteAlphabetFirstMoment v ν) : EReal) ≤
              (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal) := by
          exact_mod_cast hPointwise
        exact hPointwiseE)

/-- For independent, almost everywhere measurable finite-alphabet observations with common law
`μ`, the laws of the empirical means of the vectors `v (X n)` satisfy the large deviations
principle at speed `n + 1`. The rate is the Legendre transform of the log moment generating
function of the realized law. The empirical mean uses the samples from `0` through `n`. -/
theorem cramer_finiteAlphabet {Ω : Type u} [MeasurableSpace Ω]
    {α : Type v} [MeasurableSpace α] [MeasurableSingletonClass α] {d : ℕ} [Fintype α]
    (P : ProbabilityMeasure Ω) (μ : ProbabilityMeasure α) (v : α → Fin d → ℝ)
    (X : ℕ → Ω → α) (hXmeas : ∀ n, AEMeasurable (X n) (P : Measure Ω)) :
    iIndepFun X (P : Measure Ω) →
      (∀ n, Measure.map (X n) (P : Measure Ω) = (μ : Measure α)) →
      HasLargeDeviationsPrincipleAlong
        (finiteAlphabetEmpiricalMeanLaw P v X hXmeas)
        reciprocalSuccScale
        atTop
        (finiteAlphabetLegendreRate μ v) := by
  intro hindep hLaw
  classical
  -- Local instance justification (proof-local temporary data): Sanov's bounds use the weak topology on probability measures of a discrete alphabet.
  letI : TopologicalSpace α := ⊥
  -- Local instance justification (proof-local temporary data): The weak-topology results require a discreteness witness for the chosen alphabet topology.
  letI : DiscreteTopology α := ⟨rfl⟩
  obtain ⟨Y, hYmeas, hXY, hYindep, hYlaw⟩ :=
    measurableIndependentVersionWithLaw P μ X hXmeas hindep hLaw
  have hYae : ∀ n, AEMeasurable (Y n) (P : Measure Ω) := fun n ↦ (hYmeas n).aemeasurable
  have hMeanLaw :
      ∀ n,
        finiteAlphabetEmpiricalMeanLaw P v X hXmeas n =
          finiteAlphabetEmpiricalMeanLaw P v Y hYae n :=
    finiteAlphabetEmpiricalMeanLaw_congr_ae
      (P := P) (v := v) (X := X) (Y := Y) (hXmeas := hXmeas) (hYmeas := hYae) hXY
  have hMeanLawMeasure :
      (fun n ↦ (finiteAlphabetEmpiricalMeanLaw P v X hXmeas n : Measure (Fin d → ℝ))) =
        fun n ↦ (finiteAlphabetEmpiricalMeanLaw P v Y hYae n : Measure (Fin d → ℝ)) := by
    funext n
    exact congrArg (fun ρ : ProbabilityMeasure (Fin d → ℝ) ↦ (ρ : Measure (Fin d → ℝ)))
      (hMeanLaw n)
  have hident : ∀ n, IdentDistrib (Y n) (Y 0) (P : Measure Ω) (P : Measure Ω) := by
    intro n
    refine
      { aemeasurable_fst := (hYmeas n).aemeasurable
        aemeasurable_snd := (hYmeas 0).aemeasurable
        map_eq := ?_ }
    rw [hYlaw n, hYlaw 0]
  have hμ :
      ProbabilityMeasure.mapAEMeasurable ⟨(P : Measure Ω), inferInstance⟩ (hYmeas 0).aemeasurable = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (Y 0) (P : Measure Ω) = (μ : Measure α)
    exact hYlaw 0
  have hSanov :=
    sanov_empiricalMeasure_largeDeviations
      (P := (P : Measure Ω)) (X := Y) (hX := hYmeas) (μ := μ) hYindep hident hμ
  have hRateEReal :
      ∀ x : Fin d → ℝ,
        (finiteAlphabetSanovRate μ v x : EReal) =
          (finiteAlphabetLegendreRate μ v x : EReal) := by
    intro x
    exact congrArg (fun r : ENNReal ↦ (r : EReal))
      (finiteAlphabetSanovRate_eq_legendreRate (μ := μ) (v := v) (x := x))
  refine
    { lowerSemicontinuous := lowerSemicontinuous_finiteAlphabetLegendreRate μ v
      open_lower_bound := ?_
      closed_upper_bound := ?_ }
  · intro U hU
    have hPreimageOpen : IsOpen ((finiteAlphabetFirstMoment v) ⁻¹' U) :=
      IsOpen.preimage (continuous_finiteAlphabetFirstMoment (v := v)) hU
    have hLower :=
      hSanov.2 ((finiteAlphabetFirstMoment v) ⁻¹' U) hPreimageOpen
    have hScaled :
        scaledLogMassAlong
            (fun n ↦
              (finiteAlphabetEmpiricalMeanLaw P v Y hYae n : Measure (Fin d → ℝ)))
            reciprocalSuccScale
            U =
          fun n : ℕ ↦
            ((n + 1 : ℝ) : EReal)⁻¹ *
              ENNReal.log
                (((empiricalMeasureLaw (P : Measure Ω) Y hYmeas n :
                    Measure (ProbabilityMeasure α))
                  ((finiteAlphabetFirstMoment v) ⁻¹' U))) := by
      funext n
      rw [scaledLogMassAlong_def,
        finiteAlphabetEmpiricalMeanLaw_apply_eq_empiricalMeasureLaw_preimage
          (P := P) (v := v) (Y := Y) (hYmeas := hYmeas)
          (s := U) (hs := hU.measurableSet) (n := n)]
      simp [reciprocalSuccScale, EReal.coe_inv]
    have hRateImageEq :
        ((fun x : Fin d → ℝ ↦ (finiteAlphabetSanovRate μ v x : EReal)) '' U) =
          ((fun x : Fin d → ℝ ↦ (finiteAlphabetLegendreRate μ v x : EReal)) '' U) := by
      ext y
      constructor
      · rintro ⟨x, hxU, rfl⟩
        exact ⟨x, hxU, (hRateEReal x).symm⟩
      · rintro ⟨x, hxU, rfl⟩
        exact ⟨x, hxU, hRateEReal x⟩
    have hInfLe :
        sInf ((fun ν : ProbabilityMeasure α ↦
          (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal)) ''
            ((finiteAlphabetFirstMoment v) ⁻¹' U)) ≤
          sInf ((fun x : Fin d → ℝ ↦
            (finiteAlphabetLegendreRate μ v x : EReal)) '' U) := by
      calc
        sInf ((fun ν : ProbabilityMeasure α ↦
          (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal)) ''
            ((finiteAlphabetFirstMoment v) ⁻¹' U)) ≤
            sInf ((fun x : Fin d → ℝ ↦
              (finiteAlphabetSanovRate μ v x : EReal)) '' U) :=
          sInf_klDiv_firstMomentPreimage_le_sInf_sanovRate (μ := μ) (v := v) (s := U)
        _ = sInf ((fun x : Fin d → ℝ ↦
          (finiteAlphabetLegendreRate μ v x : EReal)) '' U) := by
            rw [hRateImageEq]
    have hLowerExplicit :
        -sInf ((fun x : Fin d → ℝ ↦
            (finiteAlphabetLegendreRate μ v x : EReal)) '' U) ≤
          Filter.liminf
            (fun n : ℕ ↦
              ((n + 1 : ℝ) : EReal)⁻¹ *
                ENNReal.log
                  (((empiricalMeasureLaw (P : Measure Ω) Y hYmeas n :
                      Measure (ProbabilityMeasure α))
                    ((finiteAlphabetFirstMoment v) ⁻¹' U))))
            atTop := by
      -- Sanov gives the lower bound on the first-moment preimage, and the
      -- set-level contraction comparison plus rate identification transports it to the empirical
      -- means of the measurable version `Y`.
      have hNeg :
          -sInf ((fun x : Fin d → ℝ ↦
              (finiteAlphabetLegendreRate μ v x : EReal)) '' U) ≤
            -sInf ((fun ν : ProbabilityMeasure α ↦
              (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal)) ''
                ((finiteAlphabetFirstMoment v) ⁻¹' U)) := by
        rwa [EReal.neg_le_neg_iff]
      calc
        -sInf ((fun x : Fin d → ℝ ↦
            (finiteAlphabetLegendreRate μ v x : EReal)) '' U) ≤
            -sInf ((fun ν : ProbabilityMeasure α ↦
              (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal)) ''
                ((finiteAlphabetFirstMoment v) ⁻¹' U)) := hNeg
        _ ≤
            Filter.liminf
              (fun n : ℕ ↦
                ((n + 1 : ℝ) : EReal)⁻¹ *
                  ENNReal.log
                    (((empiricalMeasureLaw (P : Measure Ω) Y hYmeas n :
                        Measure (ProbabilityMeasure α))
                      ((finiteAlphabetFirstMoment v) ⁻¹' U))))
              atTop := hLower
    have hLowerY :
        -sInf ((fun x : Fin d → ℝ ↦
            (finiteAlphabetLegendreRate μ v x : EReal)) '' U) ≤
          Filter.liminf
            (scaledLogMassAlong
              (fun n ↦
                (finiteAlphabetEmpiricalMeanLaw P v Y hYae n : Measure (Fin d → ℝ)))
              reciprocalSuccScale
              U)
            atTop := by
      simpa [hScaled] using hLowerExplicit
    simpa [hMeanLawMeasure] using hLowerY
  · intro C hC
    have hPreimageClosed : IsClosed ((finiteAlphabetFirstMoment v) ⁻¹' C) :=
      IsClosed.preimage (continuous_finiteAlphabetFirstMoment (v := v)) hC
    have hUpper :=
      hSanov.1 ((finiteAlphabetFirstMoment v) ⁻¹' C) hPreimageClosed
    have hScaled :
        scaledLogMassAlong
            (fun n ↦
              (finiteAlphabetEmpiricalMeanLaw P v Y hYae n : Measure (Fin d → ℝ)))
            reciprocalSuccScale
            C =
          fun n : ℕ ↦
            ((n + 1 : ℝ) : EReal)⁻¹ *
              ENNReal.log
                (((empiricalMeasureLaw (P : Measure Ω) Y hYmeas n :
                    Measure (ProbabilityMeasure α))
                  ((finiteAlphabetFirstMoment v) ⁻¹' C))) := by
      funext n
      rw [scaledLogMassAlong_def,
        finiteAlphabetEmpiricalMeanLaw_apply_eq_empiricalMeasureLaw_preimage
          (P := P) (v := v) (Y := Y) (hYmeas := hYmeas)
          (s := C) (hs := hC.measurableSet) (n := n)]
      simp [reciprocalSuccScale, EReal.coe_inv]
    have hRateImageEq :
        ((fun x : Fin d → ℝ ↦ (finiteAlphabetSanovRate μ v x : EReal)) '' C) =
          ((fun x : Fin d → ℝ ↦ (finiteAlphabetLegendreRate μ v x : EReal)) '' C) := by
      ext y
      constructor
      · rintro ⟨x, hxC, rfl⟩
        exact ⟨x, hxC, (hRateEReal x).symm⟩
      · rintro ⟨x, hxC, rfl⟩
        exact ⟨x, hxC, hRateEReal x⟩
    have hInfLe :
        sInf ((fun x : Fin d → ℝ ↦
          (finiteAlphabetLegendreRate μ v x : EReal)) '' C) ≤
          sInf ((fun ν : ProbabilityMeasure α ↦
            (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal)) ''
              ((finiteAlphabetFirstMoment v) ⁻¹' C)) := by
      calc
        sInf ((fun x : Fin d → ℝ ↦
          (finiteAlphabetLegendreRate μ v x : EReal)) '' C) =
            sInf ((fun x : Fin d → ℝ ↦
              (finiteAlphabetSanovRate μ v x : EReal)) '' C) := by
                rw [← hRateImageEq]
        _ ≤
            sInf ((fun ν : ProbabilityMeasure α ↦
              (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal)) ''
                ((finiteAlphabetFirstMoment v) ⁻¹' C)) :=
          sInf_sanovRate_le_sInf_klDiv_firstMomentPreimage (μ := μ) (v := v) (s := C)
    have hUpperExplicit :
        Filter.limsup
            (fun n : ℕ ↦
              ((n + 1 : ℝ) : EReal)⁻¹ *
                ENNReal.log
                  (((empiricalMeasureLaw (P : Measure Ω) Y hYmeas n :
                      Measure (ProbabilityMeasure α))
                    ((finiteAlphabetFirstMoment v) ⁻¹' C))))
            atTop ≤
          -sInf ((fun x : Fin d → ℝ ↦
            (finiteAlphabetLegendreRate μ v x : EReal)) '' C) := by
      -- the closed bound uses the reverse set-level comparison, because negation
      -- reverses the order between the rate infima.
      have hNeg :
          -sInf ((fun ν : ProbabilityMeasure α ↦
              (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal)) ''
                ((finiteAlphabetFirstMoment v) ⁻¹' C)) ≤
            -sInf ((fun x : Fin d → ℝ ↦
              (finiteAlphabetLegendreRate μ v x : EReal)) '' C) := by
        rwa [EReal.neg_le_neg_iff]
      calc
        Filter.limsup
            (fun n : ℕ ↦
              ((n + 1 : ℝ) : EReal)⁻¹ *
                ENNReal.log
                  (((empiricalMeasureLaw (P : Measure Ω) Y hYmeas n :
                      Measure (ProbabilityMeasure α))
                    ((finiteAlphabetFirstMoment v) ⁻¹' C))))
            atTop ≤
            -sInf ((fun ν : ProbabilityMeasure α ↦
              (InformationTheory.klDiv (ν : Measure α) (μ : Measure α) : EReal)) ''
                ((finiteAlphabetFirstMoment v) ⁻¹' C)) := hUpper
        _ ≤ -sInf ((fun x : Fin d → ℝ ↦
            (finiteAlphabetLegendreRate μ v x : EReal)) '' C) := hNeg
    have hUpperY :
        Filter.limsup
            (scaledLogMassAlong
              (fun n ↦
                (finiteAlphabetEmpiricalMeanLaw P v Y hYae n : Measure (Fin d → ℝ)))
              reciprocalSuccScale
              C)
            atTop ≤
          -sInf ((fun x : Fin d → ℝ ↦
            (finiteAlphabetLegendreRate μ v x : EReal)) '' C) := by
      simpa [hScaled] using hUpperExplicit
    simpa [hMeanLawMeasure] using hUpperY

end ProbabilityTheory
