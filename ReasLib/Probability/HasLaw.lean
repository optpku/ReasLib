/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ConditionalProbability

/-!
# Pushforward, conditional and joint laws

A measurable map has the pushforward of the original measure as its law.
Conditioning the original measure on the preimage of a measurable set
conditions the law on that set. For two measurable maps on a common
probability space, their joint law is the pushforward by the paired map.
For a countable target with measurable singletons, a law can also be
identified by the masses of the singleton preimages.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 1, 5 and 8.
* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

universe u v w

variable {Ω : Type*} [MeasurableSpace Ω] {Ω' : Type*} [MeasurableSpace Ω']

/-- A measurable function `X` under a measure `P` has law given by the pushforward `P.map X`. -/
theorem hasLaw_map (P : Measure Ω) {X : Ω → Ω'} (hX : Measurable X) :
    HasLaw X (P.map X) P :=
  ⟨hX.aemeasurable, rfl⟩

/-- If `X` has law `ν` under `P` and `B` is measurable, then under `P` conditioned on
the preimage of `B`, the law of `X` is `ν` conditioned on `B`. -/
theorem HasLaw.cond_preimage {P : Measure Ω} {ν : Measure Ω'} {X : Ω → Ω'}
    {B : Set Ω'} (hX : HasLaw X ν P) (hB : MeasurableSet B) :
    HasLaw X (ν[|B]) P[|X ⁻¹' B] := by
  refine ⟨hX.aemeasurable.mono_ac cond_absolutelyContinuous, ?_⟩
  calc
    P[|X ⁻¹' B].map X = (P.map X)[|B] := by
      rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.map_smul,
        Measure.restrict_map_of_aemeasurable hX.aemeasurable hB,
        Measure.map_apply_of_aemeasurable hX.aemeasurable hB]
    _ = ν[|B] := by rw [hX.map_eq]

/-- Let `B ⊆ A` be measurable sets with `A` of finite measure under `μ`. If `X` has law
`μ` conditioned on `A` under `P`, then under `P` conditioned on the preimage of `B`, the
law of `X` is `μ` conditioned on `B`. The successive conditioning is on `A ∩ B = B`. -/
theorem HasLaw.cond_preimage_of_subset {P : Measure Ω} {μ : Measure Ω'}
    {X : Ω → Ω'} {A B : Set Ω'}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B) (hBA : B ⊆ A)
    (hA_finite : μ A ≠ ⊤) (hX : HasLaw X (μ[|A]) P) :
    HasLaw X (μ[|B]) P[|X ⁻¹' B] := by
  simpa only [cond_cond_eq_cond_inter' hA_meas hB_meas hA_finite, Set.inter_eq_right.mpr hBA]
    using hX.cond_preimage hB_meas

/-- Two maps on a common probability space are jointly distributed when each is measurable. -/
structure JointlyDistributed
    {Ω : Type u} {S : Type v} {T : Type w}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → T) : Prop where
  /-- The first random variable is measurable. -/
  measurable_fst : Measurable X
  /-- The second random variable is measurable. -/
  measurable_snd : Measurable Y

/-- Two measurable maps on the same probability space are jointly distributed. -/
def JointlyDistributed.ofMeasurable
    {Ω : Type u} {S : Type v} {T : Type w}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T}
    (hX : Measurable X) (hY : Measurable Y) : JointlyDistributed μ X Y :=
  ⟨hX, hY⟩

/-- Joint distribution on a common probability space is equivalent to measurability of both maps. -/
theorem jointlyDistributed_iff
    {Ω : Type u} {S : Type v} {T : Type w}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T} :
    JointlyDistributed μ X Y ↔ Measurable X ∧ Measurable Y := by
  constructor
  · intro hXY
    exact ⟨hXY.measurable_fst, hXY.measurable_snd⟩
  · intro hXY
    exact JointlyDistributed.ofMeasurable hXY.1 hXY.2

/-- The joint law of two jointly distributed random variables is the pushforward of the
common probability measure by their paired map. -/
theorem JointlyDistributed.hasLaw_map
    {Ω : Type u} {S : Type v} {T : Type w}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T} (hXY : JointlyDistributed μ X Y) :
    HasLaw (fun ω ↦ (X ω, Y ω)) (Measure.map (fun ω ↦ (X ω, Y ω)) μ) μ :=
  ProbabilityTheory.hasLaw_map μ (hXY.measurable_fst.prodMk hXY.measurable_snd)

/-- On a countable target space, null-measurable singleton fibers already
give almost-everywhere measurability of the function. -/
private theorem aemeasurable_of_countable_preimage_singleton_nullMeasurableSet
    {β : Type*} [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    {f : Ω → β} {μ : Measure Ω}
    (hfiber : ∀ x : β, NullMeasurableSet (f ⁻¹' ({x} : Set β)) μ) :
    AEMeasurable f μ := by
  have hmeas : @Measurable (NullMeasurableSpace Ω μ) β _ _ f := by
    -- Proof comment: in the completed measure space, null-measurable singleton fibers become
    -- genuinely measurable singleton fibers, so `measurable_to_countable'` applies.
    refine measurable_to_countable' ?_
    intro x
    exact hfiber x
  have hnull : NullMeasurable f μ := hmeas
  -- Proof comment: measurable maps on the completed space are null measurable for `μ`, and
  -- countably generated target spaces upgrade null measurability to a.e.-measurability.
  exact hnull.aemeasurable

/-- If a countable-valued random variable has null-measurable singleton
fibers with the correct singleton masses, then those singleton masses determine its full law. -/
theorem hasLaw_of_countable_preimage_singleton
    {β : Type*} [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    {f : Ω → β} {μ : Measure Ω} {ν : Measure β}
    (hfiber : ∀ x : β, NullMeasurableSet (f ⁻¹' ({x} : Set β)) μ)
    (hmass : ∀ x : β, μ (f ⁻¹' ({x} : Set β)) = ν ({x} : Set β)) :
    HasLaw f ν μ := by
  have hf : AEMeasurable f μ :=
    aemeasurable_of_countable_preimage_singleton_nullMeasurableSet hfiber
  refine ⟨hf, ?_⟩
  refine Measure.ext_of_singleton (μ := Measure.map f μ) (ν := ν) ?_
  intro x
  -- Proof comment: on a countable discrete codomain, equality of all singleton masses determines
  -- the whole pushforward measure.
  rw [Measure.map_apply_of_aemeasurable hf (measurableSet_singleton x)]
  exact hmass x

end ProbabilityTheory
