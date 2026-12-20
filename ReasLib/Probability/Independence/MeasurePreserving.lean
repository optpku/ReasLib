/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Independence under measure-preserving pullback

Composing random variables with a measure-preserving map preserves their
independence. The module proves this for a pair and for a jointly independent
indexed family. The measure-preserving property identifies the probabilities
of the original events and their pullbacks, including finite intersections.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

universe v w

variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {Ω' : Type w} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Independence of two random variables is
preserved by pullback along a measure-preserving map. -/
theorem IndepFun.comp_measurePreserving
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {φ : Ω' → Ω} {U : Ω → A} {V : Ω → B}
    (hUV : IndepFun U V P) (hφ : MeasurePreserving φ P' P)
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    IndepFun (fun ω ↦ U (φ ω)) (fun ω ↦ V (φ ω)) P' := by
  let μU : Measure A := P.map U
  let μV : Measure B := P.map V
  have hLawU : HasLaw U μU P := by
    exact ⟨hU, rfl⟩
  have hLawV : HasLaw V μV P := by
    exact ⟨hV, rfl⟩
  have hLawφ : HasLaw φ P P' := hφ.hasLaw
  have hLawPullU : HasLaw (fun ω ↦ U (φ ω)) μU P' := by
    simpa only [Function.comp_def] using hLawU.comp hLawφ
  have hLawPullV : HasLaw (fun ω ↦ V (φ ω)) μV P' := by
    simpa only [Function.comp_def] using hLawV.comp hLawφ
  have hLawJoint : HasLaw (fun ω ↦ (U ω, V ω))
      (μU.prod μV) P := hUV.hasLaw_prod hLawU hLawV
  have hLawPullJoint : HasLaw
      (fun ω ↦ (U (φ ω), V (φ ω))) (μU.prod μV) P' := by
    simpa only [Function.comp_def] using hLawJoint.comp hLawφ
  exact (indepFun_iff_hasLaw_prodMk_prod
    hLawPullU hLawPullV).mpr hLawPullJoint

omit [IsProbabilityMeasure P] in
/-- Mutual independence of an indexed family is
preserved by pullback along a measure-preserving map. -/
theorem iIndepFun.comp_measurePreserving
    {ι : Type*} {A : ι → Type*} [mA : ∀ i, MeasurableSpace (A i)]
    {φ : Ω' → Ω} {U : (i : ι) → Ω → A i}
    (hIndep : iIndepFun U P) (hφ : MeasurePreserving φ P' P)
    (hU : AEMeasurable (fun ω i ↦ U i ω) P) :
    iIndepFun (fun i ω ↦ U i (φ ω)) P' := by
  let μ : (i : ι) → Measure (A i) := fun i ↦ P.map (U i)
  have hLaw (i : ι) : HasLaw (U i) (μ i) P := by
    exact ⟨hU.eval i, rfl⟩
  have hLawφ : HasLaw φ P P' := hφ.hasLaw
  have hLawPull (i : ι) :
      HasLaw (fun ω ↦ U i (φ ω)) (μ i) P' := by
    simpa only [Function.comp_def] using (hLaw i).comp hLawφ
  have hJointLaw : HasLaw (fun ω i ↦ U i ω)
      (Measure.infinitePi μ) P :=
    hIndep.hasLaw_infinitePi hLaw hU
  have hPullJointLaw : HasLaw
      (fun ω i ↦ U i (φ ω)) (Measure.infinitePi μ) P' := by
    simpa only [Function.comp_def] using hJointLaw.comp hLawφ
  have hPullMeasurable : AEMeasurable (fun ω i ↦ U i (φ ω)) P' :=
    hU.comp_quasiMeasurePreserving hφ.quasiMeasurePreserving
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi
    hLawPull hPullMeasurable).mpr hPullJointLaw

end ProbabilityTheory
