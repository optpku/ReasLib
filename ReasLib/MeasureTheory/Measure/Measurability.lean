/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Measurability of families of finite measures

A family of finite measures is measurable when evaluation on every set
in a generating π-system is measurable and the π-system contains the
whole space. The same criterion works when the π-system contains all
terms of an increasing exhaustion of the space, since the total mass
is then the supremum of the corresponding measurable evaluations.
-/

public section

open MeasureTheory Set

universe u v

namespace MeasureTheory.Measure

/-- The pushforward of a probability measure along an almost-everywhere measurable map
is a probability measure. -/
theorem isProbabilityMeasure_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (_hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  inferInstance

end MeasureTheory.Measure

namespace MeasureTheory.ProbabilityMeasure

/-- Push forward a probability measure using the almost-everywhere measurability
proof to infer the map. -/
noncomputable abbrev mapAEMeasurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbabilityMeasure α) {f : α → β} (_hf : AEMeasurable f μ) :
    ProbabilityMeasure β :=
  μ.map f

/-- A probability law on a pullback product sigma-algebra is determined
by its pushforward along the full coordinate family. -/
theorem eq_of_map_eq_of_comap_pi
    {Ω : Type*} {ι : Type*} {α : ι → Type*} [mΩ : MeasurableSpace Ω]
    [∀ i, MeasurableSpace (α i)] {P Q : ProbabilityMeasure Ω} {X : Ω → ∀ i, α i}
    (hX :
      mΩ =
        MeasurableSpace.comap X (inferInstance : MeasurableSpace ((i : ι) → α i)))
    (hmap : (P : Measure Ω).map X = (Q : Measure Ω).map X) :
    P = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  have hXm : Measurable X := Measurable.of_comap_le hX.ge
  refine Measure.ext fun s hs ↦ ?_
  have hs' : MeasurableSet[MeasurableSpace.comap X inferInstance] s := hX ▸ hs
  obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs'
  rw [← Measure.map_apply hXm ht, hmap, Measure.map_apply hXm ht]

end MeasureTheory.ProbabilityMeasure

namespace Measurable

variable {Ω₁ : Type u} {Ω₂ : Type v}
variable [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {κ : Ω₁ → Measure Ω₂}
variable {E : Set (Set Ω₂)}

/-- The total mass of a family of measures is measurable if evaluations on `E` are measurable
and `E` contains every term of an increasing sequence whose union is the whole space. -/
private theorem measurable_measure_univ_of_exhaustion
    (hκ : ∀ A ∈ E, Measurable fun ω₁ ↦ κ ω₁ A)
    {En : ℕ → Set Ω₂} (hEn_mono : Monotone En) (hEn_mem : ∀ n, En n ∈ E)
    (hEn_spanning : (⋃ n, En n) = univ) :
    Measurable fun ω₁ ↦ κ ω₁ univ := by
  have hEn_meas : ∀ n, Measurable fun ω₁ ↦ κ ω₁ (En n) := fun n ↦ hκ (En n) (hEn_mem n)
  have h_iSup : Measurable fun ω₁ ↦ ⨆ n, κ ω₁ (En n) := Measurable.iSup hEn_meas
  have h_eq : (fun ω₁ ↦ κ ω₁ univ) = fun ω₁ ↦ ⨆ n, κ ω₁ (En n) := by
    funext ω₁
    have h_union : κ ω₁ (⋃ n, En n) = ⨆ n, κ ω₁ (En n) := hEn_mono.measure_iUnion
    simpa [hEn_spanning] using h_union
  rw [h_eq]
  exact h_iSup

/-- A family `κ` of finite measures is measurable if the section maps `ω₁ ↦ κ ω₁ A` are
measurable for every `A` in a generating π-system `E` containing the whole space. -/
theorem measure_of_isPiSystem_of_univ_mem
    [∀ ω₁, IsFiniteMeasure (κ ω₁)]
    (hgen : ‹MeasurableSpace Ω₂› = MeasurableSpace.generateFrom E) (hE_pi : IsPiSystem E)
    (hκ : ∀ A ∈ E, Measurable fun ω₁ ↦ κ ω₁ A) (h_univ : univ ∈ E) :
    Measurable κ :=
  Measurable.measure_of_isPiSystem hgen hE_pi hκ (hκ univ h_univ)

/-- A family `κ` of finite measures is measurable if the section maps `ω₁ ↦ κ ω₁ A` are
measurable for every `A` in a generating π-system `E` containing every term of an increasing
sequence whose union is the whole space. -/
theorem measure_of_isPiSystem_of_exhaustion
    [∀ ω₁, IsFiniteMeasure (κ ω₁)]
    (hgen : ‹MeasurableSpace Ω₂› = MeasurableSpace.generateFrom E) (hE_pi : IsPiSystem E)
    (hκ : ∀ A ∈ E, Measurable fun ω₁ ↦ κ ω₁ A)
    {En : ℕ → Set Ω₂} (hEn_mono : Monotone En) (hEn_mem : ∀ n, En n ∈ E)
    (hEn_spanning : (⋃ n, En n) = univ) :
    Measurable κ := by
  apply Measurable.measure_of_isPiSystem hgen hE_pi hκ
  exact measurable_measure_univ_of_exhaustion hκ hEn_mono hEn_mem hEn_spanning

end Measurable
