/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu,
  Shangtong Zhang, LeanRLTheory

Portions from LeanRLTheory are copyright (c) 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
and are released under the MIT license as described in LICENSES/LeanRLTheory.LICENSE.
-/

module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Almost-everywhere measurability, maps, and graphs in products

Over a countable first coordinate space with measurable singletons,
almost-everywhere measurable sections assemble into an almost-everywhere
measurable function for the product measure.

Product measures commute with push-forward by pairs of almost-everywhere
measurable maps on s-finite factors.

For an s-finite right factor, the product measure of a coordinate preimage is
the measure of that set times the total mass of the other factor, in coordinate
order. A joint push-forward with an almost-everywhere constant first coordinate
factors as the product of a Dirac measure and the second-coordinate push-forward.

For two s-finite measures, a measurable graph over the second coordinate
has product measure zero if the first measure vanishes on singletons.
Each fiber of the graph then has zero first-coordinate measure.
-/

public section

namespace MeasureTheory

/-- Almost-everywhere measurable sections indexed by a countable measurable space with
measurable singletons assemble into an almost-everywhere measurable function for the
product measure. -/
theorem aemeasurable_from_prod_countable_right
    {ι Ω E : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Ω] [MeasurableSpace E] (μ : Measure ι) (ℙ : Measure Ω)
    (g : ι → Ω → E) (hg : ∀ k, AEMeasurable (g k) ℙ) :
    AEMeasurable (fun output : ι × Ω ↦ g output.1 output.2) (μ.prod ℙ) := by
  let g' : ι → Ω → E := fun k ↦ (hg k).mk (g k)
  have hg'Measurable (k : ι) : Measurable (g' k) :=
    (hg k).measurable_mk
  have hglobalMeasurable :
      Measurable (fun output : ι × Ω ↦ g' output.1 output.2) :=
    measurable_from_prod_countable_right hg'Measurable
  have hsections : ∀ᵐ ω ∂ℙ, ∀ k, g' k ω = g k ω := by
    apply ae_all_iff.mpr
    intro k
    exact (hg k).ae_eq_mk.symm
  have hlifted :
      ∀ᵐ output ∂μ.prod ℙ, ∀ k, g' k output.2 = g k output.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ℙ)).ae hsections
  have hglobalAE :
      (fun output : ι × Ω ↦ g' output.1 output.2) =ᵐ[μ.prod ℙ]
        fun output ↦ g output.1 output.2 := by
    filter_upwards [hlifted] with output houtput
    exact houtput output.1
  exact hglobalMeasurable.aemeasurable.congr hglobalAE

namespace Measure

open scoped ENNReal

/-- A product measure with an atomless first marginal assigns measure
zero to any measurable graph over the second coordinate. -/
lemma prod_graph_eq_zero_of_nullSingleton_fst
    {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    {β : Type*} [MeasurableSpace β] {μ : Measure α} [SFinite μ] [NullSingletonClass μ]
    {ν : Measure β} [SFinite ν]
    {g : β → α} (hg : Measurable g) :
    (μ.prod ν) {p : α × β | p.1 = g p.2} = 0 := by
  have hgraph :
      MeasurableSet {p : α × β | p.1 = g p.2} := by
    simpa using measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  -- Proof comment: integrate the singleton fiber masses over the second coordinate; every fiber is
  -- a singleton in the atomless first marginal.
  rw [Measure.prod_apply_symm hgraph]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  refine Filter.Eventually.of_forall fun b ↦ ?_
  simp [NullSingletonClass.measure_singleton]

/-- The product of two s-finite measures pushed forward by almost-everywhere measurable
maps agrees with the push-forward of the product measure by the pair of maps. -/
lemma map_prod_map_of_aemeasurable {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → γ} {g : β → δ} (hf : AEMeasurable f μ) (hg : AEMeasurable g ν) :
    (μ.map f).prod (ν.map g) =
      (μ.prod ν).map (fun p : α × β => (f p.1, g p.2)) := by
  let f' := hf.mk f
  let g' := hg.mk g
  have hf_map : μ.map f = μ.map f' := Measure.map_congr hf.ae_eq_mk
  have hg_map : ν.map g = ν.map g' := Measure.map_congr hg.ae_eq_mk
  have hpair :
      (fun p : α × β => (f p.1, g p.2)) =ᵐ[μ.prod ν]
        Prod.map f' g' := by
    exact
      ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae_eq_comp hf.ae_eq_mk).prodMk
        ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae_eq_comp hg.ae_eq_mk)
  calc
    (μ.map f).prod (ν.map g)
        = (μ.map f').prod (ν.map g') := by rw [hf_map, hg_map]
    _ = (μ.prod ν).map (Prod.map f' g') :=
        Measure.map_prod_map μ ν hf.measurable_mk hg.measurable_mk
    _ = (μ.prod ν).map (fun p : α × β => (f p.1, g p.2)) :=
        Measure.map_congr hpair.symm

section

variable {α β γ : Type*}
variable [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- For an s-finite right factor `ν`, the measure of the second-coordinate preimage of
any set `A` under `μ.prod ν` is the total mass of `μ` times `ν A`. -/
lemma prod_preimage_snd
    (μ : Measure α) (ν : Measure β) (hν : SFinite ν) (A : Set β) :
    (μ.prod ν) (Prod.snd ⁻¹' A) = μ Set.univ * ν A := by
  rw [← Set.univ_prod, Measure.prod_prod]

/-- For an s-finite right factor `ν`, the measure of the first-coordinate preimage of
any set `A` under `μ.prod ν` is `μ A` times the total mass of `ν`. -/
lemma prod_preimage_fst
    (μ : Measure α) (ν : Measure β) (hν : SFinite ν) (A : Set α) :
    (μ.prod ν) (Prod.fst ⁻¹' A) = μ A * ν Set.univ := by
  rw [← Set.prod_univ, Measure.prod_prod]

/-- If `X` is `μ`-almost everywhere equal to `C`, `Y` is measurable, and the push-forward
of `μ` by `Y` is s-finite, then the joint push-forward by `(X, Y)` is the product of
the Dirac measure at `C` and the push-forward by `Y`. -/
lemma map_prodMk_dirac
    {X : α → β} {Y : α → γ} {μ : Measure α}
    {C : β} (hC : ∀ᵐ a ∂μ, X a = C)
    (hY : Measurable Y) [SFinite (Measure.map Y μ)] :
    (Measure.map (fun a ↦ (X a, Y a)) μ) =
      (Measure.dirac C).prod (Measure.map Y μ) := by
  calc
    μ.map (fun a ↦ (X a, Y a)) = μ.map (fun a ↦ (C, Y a)) :=
      Measure.map_congr (hC.mono fun a ha ↦ congrArg (fun b ↦ (b, Y a)) ha)
    _ = (Measure.dirac C).prod (Measure.map Y μ) := by
      rw [Measure.dirac_prod]
      exact (Measure.map_map measurable_prodMk_left hY).symm

end

end Measure

end MeasureTheory
