/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Analysis.InnerProductSpace.Dual
public import ReasLib.Topology.DenseRange.Pointwise
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Separate tests for strong measurability

A countable set of continuous tests determines a Polish-valued map if the
tests separate points. For a separately continuous family it suffices to
test on a dense sequence. In the other direction, a measurable argument
can be substituted in an almost everywhere continuous family.
-/

public section

open Filter Set Function TopologicalSpace
open scoped Topology

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem aestronglyMeasurable_of_separating_family
    {X Y Z : Type*} [TopologicalSpace X] [Nonempty X] [SeparableSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [TopologicalSpace Z] [PolishSpace Z]
    {f : α → Z} (A : Z → X → Y) (hi : Injective A)
    (hx : ∀ x, Continuous fun z => A z x) (hz : ∀ z, Continuous (A z))
    (h : ∀ x, AEStronglyMeasurable (fun a => A (f a) x) μ) :
    AEStronglyMeasurable f μ := by
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let e : Z → ℕ → Y := fun z n => A z (denseSeq X n)
  have he : MeasurableEmbedding e := by
    apply (continuous_pi fun n => hx (denseSeq X n)).measurableEmbedding
    intro z w hzw
    exact hi ((denseRange_denseSeq X).equalizer (hz z) (hz w) hzw)
  exact (he.aemeasurable_comp_iff.mp
    (aemeasurable_pi_iff.mpr fun n => (h (denseSeq X n)).aemeasurable)).aestronglyMeasurable

/-- Weak measurability implies strong measurability for a separable Hilbert space. -/
theorem aestronglyMeasurable_of_forall_inner
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [SeparableSpace E] {f : α → E}
    (h : ∀ x, AEStronglyMeasurable (fun a => inner 𝕜 (f a) x) μ) :
    AEStronglyMeasurable f μ :=
  aestronglyMeasurable_of_separating_family (inner 𝕜)
    (fun _ _ he => ext_inner_right 𝕜 (congrFun he))
    (fun _ => continuous_id.inner continuous_const)
    (fun _ => continuous_const.inner continuous_id) h

/-- Measurable Riesz representatives from measurable scalar evaluations. -/
theorem aestronglyMeasurable_toDual_symm
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] [SeparableSpace E] {F : α → E →L[𝕜] 𝕜}
    (h : ∀ x, AEStronglyMeasurable (fun a => F a x) μ) :
    AEStronglyMeasurable (fun a => (InnerProductSpace.toDual 𝕜 E).symm (F a)) μ := by
  refine aestronglyMeasurable_of_forall_inner (𝕜 := 𝕜) fun x => ?_
  simpa only [InnerProductSpace.toDual_symm_apply] using h x

theorem aestronglyMeasurable_apply_of_ae_continuous
    {α β γ : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace.PseudoMetrizableSpace γ] {μ : Measure α}
    {F : α → β → γ} (hF : ∀ y, AEStronglyMeasurable (fun a => F a y) μ)
    (hcont : ∀ᵐ a ∂μ, Continuous (F a)) {f : α → β} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun a => F a (f a)) μ := by
  classical
  cases isEmpty_or_nonempty α with
  | inl hα =>
    let := hα
    exact StronglyMeasurable.of_subsingleton_dom.aestronglyMeasurable
  | inr hα =>
    let : Nonempty β := ⟨f (Classical.choice hα)⟩
    have hs (s : SimpleFunc α β) : AEStronglyMeasurable (fun a => F a (s a)) μ := by
      induction s with
      | const y => exact hF y
      | @pcw s t A hA hs ht =>
        have hh := AEStronglyMeasurable.piecewise hA.nullMeasurableSet hs.restrict ht.restrict
        simpa only [SimpleFunc.coe_piecewise, Set.apply_piecewise] using hh
    apply aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (fun n => hs (hf.stronglyMeasurable_mk.approx n))
    filter_upwards [hf.ae_eq_mk, hcont] with a ha hca
    rw [ha]
    exact (hca.tendsto _).comp (hf.stronglyMeasurable_mk.tendsto_approx a)

end MeasureTheory
