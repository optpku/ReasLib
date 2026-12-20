/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.MetricSpace.Polish
public import ReasLib.Topology.UpperStepTime

/-!
# Progressive measurability of right-continuous processes

A right-continuous process with values in a Polish space is jointly
measurable when each time slice is measurable. For an adapted process,
upper-step approximations on `[0, T]` use only observations through
time `T` and converge pointwise by right continuity. This gives
progressive measurability and makes evaluation at a finite stopping
time measurable in the stopping-time σ-algebra.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open Filter
open MeasureTheory
open scoped MeasureTheory Topology NNReal ENNReal

noncomputable section

universe u v

namespace MeasureTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [PolishSpace E]
variable {X : ℝ≥0 → Ω → E}

/-- On a fixed horizon strip, each upper-step approximation of an adapted process is jointly
measurable with respect to `ℱ T`. -/
lemma upperStep_measurableOnStrip
    {ℱ : Filtration ℝ≥0 inferInstance} {X : ℝ≥0 → Ω → E}
    (hX_adapted : Adapted ℱ X) (T : ℝ≥0) (n : ℕ) :
    Measurable[Subtype.instMeasurableSpace.prod (ℱ T)] fun p : Set.Iic T × Ω ↦
      X (upperStepTimeOn T n p.1) p.2 := by
  let mStrip := (inferInstance : MeasurableSpace (Set.Iic T)).prod (ℱ T)
  let mGrid := (inferInstance : MeasurableSpace ℕ).prod (ℱ T)
  let g : ℕ × Ω → E := fun q ↦ X (min (((q.1 : ℕ) : ℝ≥0) / (n + 1)) T) q.2
  have hg : Measurable[mGrid] g := by
    -- The approximation uses only times bounded by `T`, so each slice is `ℱ T`-measurable.
    refine measurable_from_prod_countable_right (mβ := ℱ T) fun k ↦ ?_
    simpa [g] using
      hX_adapted.measurable_le
        (i := min (((k : ℕ) : ℝ≥0) / (n + 1)) T)
        (j := T)
        (min_le_right _ _)
  have hfst : Measurable[mStrip] (Prod.fst : Set.Iic T × Ω → Set.Iic T) := measurable_fst
  have hidx : Measurable[mStrip] fun p : Set.Iic T × Ω ↦ upperStepIndex n p.1 :=
    (hfst.subtype_val.mul_const (n + 1 : ℝ≥0)).nat_ceil
  have hmap : Measurable[mStrip, mGrid] fun p : Set.Iic T × Ω ↦ (upperStepIndex n p.1, p.2) :=
    hidx.prodMk measurable_snd
  have hcomp :
      (fun p : Set.Iic T × Ω ↦ X (upperStepTimeOn T n p.1) p.2) =
        g ∘ fun p : Set.Iic T × Ω ↦ (upperStepIndex n p.1, p.2) := by
    rfl
  rw [hcomp]
  exact hg.comp hmap

/-- On a fixed horizon strip, the upper-step approximations of a process with right-continuous paths converge
pointwise to the original process. -/
lemma upperStep_tendstoOnStrip
    {X : ℝ≥0 → Ω → E}
    (hX_right_cont : ∀ (ω : Ω) (t : ℝ≥0),
      ContinuousWithinAt (fun s : ℝ≥0 ↦ X s ω) (Set.Ici t) t)
    (T : ℝ≥0) (p : Set.Iic T × Ω) :
    Tendsto (fun n ↦ X (upperStepTimeOn T n p.1) p.2) atTop (𝓝 (X p.1 p.2)) := by
  have htime_tendsto : Tendsto (fun n ↦ upperStepTimeOn T n p.1) atTop (𝓝 (p.1 : ℝ≥0)) := by
    -- Truncation preserves the squeeze to `p.1` because `p.1 ≤ T`.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (p.1 : ℝ≥0)) atTop (𝓝 (p.1 : ℝ≥0)))
      (tendsto_upperStepTime p.1) ?_ ?_
    · exact Filter.Eventually.of_forall fun n ↦ le_min (self_le_upperStepTime n p.1) p.1.2
    · exact Filter.Eventually.of_forall fun n ↦ min_le_left _ _
  have htime_within :
      Tendsto (fun n ↦ upperStepTimeOn T n p.1) atTop (𝓝[Set.Ici (p.1 : ℝ≥0)] p.1) := by
    -- The approximants stay inside the right-neighborhood filter required by right continuity.
    refine tendsto_inf.2 ⟨htime_tendsto, ?_⟩
    exact tendsto_principal.2 <| Filter.Eventually.of_forall fun n ↦
      le_min (self_le_upperStepTime n p.1) p.1.2
  -- Compose the pathwise right continuity with the convergent approximation times.
  have hcont : Tendsto (fun s : ℝ≥0 ↦ X s p.2) (𝓝[Set.Ici (p.1 : ℝ≥0)] p.1) (𝓝 (X p.1 p.2)) :=
    hX_right_cont p.2 p.1
  exact hcont.comp htime_within

/-- An adapted right-continuous process is measurable on every finite
strip `Set.Iic T × Ω` with respect to the σ-algebra `Subtype.instMeasurableSpace.prod (ℱ T)`. -/
lemma measurable_strip_of_adapted_rightContinuous
    {ℱ : Filtration ℝ≥0 inferInstance} {X : ℝ≥0 → Ω → E}
    (hX_adapted : Adapted ℱ X)
    (hX_right_cont : ∀ (ω : Ω) (t : ℝ≥0),
      ContinuousWithinAt (fun s : ℝ≥0 ↦ X s ω) (Set.Ici t) t)
    (T : ℝ≥0) :
    Measurable[Subtype.instMeasurableSpace.prod (ℱ T)] fun p : Set.Iic T × Ω ↦ X p.1 p.2 := by
  -- The strip map is the pointwise limit of measurable upper-step approximations.
  refine @measurable_of_tendsto_metrizable _ _ (Subtype.instMeasurableSpace.prod (ℱ T)) _ _ _ _
    (fun n ↦ fun p : Set.Iic T × Ω ↦ X (upperStepTimeOn T n p.1) p.2) _
    (upperStep_measurableOnStrip hX_adapted T) ?_
  rw [tendsto_pi_nhds]
  intro p
  simpa using upperStep_tendstoOnStrip hX_right_cont T p

/-- If each time slice `X t` is measurable and every sample path is right
continuous on `[0, ∞)`, then the process is jointly measurable as a map on time and sample space.
-/
theorem measurable_uncurry_of_measurable_rightContinuous
    (hX_meas : ∀ t, Measurable (X t))
    (hX_right_cont : ∀ (ω : Ω) (t : ℝ≥0),
      ContinuousWithinAt (fun s : ℝ≥0 ↦ X s ω) (Set.Ici t) t) :
    Measurable (Function.uncurry X) := by
  let ℱ : Filtration ℝ≥0 inferInstance :=
    Filtration.const (ι := ℝ≥0) (m := (inferInstance : MeasurableSpace Ω))
      (inferInstance : MeasurableSpace Ω) le_rfl
  have hX_adapted : Adapted ℱ X := by
    intro t
    exact hX_meas t
  let strip : ℕ → Set (ℝ≥0 × Ω) := fun n ↦ { p | p.1 ≤ (n : ℝ≥0) }
  let stripMap : ∀ n, strip n → E := fun n p ↦ X p.1.1 p.1.2
  have hstrip_meas :
      ∀ n, Measurable (stripMap n) := by
    intro n
    have hbase :
        Measurable fun q : Set.Iic (n : ℝ≥0) × Ω ↦ X q.1 q.2 := by
      -- On each finite strip, use the strip measurability lemma with the constant filtration.
      exact measurable_strip_of_adapted_rightContinuous hX_adapted hX_right_cont (n : ℝ≥0)
    have hcoord :
        Measurable fun p : strip n ↦ ((⟨p.1.1, p.2⟩ : Set.Iic (n : ℝ≥0)), p.1.2) := by
      -- Repackage the subtype `{p | p.1 ≤ n}` as the product `Set.Iic n × Ω`.
      exact (measurable_subtype_coe.fst.subtype_mk).prodMk measurable_subtype_coe.snd
    have hcomp :
        stripMap n = (fun q : Set.Iic (n : ℝ≥0) × Ω ↦ X q.1 q.2) ∘
          fun p : strip n ↦ ((⟨p.1.1, p.2⟩ : Set.Iic (n : ℝ≥0)), p.1.2) := by
      rfl
    rw [hcomp]
    exact hbase.comp hcoord
  have hstrip_eq :
      ∀ (i j) (p : ℝ≥0 × Ω) (hpi : p ∈ strip i) (hpj : p ∈ strip j),
        stripMap i ⟨p, hpi⟩ = stripMap j ⟨p, hpj⟩ := by
    intro i j p hpi hpj
    rfl
  have hcover : ⋃ n, strip n = Set.univ := by
    ext p
    constructor
    · intro _
      simp
    · intro _
      rcases exists_nat_ge p.1 with ⟨n, hn⟩
      exact Set.mem_iUnion.2 ⟨n, hn⟩
  let glued : ℝ≥0 × Ω → E := Set.liftCover strip stripMap hstrip_eq hcover
  have hglued_meas : Measurable glued :=
    measurable_liftCover strip
      (fun n ↦ by
        change MeasurableSet (Prod.fst ⁻¹' Set.Iic (n : ℝ≥0))
        exact measurableSet_Iic.preimage measurable_fst)
      stripMap hstrip_meas hstrip_eq hcover
  have hglued_eq : glued = Function.uncurry X := by
    funext p
    rcases exists_nat_ge p.1 with ⟨n, hn⟩
    exact (Set.liftCover_of_mem (S := strip) (f := stripMap) (hf := hstrip_eq) (hS := hcover) (i := n) (x := p) hn)
  rw [← hglued_eq]
  exact hglued_meas

namespace Adapted

/-- An adapted right-continuous process on a Polish state space is
progressively measurable. -/
theorem progMeasurable_of_rightContinuous
    {ℱ : Filtration ℝ≥0 inferInstance}
    {X : ℝ≥0 → Ω → E}
    (hX_adapted : Adapted ℱ X)
    (hX_right_cont : ∀ (ω : Ω) (t : ℝ≥0),
      ContinuousWithinAt (fun s : ℝ≥0 ↦ X s ω) (Set.Ici t) t) :
    IsStronglyProgressive ℱ X := by
  intro T
  -- The strip measurability lemma matches the definition of progressive measurability.
  exact (measurable_strip_of_adapted_rightContinuous hX_adapted hX_right_cont T).stronglyMeasurable

end Adapted

/-- Evaluating an adapted right-continuous process at a finite stopping time
is measurable with respect to the stopping-time σ-algebra. -/
theorem measurable_stoppedValue_of_adapted_rightContinuous
    {ℱ : Filtration ℝ≥0 inferInstance} {τ : Ω → ℝ≥0}
    (hX_adapted : Adapted ℱ X)
    (hX_right_cont : ∀ (ω : Ω) (t : ℝ≥0),
      ContinuousWithinAt (fun s : ℝ≥0 ↦ X s ω) (Set.Ici t) t)
    (hτ : IsStoppingTime ℱ fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    Measurable[hτ.measurableSpace] (fun ω ↦ X (τ ω) ω) := by
  exact measurable_stoppedValue (hX_adapted.progMeasurable_of_rightContinuous hX_right_cont) hτ

end MeasureTheory
