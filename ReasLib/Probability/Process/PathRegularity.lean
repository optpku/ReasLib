/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.LeftRightLim
public import ReasLib.Probability.Process.Basic

/-!
# Regularity of sample paths

This module defines almost sure continuity of full sample paths and
pathwise right continuity and càdlàg regularity on nonnegative time.
Càdlàg paths are right continuous and have a left limit at every
positive time. Stopping preserves right continuity, and taking the
difference of two almost surely continuous processes preserves almost
sure continuity when subtraction is continuous.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open Filter
open scoped Topology NNReal ENNReal

noncomputable section

universe u v

namespace ProbabilityTheory

section

open MeasureTheory

universe w

variable {Ω : Type u} [MeasurableSpace Ω]
variable {I : Type v} [TopologicalSpace I]
variable {E : Type w} [TopologicalSpace E]

/-- An indexed process has almost surely continuous paths under `μ` if the full path
`t ↦ X t ω` is continuous for `μ`-almost every sample point `ω`. -/
@[expose] def HasAlmostSurelyContinuousPaths (μ : Measure Ω) (X : I → Ω → E) : Prop :=
  ∀ᵐ ω ∂μ, Continuous (processPath X ω)

/-- A process has almost surely continuous paths under `μ` exactly when the full sample path
is continuous for `μ`-almost every sample point. -/
theorem hasAlmostSurelyContinuousPaths_iff (μ : Measure Ω) (X : I → Ω → E) :
    HasAlmostSurelyContinuousPaths μ X ↔
      ∀ᵐ ω ∂μ, Continuous (processPath X ω) :=
  Iff.rfl

/-- The pointwise difference of two processes with almost surely continuous paths
has almost surely continuous paths. -/
theorem HasAlmostSurelyContinuousPaths.sub [Sub E] [ContinuousSub E]
    {μ : Measure Ω} {X Y : I → Ω → E} (hX : HasAlmostSurelyContinuousPaths μ X)
    (hY : HasAlmostSurelyContinuousPaths μ Y) :
    HasAlmostSurelyContinuousPaths μ (fun t ω ↦ X t ω - Y t ω) := by
  filter_upwards [hX, hY] with ω hωX hωY
  exact hωX.sub hωY

end

variable {E : Type u} [TopologicalSpace E]
variable {Ω : Type v}

/-- A process indexed by nonnegative time has right-continuous paths if each sample path is right
continuous at every time. -/
@[expose] def HasRightContinuousPaths (X : ℝ≥0 → Ω → E) : Prop :=
  ∀ ω : Ω, ∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 ↦ X s ω) (Set.Ici t) t

/-- Unfolding `HasRightContinuousPaths` gives the pointwise right-continuity condition. -/
theorem hasRightContinuousPaths_iff (X : ℝ≥0 → Ω → E) :
    HasRightContinuousPaths X ↔
      ∀ ω : Ω, ∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 ↦ X s ω) (Set.Ici t) t :=
  Iff.rfl

/-- Stopping a process with right-continuous paths at an arbitrary extended nonnegative
time `τ` preserves right continuity of its sample paths. -/
theorem HasRightContinuousPaths.stoppedProcess
    {X : ℝ≥0 → Ω → E} (hX_rc : HasRightContinuousPaths X) {τ : Ω → ℝ≥0∞} :
    HasRightContinuousPaths (MeasureTheory.stoppedProcess X τ) := by
  intro ω t
  by_cases hτtop : τ ω = ⊤
  · -- At an infinite stopping time the sample path is unchanged.
    refine (hX_rc ω t).congr_of_mem (fun s _ ↦ ?_) (Set.mem_Ici.mpr le_rfl)
    apply MeasureTheory.stoppedProcess_eq_of_le
    change (s : ℝ≥0∞) ≤ τ ω
    rw [hτtop]
    exact le_top
  · lift τ ω to ℝ≥0 using hτtop with c hc
    -- At a finite stopping time the sample path is composed with a continuous,
    -- monotone time change that clips each time at c.
    let φ : ℝ≥0 → ℝ≥0 := fun s ↦ min s c
    have hφ_cont : ContinuousWithinAt φ (Set.Ici t) t :=
      (continuous_id.min continuous_const).continuousWithinAt
    have hφ_maps : Set.MapsTo φ (Set.Ici t) (Set.Ici (φ t)) := by
      intro s hs
      exact min_le_min_right c hs
    have hcomp : ContinuousWithinAt (fun s : ℝ≥0 ↦ X (φ s) ω) (Set.Ici t) t :=
      ContinuousWithinAt.comp (hX_rc ω (φ t)) hφ_cont hφ_maps
    have hstop_eq (s : ℝ≥0) : MeasureTheory.stoppedProcess X τ s ω = X (φ s) ω := by
      change X (min (s : ℝ≥0∞) (τ ω)).untopA ω = X (φ s) ω
      rw [← hc, ← ENNReal.coe_min]
      rfl
    exact hcomp.congr_of_mem (fun s _ ↦ hstop_eq s) (Set.mem_Ici.mpr le_rfl)

/-- A path `f : ℝ≥0 → E` is RCLL, or càdlàg, if it is right continuous at every
time and has a strict left limit at every positive time. -/
class IsCadlag (f : ℝ≥0 → E) : Prop where
  /-- The path is right continuous at every time. -/
  right_continuous : ∀ t : ℝ≥0, ContinuousWithinAt f (Set.Ici t) t
  /-- The path has a strict left limit at every positive time. -/
  left_limit : ∀ t : Set.Ioi (0 : ℝ≥0),
    Tendsto f (nhdsWithin (t : ℝ≥0) (Set.Iio (t : ℝ≥0)))
      (𝓝 (Function.leftLim f (t : ℝ≥0)))

/-- A càdlàg path is right continuous. -/
theorem IsCadlag.hasRightContinuous {f : ℝ≥0 → E} (hf : IsCadlag f) :
    ∀ t : ℝ≥0, ContinuousWithinAt f (Set.Ici t) t :=
  match hf with
  | ⟨right_continuous, _⟩ => right_continuous

/-- A process indexed by nonnegative time has càdlàg paths if each sample path is càdlàg. -/
@[expose] def HasCadlagPaths (X : ℝ≥0 → Ω → E) : Prop :=
  ∀ ω : Ω, IsCadlag (fun t ↦ X t ω)

/-- Unfolding `HasCadlagPaths` gives the pointwise càdlàg path condition. -/
theorem hasCadlagPaths_iff (X : ℝ≥0 → Ω → E) :
    HasCadlagPaths X ↔ ∀ ω : Ω, IsCadlag (fun t ↦ X t ω) :=
  Iff.rfl

/-- A process with càdlàg paths has right-continuous paths. -/
theorem HasCadlagPaths.hasRightContinuousPaths {X : ℝ≥0 → Ω → E}
    (hX : HasCadlagPaths X) : HasRightContinuousPaths X :=
  fun ω t ↦ (hX ω).hasRightContinuous t

/-- Constant paths are càdlàg. -/
instance instIsCadlag_const (c : E) : IsCadlag (fun _ ↦ c) := by
  refine ⟨fun _ ↦ continuousWithinAt_const, ?_⟩
  intro t
  exact tendsto_leftLim_of_tendsto (f := fun _ : ℝ≥0 ↦ c) (a := (t : ℝ≥0))
    ⟨c, tendsto_const_nhds⟩

end ProbabilityTheory
