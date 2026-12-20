/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import ReasLib.Probability.Independence.IID

public import ReasLib.Data.Stream.Iterate

import ReasLib.MeasureTheory.MeasurableSpace.Pi

import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Data.Finset.Pi
import Mathlib.Probability.IdentDistribIndep

/-!
# Stationary processes and increments

A process is stationary when additive shifts preserve its whole path law.
Stationary increment laws require the law of an increment to be invariant under
translation of its endpoints. This module also defines the joint condition of
stationary and independent increments.

On natural-time path space, stationarity of the coordinate process is equivalent
to the one-sided shift preserving the path measure. An independent and identically
distributed process on a countable left-cancellative additive semigroup is
stationary.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 9 and 20.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

universe u v w

section

variable {Ω : Type u} [MeasurableSpace Ω]
variable {T : Type v} [AddSemigroup T] {E : Type w} [Sub E] [MeasurableSpace E]

/-- A process has stationary increment laws if the increments from `t + r` to `(s + t) + r`
and from `r` to `s + r` have the same law for all times `r`, `s`, and `t`. -/
@[expose] def HasStationaryIncrementLaws
    (X : T → Ω → E) (μ : Measure Ω := by volume_tac) : Prop :=
  ∀ r s t,
    IdentDistrib
      (fun ω ↦ X ((s + t) + r) ω - X (t + r) ω)
      (fun ω ↦ X (s + r) ω - X r ω)
      μ μ

namespace HasStationaryIncrementLaws

variable {X : T → Ω → E} {μ : Measure Ω}

/-- For a process with stationary increment laws, translating the endpoints from `r` and
`s + r` to `t + r` and `(s + t) + r` preserves the law of the increment. -/
theorem identDistrib_increment (hX : HasStationaryIncrementLaws X μ) (r s t : T) :
    IdentDistrib
      (fun ω ↦ X ((s + t) + r) ω - X (t + r) ω)
      (fun ω ↦ X (s + r) ω - X r ω)
      μ μ :=
  hX r s t

end HasStationaryIncrementLaws

end

section

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A process has stationary independent increments if it has both independent increments and
stationary increment laws. -/
@[expose] def HasStationaryIndependentIncrements {T : Type v} [Preorder T] [AddSemigroup T]
    {E : Type w} [Sub E] [MeasurableSpace E] (X : T → Ω → E)
    (μ : Measure Ω := by volume_tac) : Prop :=
  HasIndepIncrements X μ ∧ HasStationaryIncrementLaws X μ

end

section

variable {I : Type u} {Ω : Type v} {E : Type w} [MeasurableSpace Ω] [AddSemigroup I] [MeasurableSpace E]

/-- A process indexed by an additive time set is stationary if every
time shift has the same law as the original process. -/
@[expose] def IsStationaryProcess (X : I → Ω → E) (μ : Measure Ω := by volume_tac) : Prop :=
  ∀ s, IdentDistrib (fun ω t ↦ X (s + t) ω) (fun ω t ↦ X t ω) μ μ

namespace IsStationaryProcess

variable {X : I → Ω → E} {μ : Measure Ω}

/-- A stationary process has the same law as each of its additive time shifts. -/
theorem identDistrib (hX : IsStationaryProcess X μ) (s : I) :
    IdentDistrib (fun ω t ↦ X (s + t) ω) (fun ω t ↦ X t ω) μ μ :=
  hX s

end IsStationaryProcess

/-- The defining condition for stationarity is equality in distribution of the shifted process and
the original process for every time shift. -/
theorem isStationaryProcess_iff (X : I → Ω → E) (μ : Measure Ω := by volume_tac) :
    IsStationaryProcess X μ ↔
      ∀ s, IdentDistrib (fun ω t ↦ X (s + t) ω) (fun ω t ↦ X t ω) μ μ :=
  Iff.rfl

end

section

variable {E : Type w}

/-- Shifting every coordinate by `n` is the `n`th iterate of the one-sided shift. -/
private theorem shiftedPath_eq_iterateTail (n : ℕ) :
    (fun (ω : ℕ → E) (t : ℕ) ↦ Function.eval (n + t) ω) =
      (fun (ω : ℕ → E) (t : ℕ) ↦ Stream'.tail ω t)^[n] := by
  funext ω t
  exact (Stream'.iterate_tail_apply ω n t).symm

variable [MeasurableSpace E]

/-- If the one-sided shift preserves the path measure, every shifted path has the original law. -/
private theorem identDistrib_shiftedPath_of_measurePreservingTail (P : Measure (ℕ → E))
    (hτ : MeasurePreserving (fun (ω : ℕ → E) (t : ℕ) ↦ Stream'.tail ω t) P P) (n : ℕ) :
    IdentDistrib (fun ω t ↦ Function.eval (n + t) ω) (fun ω t ↦ Function.eval t ω) P P := by
  rw [shiftedPath_eq_iterateTail]
  have hn := hτ.iterate n
  exact ⟨hn.measurable.aemeasurable, measurable_id.aemeasurable,
    hn.map_eq.trans (Measure.map_id (μ := P)).symm⟩

/-- If the one-sided shift pushes a path measure forward to itself, the path shifted by
any number of coordinates has the same distribution as the original path. -/
theorem identDistrib_shiftedPath_of_map_tail_eq_self
    (P : Measure (ℕ → E))
    (htail : Measure.map (fun (x : ℕ → E) t ↦ Stream'.tail x t) P = P) (s : ℕ) :
    IdentDistrib (fun x t ↦ x (s + t)) (fun x t ↦ x t) P P :=
  identDistrib_shiftedPath_of_measurePreservingTail P
    ⟨Stream'.measurable_tail, htail⟩ s

/-- On the canonical path space, the coordinate process is stationary exactly when the
one-sided shift preserves the path measure. -/
theorem canonical_process_stationary_iff_measurePreserving_tail (P : Measure (ℕ → E)) :
    IsStationaryProcess Function.eval P ↔
      MeasurePreserving (fun (ω : ℕ → E) (t : ℕ) ↦ Stream'.tail ω t) P P := by
  constructor
  · intro hstationary
    have htailMeas : Measurable (fun (ω : ℕ → E) (t : ℕ) ↦ Stream'.tail ω t) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (i + 1)
    have htailEq : (fun (ω : ℕ → E) (t : ℕ) ↦ Stream'.tail ω t) =
        fun ω t ↦ Function.eval (1 + t) ω := by
      funext ω t
      change ω (t + 1) = ω (1 + t)
      rw [Nat.add_comm]
    refine ⟨htailMeas, ?_⟩
    rw [htailEq]
    exact (hstationary 1).map_eq.trans (Measure.map_id (μ := P))
  · intro hτ n
    exact identDistrib_shiftedPath_of_measurePreservingTail P hτ n

end

/-- The coordinate process under the path law of a stationary natural-time process is stationary. -/
lemma IsStationaryProcess.stationary_pathLaw
    {Ω : Type u} {E : Type w} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℕ → Ω → E} {P : Measure Ω} (hstationary : IsStationaryProcess X P) :
    let ψ : Ω → (ℕ → E) := fun ω n ↦ X n ω
    let Q : Measure (ℕ → E) := Measure.map ψ P
    IsStationaryProcess Function.eval Q := by
  let ψ : Ω → (ℕ → E) := fun ω n ↦ X n ω
  let Q : Measure (ℕ → E) := Measure.map ψ P
  let shift : (ℕ → E) → ℕ → E := fun ω j ↦ Stream'.tail ω j
  have htailMeas : Measurable shift := by
    -- Each shifted coordinate is a coordinate projection, so the tail map is
    -- measurable on path space.
    refine Measurable.of_eval fun i ↦ ?_
    exact measurable_pi_apply (i + 1 : ℕ)
  have htailMap : Measure.map shift Q = Q := by
    -- Stationarity identifies the shifted path map with the original path map in
    -- distribution.
    calc
      Measure.map shift Q = Measure.map (shift ∘ ψ) P := by
        simpa [Q] using
          (AEMeasurable.map_map_of_aemeasurable
            htailMeas.aemeasurable
            (by simpa [ψ] using (hstationary.identDistrib 0).aemeasurable_snd))
      _ = Measure.map (fun ω t ↦ X (1 + t) ω) P := by
        apply congrArg (fun f : Ω → ℕ → E ↦ Measure.map f P)
        funext ω t
        change X (t + 1) ω = X (1 + t) ω
        rw [Nat.add_comm]
      _ = Measure.map ψ P := by
        simpa [Q, ψ] using (hstationary.identDistrib 1).map_eq
      _ = Q := by rfl
  -- The canonical path-space characterization rewrites stationarity as
  -- tail-invariance of the path law.
  exact
    (canonical_process_stationary_iff_measurePreserving_tail Q).mpr
      ⟨htailMeas, htailMap⟩

/-- A process indexed by an additive commutative semigroup is stationary if and only if
for every `s` the whole path `t ↦ X (t + s)` and the original path have the same law under `μ`.
Commutativity makes the right and left shifts agree. -/
theorem isStationaryProcess_iff_right_shift {I : Type u} [AddCommSemigroup I]
    {Ω : Type v} [MeasurableSpace Ω] {E : Type w} [MeasurableSpace E]
    (X : I → Ω → E) (μ : Measure Ω := by volume_tac) :
    IsStationaryProcess X μ ↔
      ∀ s : I, IdentDistrib (fun ω t ↦ X (t + s) ω) (fun ω t ↦ X t ω) μ μ := by
  simpa only [add_comm] using (isStationaryProcess_iff X μ)

variable {I : Type u} {Ω : Type v} {E : Type w} [MeasurableSpace Ω] [AddSemigroup I] [MeasurableSpace E]

/-- A real-valued process has stationary increments if, for all times `r`, `s`, and `t`,
the increment from `t + r` to `(s + t) + r` has the same law as the increment from `r` to `s + r`. -/
@[expose] def HasStationaryIncrements (X : I → Ω → ℝ) (μ : Measure Ω := by volume_tac) : Prop :=
  HasStationaryIncrementLaws X μ

namespace HasStationaryIncrements

variable {X : I → Ω → ℝ} {μ : Measure Ω}

/-- For a process with stationary increments, the increment from `t + r` to `(s + t) + r`
has the same law as the increment from `r` to `s + r`. -/
theorem identDistrib_increment (hX : HasStationaryIncrements X μ) (r s t : I) :
    IdentDistrib
      (fun ω ↦ X ((s + t) + r) ω - X (t + r) ω)
      (fun ω ↦ X (s + r) ω - X r ω)
      μ μ :=
  hX r s t

end HasStationaryIncrements

/-- Stationary increments are characterized by equality in law of the increments from
`t + r` to `(s + t) + r` and from `r` to `s + r`, for all `r`, `s`, and `t`. -/
theorem hasStationaryIncrements_iff (X : I → Ω → ℝ) (μ : Measure Ω := by volume_tac) :
    HasStationaryIncrements X μ ↔
      ∀ r s t,
        IdentDistrib
          (fun ω ↦ X ((s + t) + r) ω - X (t + r) ω)
          (fun ω ↦ X (s + r) ω - X r ω)
          μ μ :=
  Iff.rfl

/-- For a real-valued process, stationary increment laws are equivalent to stationary increments. -/
theorem hasStationaryIncrementLaws_iff_hasStationaryIncrements
    (X : I → Ω → ℝ) (μ : Measure Ω := by volume_tac) :
    HasStationaryIncrementLaws X μ ↔ HasStationaryIncrements X μ :=
  Iff.rfl

section

variable {Ω : Type u} [MeasurableSpace Ω]

/-- For an i.i.d. process indexed by a left-cancellative additive semigroup, any finite set of
coordinates has the same joint law after a common left shift. -/
private theorem identDistrib_restrict_shift_of_isIID
    {T : Type v} [AddLeftCancelSemigroup T] {E : Type w} [MeasurableSpace E]
    (μ : Measure Ω) (X : T → Ω → E) (hX_iid : IsIID X μ) (s : T) (I : Finset T) :
    IdentDistrib
      (fun ω ↦ I.restrict (fun t ↦ X (s + t) ω))
      (fun ω ↦ I.restrict (fun t ↦ X t ω))
      μ μ := by
  -- Proof comment: apply the product-law theorem on the finite subtype `I`, using the i.i.d.
  -- hypothesis for both the coordinate laws and the shifted-family independence.
  have hvec :
      IdentDistrib
        (fun ω ↦ fun j : I ↦ X (s + (j : T)) ω)
        (fun ω ↦ fun j : I ↦ X (j : T) ω)
        μ μ := by
    refine IdentDistrib.pi ?_ ?_ ?_
    · intro j
      exact hX_iid.identDistrib (s + (j : T)) (j : T)
    · simpa using
        hX_iid.iIndepFun.precomp (g := fun j : I ↦ s + (j : T))
          (fun _ _ hab ↦ Subtype.ext (add_left_cancel hab))
    · simpa using hX_iid.iIndepFun.precomp (g := fun j : I ↦ (j : T)) Subtype.val_injective
  -- Proof comment: the coordinate functions on the subtype are exactly the finite restriction maps.
  simpa only [Finset.restrict_def] using hvec

/-- An i.i.d. process on a countable left-cancellative additive semigroup is stationary:
its whole path has the same law after each left shift. -/
theorem _root_.IsIID.isStationaryProcess
    {T : Type v} [AddLeftCancelSemigroup T] [Countable T]
    {E : Type w} [MeasurableSpace E]
    (μ : Measure Ω) (X : T → Ω → E) (hX_iid : IsIID X μ) :
    IsStationaryProcess X μ := by
  intro s
  -- Proof comment: compare the whole shifted path with the original path as countable products of
  -- i.i.d. coordinates.
  refine IdentDistrib.pi ?_ ?_ ?_
  · intro t
    exact hX_iid.identDistrib (s + t) t
  · exact hX_iid.iIndepFun.precomp (g := fun t : T ↦ s + t) (fun _ _ hab ↦ add_left_cancel hab)
  · exact hX_iid.iIndepFun

end

end ProbabilityTheory
