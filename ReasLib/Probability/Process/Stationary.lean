module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import ReasLib.Probability.Independence.IID

import Mathlib.Data.Finset.Pi
import Mathlib.Probability.IdentDistribIndep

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
