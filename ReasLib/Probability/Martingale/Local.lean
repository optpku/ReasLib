/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Tactic.MkIffOfInductiveProp
public import ReasLib.Probability.Martingale.DeterministicStopping
public import ReasLib.Probability.Process.Boundedness

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Local martingales

A real-valued process indexed by nonnegative real time is a local martingale up
to a stopping time if it is adapted and admits an increasing sequence of stops
approaching that time almost surely, with each stopped process a uniformly
integrable martingale. The global definition takes the limiting time to be
infinity.

The module relates this definition to approximation by stopped martingales,
including pathwise bounded approximations for continuous processes. It also
shows that a local martingale with an almost sure uniform deterministic bound
is a martingale on a probability space.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ProbabilityTheory

noncomputable section

universe u

namespace ProbabilityTheory

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-- A sequence `τs` localizes a process `M` up to the stopping time `τ` if `τ` and every `τₙ` are
stopping times, `τₙ` increases almost surely to `τ`, and each stopped process `M ^ {τₙ}` is a
uniformly integrable martingale. -/
def IsLocalizingSequenceUpTo (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (τ : Ω → ENNReal) (M : NNReal → Ω → ℝ) (τs : ℕ → Ω → ENNReal) : Prop :=
  IsStoppingTime ℱ τ ∧
    (∀ n : ℕ, IsStoppingTime ℱ (τs n)) ∧
    (∀ᵐ ω ∂μ,
      Monotone (fun n : ℕ ↦ τs n ω) ∧
        Tendsto (fun n : ℕ ↦ τs n ω) atTop (𝓝 (τ ω))) ∧
    ∀ n : ℕ,
      Martingale (stoppedProcess M (τs n)) ℱ μ ∧
        UniformIntegrable (stoppedProcess M (τs n)) 1 μ

-- Proof sketch: unfold `IsLocalizingSequenceUpTo`; the statement is exactly the conjunction of
-- the stopping-time conditions, almost-sure monotone convergence to `τ`, and the uniformly
-- integrable martingale property of each stopped process.
/-- Unfolding `IsLocalizingSequenceUpTo` gives the defining stopping-time, convergence, and stopped
martingale conditions. -/
theorem isLocalizingSequenceUpTo_iff (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (τ : Ω → ENNReal) (M : NNReal → Ω → ℝ) (τs : ℕ → Ω → ENNReal) :
    IsLocalizingSequenceUpTo ℱ μ τ M τs ↔
      IsStoppingTime ℱ τ ∧
        (∀ n : ℕ, IsStoppingTime ℱ (τs n)) ∧
        (∀ᵐ ω ∂μ,
          Monotone (fun n : ℕ ↦ τs n ω) ∧
            Tendsto (fun n : ℕ ↦ τs n ω) atTop (𝓝 (τ ω))) ∧
        ∀ n : ℕ,
          Martingale (stoppedProcess M (τs n)) ℱ μ ∧
            UniformIntegrable (stoppedProcess M (τs n)) 1 μ :=
  Iff.rfl

/-- An adapted real-valued process is a local martingale up to the stopping
time `τ` if it admits a localizing sequence of stopping times increasing almost surely to `τ` for
which each stopped process is a uniformly integrable martingale. -/
def IsLocalMartingaleUpTo (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (τ : Ω → ENNReal) (M : NNReal → Ω → ℝ) : Prop :=
  Adapted ℱ M ∧ ∃ τs : ℕ → Ω → ENNReal, IsLocalizingSequenceUpTo ℱ μ τ M τs

-- Proof sketch: unfold `IsLocalMartingaleUpTo`; the definition is exactly adaptedness together
-- with the existence of a localizing sequence up to `τ`.
/-- `IsLocalMartingaleUpTo ℱ μ τ M` means that `M` is adapted and admits a localizing sequence up
to `τ`. -/
theorem isLocalMartingaleUpTo_iff (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (τ : Ω → ENNReal) (M : NNReal → Ω → ℝ) :
    IsLocalMartingaleUpTo ℱ μ τ M ↔
      Adapted ℱ M ∧ ∃ τs : ℕ → Ω → ENNReal, IsLocalizingSequenceUpTo ℱ μ τ M τs :=
  Iff.rfl

/-- A real-valued process is a continuous local martingale up to the stopping time `τ` if it is a
local martingale up to `τ` and has continuous sample paths. -/
@[mk_iff isContinuousLocalMartingaleUpTo_iff]
structure IsContinuousLocalMartingaleUpTo (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (τ : Ω → ENNReal) (M : NNReal → Ω → ℝ) : Prop where
  local_martingale_upTo : IsLocalMartingaleUpTo ℱ μ τ M
  continuous : ∀ ω : Ω, Continuous (fun t : NNReal ↦ M t ω)

namespace IsContinuousLocalMartingaleUpTo

/-- A continuous local martingale up to `τ` is adapted because its local-martingale-up-to field is
adapted. -/
theorem adapted
    {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} {τ : Ω → ENNReal} {M : NNReal → Ω → ℝ}
    (hM : IsContinuousLocalMartingaleUpTo ℱ μ τ M) :
    Adapted ℱ M :=
  (isLocalMartingaleUpTo_iff ℱ μ τ M).1 hM.local_martingale_upTo |>.1

/-- A continuous local martingale up to `τ` admits a localizing sequence up to `τ` because its
local-martingale-up-to field does. -/
theorem localizing_sequence
    {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} {τ : Ω → ENNReal} {M : NNReal → Ω → ℝ}
    (hM : IsContinuousLocalMartingaleUpTo ℱ μ τ M) :
    ∃ τs : ℕ → Ω → ENNReal, IsLocalizingSequenceUpTo ℱ μ τ M τs :=
  (isLocalMartingaleUpTo_iff ℱ μ τ M).1 hM.local_martingale_upTo |>.2

end IsContinuousLocalMartingaleUpTo

/-- A sequence `τs` localizes `M` if it localizes `M` up to the constant infinite stopping time. -/
abbrev IsMartingaleLocalizingSequence (ℱ : Filtration NNReal mΩ) (μ : Measure Ω) (M : NNReal → Ω → ℝ)
    (τs : ℕ → Ω → ENNReal) : Prop :=
  IsLocalizingSequenceUpTo ℱ μ (fun _ ↦ ∞) M τs

/-- Unfolding `IsMartingaleLocalizingSequence` gives the defining stopping-time, convergence to `∞`, and
stopped-martingale conditions. -/
theorem isLocalizingSequence_iff (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (M : NNReal → Ω → ℝ) (τs : ℕ → Ω → ENNReal) :
    IsMartingaleLocalizingSequence ℱ μ M τs ↔
      (∀ n : ℕ, IsStoppingTime ℱ (τs n)) ∧
        (∀ᵐ ω ∂μ,
          Monotone (fun n : ℕ ↦ τs n ω) ∧
            Tendsto (fun n : ℕ ↦ τs n ω) atTop (𝓝 (∞ : ENNReal))) ∧
        ∀ n : ℕ,
          Martingale (stoppedProcess M (τs n)) ℱ μ ∧
            UniformIntegrable (stoppedProcess M (τs n)) 1 μ := by
  constructor
  · rintro ⟨_, hτs, hlim, hmart⟩
    exact ⟨hτs, hlim, hmart⟩
  · rintro ⟨hτs, hlim, hmart⟩
    exact ⟨by
      intro i
      change MeasurableSet[ℱ i] {ω : Ω | (⊤ : WithTop NNReal) ≤ ↑i}
      simp, hτs, hlim, hmart⟩

/-- A real-valued process is a local martingale if it is a local martingale up to the constant
infinite stopping time. -/
abbrev IsLocalMartingale (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (M : NNReal → Ω → ℝ) : Prop :=
  IsLocalMartingaleUpTo ℱ μ (fun _ ↦ ∞) M

-- Proof sketch: unfold `IsLocalMartingale`; this is the specialization of
-- `IsLocalMartingaleUpTo` to the constant stopping time `∞`.
/-- `IsLocalMartingale ℱ μ M` is the specialization of local martingales up to time `τ` to the
case `τ ≡ ∞`. -/
theorem isLocalMartingale_iff (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (M : NNReal → Ω → ℝ) :
    IsLocalMartingale ℱ μ M ↔
      Adapted ℱ M ∧ ∃ τs : ℕ → Ω → ENNReal, IsMartingaleLocalizingSequence ℱ μ M τs := by
  simpa [IsLocalMartingale, IsMartingaleLocalizingSequence] using
    (isLocalMartingaleUpTo_iff ℱ μ (fun _ ↦ ∞) M)

/-- At each fixed time, the stopped values along a martingale localizing sequence agree eventually
almost surely with the original value and hence converge to it. -/
lemma ae_tendsto_stoppedProcess_at_time_of_localizingSequence
    {μ : Measure Ω} {ℱ : Filtration NNReal mΩ} {M : NNReal → Ω → ℝ}
    {τSeq : ℕ → Ω → ENNReal} (hτSeq : IsMartingaleLocalizingSequence ℱ μ M τSeq) (u : NNReal) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ stoppedProcess M (τSeq n) u ω) atTop (𝓝 (M u ω)) := by
  rcases (isLocalizingSequence_iff ℱ μ M τSeq).1 hτSeq with ⟨_, hlim, _⟩
  filter_upwards [hlim] with ω hω
  rcases hω with ⟨_, hωtendsto⟩
  -- Convergence of `τₙ ω` to `∞` forces eventual release of the stopping at every fixed time `u`.
  have hu_eventually : ∀ᶠ n in atTop, (u : ENNReal) ≤ τSeq n ω :=
    (ENNReal.tendsto_nhds_top_iff_nnreal.1 hωtendsto u).mono fun _ hn ↦ le_of_lt hn
  have hEventuallyEq :
      (fun n ↦ stoppedProcess M (τSeq n) u ω) =ᶠ[atTop] fun _ ↦ M u ω :=
    hu_eventually.mono fun _ hn ↦ stoppedProcess_eq_of_le hn
  exact Tendsto.congr' hEventuallyEq.symm tendsto_const_nhds

/-- For a finite measure and a deterministic time-uniform almost-sure bound, the fixed-time set
integrals along a martingale localizing sequence converge to the original set integral on any
set measurable at a filtration time. -/
lemma tendsto_setIntegral_stoppedProcess_at_time
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration NNReal mΩ} {M : NNReal → Ω → ℝ}
    {s u : NNReal} {A : Set Ω} (_ : MeasurableSet[ℱ s] A) (hbounded : BoundedInTimeAe μ M)
    {τSeq : ℕ → Ω → ENNReal} (hτSeq : IsMartingaleLocalizingSequence ℱ μ M τSeq) :
    Tendsto (fun n ↦ ∫ ω in A, stoppedProcess M (τSeq n) u ω ∂μ) atTop
      (𝓝 (∫ ω in A, M u ω ∂μ)) := by
  rcases boundedInTimeAe_exists_nonneg_bound hbounded with ⟨C, _, hC⟩
  rcases (isLocalizingSequence_iff ℱ μ M τSeq).1 hτSeq with ⟨_, _, hMart⟩
  have hBoundInt : Integrable (fun _ : Ω ↦ C) (μ.restrict A) := integrable_const C
  have hMeas :
      ∀ n, AEStronglyMeasurable (fun ω ↦ stoppedProcess M (τSeq n) u ω) (μ.restrict A) := by
    intro n
    exact (((hMart n).1.integrable u).mono_measure (Measure.restrict_le_self)).aestronglyMeasurable
  have hBound :
      ∀ n, ∀ᵐ ω ∂(μ.restrict A), ‖stoppedProcess M (τSeq n) u ω‖ ≤ C := by
    intro n
    filter_upwards [ae_restrict_of_ae hC] with ω hω
    simp only [stoppedProcess, Real.norm_eq_abs]
    exact hω _
  have hLim :
      ∀ᵐ ω ∂(μ.restrict A), Tendsto (fun n ↦ stoppedProcess M (τSeq n) u ω) atTop (𝓝 (M u ω)) :=
    ae_restrict_of_ae (ae_tendsto_stoppedProcess_at_time_of_localizingSequence hτSeq u)
  -- Work on the restricted measure so the set integral becomes an ordinary integral.
  exact tendsto_integral_of_dominated_convergence (fun _ : Ω ↦ C)
    hMeas hBoundInt hBound hLim

/-- For a finite measure, a process with a deterministic time-uniform almost-sure bound and a
martingale localizing sequence has equal set integrals at times `s ≤ t` on sets measurable at `s`. -/
lemma setIntegral_eq_of_bounded_localizingSequence
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration NNReal mΩ} {M : NNReal → Ω → ℝ}
    {s t : NNReal} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A)
    (hbounded : BoundedInTimeAe μ M) {τSeq : ℕ → Ω → ENNReal}
    (hτSeq : IsMartingaleLocalizingSequence ℱ μ M τSeq) :
    ∫ ω in A, M t ω ∂μ = ∫ ω in A, M s ω ∂μ := by
  rcases (isLocalizingSequence_iff ℱ μ M τSeq).1 hτSeq with ⟨_, _, hMart⟩
  have hEqStopped :
      ∀ n,
        ∫ ω in A, stoppedProcess M (τSeq n) t ω ∂μ =
          ∫ ω in A, stoppedProcess M (τSeq n) s ω ∂μ := by
    intro n
    -- Each stopped process is a martingale, so its set integrals already agree.
    simpa using ((hMart n).1.setIntegral_eq hst hA).symm
  have htendsto :
      Tendsto (fun n ↦ ∫ ω in A, stoppedProcess M (τSeq n) t ω ∂μ) atTop
        (𝓝 (∫ ω in A, M t ω ∂μ)) :=
    tendsto_setIntegral_stoppedProcess_at_time hA hbounded hτSeq
  have hstendsto :
      Tendsto (fun n ↦ ∫ ω in A, stoppedProcess M (τSeq n) s ω ∂μ) atTop
        (𝓝 (∫ ω in A, M s ω ∂μ)) :=
    tendsto_setIntegral_stoppedProcess_at_time hA hbounded hτSeq
  have hstendsto' :
      Tendsto (fun n ↦ ∫ ω in A, stoppedProcess M (τSeq n) t ω ∂μ) atTop
        (𝓝 (∫ ω in A, M s ω ∂μ)) := by
    refine Tendsto.congr' (Filter.Eventually.of_forall fun n ↦ (hEqStopped n).symm) hstendsto
  exact tendsto_nhds_unique htendsto hstendsto'

/-- A real-valued local martingale on a probability space is a martingale if a single
deterministic constant bounds its absolute value at all times outside one null set. -/
theorem martingale_of_bounded_local_martingale
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration NNReal mΩ} {M : NNReal → Ω → ℝ}
    (hlocal : IsLocalMartingale ℱ μ M)
    (hbounded : BoundedInTimeAe μ M) :
    Martingale M ℱ μ := by
  rcases (isLocalMartingale_iff ℱ μ M).1 hlocal with ⟨hadapted, τSeq, hτSeq⟩
  have hstrong : StronglyAdapted ℱ M := hadapted.stronglyAdapted
  have hInt : ∀ u : NNReal, Integrable (M u) μ := by
    intro u
    -- The deterministic pathwise bound gives integrability of every time slice.
    refine integrable_at_time_of_boundedInTimeAe u hbounded ?_
    exact ((hstrong u).mono (ℱ.le u)).aestronglyMeasurable
  have hSub : Submartingale M ℱ μ := by
    refine submartingale_of_setIntegral_le hstrong hInt ?_
    intro s t hst A hA
    -- Pass the stopped martingale identities to the limit on each `A ∈ ℱ s`.
    exact le_of_eq <|
      (setIntegral_eq_of_bounded_localizingSequence hst hA hbounded hτSeq).symm
  have hSubNeg : Submartingale (-M) ℱ μ := by
    refine submartingale_of_setIntegral_le hstrong.neg (fun u ↦ (hInt u).neg) ?_
    intro s t hst A hA
    have hEq :
        ∫ ω in A, M t ω ∂μ = ∫ ω in A, M s ω ∂μ :=
      setIntegral_eq_of_bounded_localizingSequence hst hA hbounded hτSeq
    -- Apply the same set-integral identity to the negated process to get a supermartingale.
    apply le_of_eq
    simpa only [Pi.neg_apply, integral_neg] using congrArg Neg.neg hEq.symm
  have hSuper : Supermartingale M ℱ μ := by
    simpa using hSubNeg.neg
  exact (martingale_iff).2 ⟨hSuper, hSub⟩

/-- A real-valued martingale indexed by nonnegative real time on a probability space is a local
martingale. The deterministic integer times increase to infinity, and each corresponding stopped
process is a uniformly integrable martingale. -/
theorem _root_.MeasureTheory.Martingale.isLocalMartingale
    {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : NNReal → Ω → ℝ} (hM : Martingale M ℱ μ) :
    IsLocalMartingale ℱ μ M := by
  refine (isLocalMartingale_iff ℱ μ M).2 ⟨hM.stronglyAdapted.adapted, ?_⟩
  let τs : ℕ → Ω → ENNReal := fun n _ ↦ (n : ENNReal)
  refine ⟨τs, (isLocalizingSequence_iff ℱ μ M τs).2 ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n
    change IsStoppingTime ℱ (fun _ ↦ WithTop.some (n : NNReal))
    exact isStoppingTime_const ℱ (n : NNReal)
  · refine Filter.Eventually.of_forall fun _ ↦ ?_
    refine ⟨?_, ?_⟩
    · intro a b hab
      simpa [τs] using (show (a : ENNReal) ≤ (b : ENNReal) by exact_mod_cast hab)
    · simpa [τs] using ENNReal.tendsto_nat_nhds_top
  · intro n
    simpa [τs] using
      martingaleUniformIntegrable_stoppedProcessConstTime (μ := μ) (ℱ := ℱ) hM (n : NNReal)

/-- A real-valued process is a continuous local martingale if it is a local
martingale and has continuous sample paths. -/
@[mk_iff isContinuousLocalMartingale_iff]
structure IsContinuousLocalMartingale (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (M : NNReal → Ω → ℝ) : Prop where
  local_martingale : IsLocalMartingale ℱ μ M
  continuous : ∀ ω : Ω, Continuous (fun t : NNReal ↦ M t ω)

namespace IsContinuousLocalMartingale

/-- A continuous local martingale is adapted because its local-martingale field is adapted. -/
theorem adapted {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} {M : NNReal → Ω → ℝ}
    (hM : IsContinuousLocalMartingale ℱ μ M) :
    Adapted ℱ M :=
  (isLocalMartingale_iff ℱ μ M).1 hM.local_martingale |>.1

/-- A continuous local martingale admits a localizing sequence because its local-martingale field
does. -/
theorem localizing_sequence {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} {M : NNReal → Ω → ℝ}
    (hM : IsContinuousLocalMartingale ℱ μ M) :
    ∃ τs : ℕ → Ω → ENNReal, IsMartingaleLocalizingSequence ℱ μ M τs :=
  (isLocalMartingale_iff ℱ μ M).1 hM.local_martingale |>.2

/-- A continuous local martingale is a continuous local martingale up to the constant horizon ∞. -/
def toUpToTop {ℱ : Filtration NNReal mΩ} {μ : Measure Ω} {M : NNReal → Ω → ℝ}
    (hM : IsContinuousLocalMartingale ℱ μ M) :
    IsContinuousLocalMartingaleUpTo ℱ μ (fun _ ↦ ∞) M :=
  ⟨hM.local_martingale, hM.continuous⟩

end IsContinuousLocalMartingale

/-- A continuous local martingale up to the constant horizon ∞ is a continuous local martingale. -/
def IsContinuousLocalMartingaleUpTo.toGlobal {ℱ : Filtration NNReal mΩ} {μ : Measure Ω}
    {M : NNReal → Ω → ℝ} (hM : IsContinuousLocalMartingaleUpTo ℱ μ (fun _ ↦ ∞) M) :
    IsContinuousLocalMartingale ℱ μ M :=
  ⟨hM.local_martingale_upTo, hM.continuous⟩

/-- The set `𝓜_{loc,c}` of continuous local martingales for the filtration `ℱ` and measure `μ`. -/
abbrev Mlocc (ℱ : Filtration NNReal mΩ) (μ : Measure Ω) :
    Set (NNReal → Ω → ℝ) :=
  {M | IsContinuousLocalMartingale ℱ μ M}

/-- Membership in `Mlocc ℱ μ` is equivalent to being a continuous local martingale for `ℱ` and `μ`. -/
theorem mem_Mlocc_iff (ℱ : Filtration NNReal mΩ) (μ : Measure Ω) (M : NNReal → Ω → ℝ) :
    M ∈ Mlocc ℱ μ ↔ IsContinuousLocalMartingale ℱ μ M :=
  Iff.rfl

variable {μ : Measure Ω}
variable {M : NNReal → Ω → ℝ} {τ : Ω → ENNReal}
variable {ℱ : Filtration NNReal mΩ}

/-- A sequence of stopping times approximates the stopping time `τ` if, almost surely,
it is increasing and converges to `τ`. -/
def IsStoppingTimeApproximationUpTo
    (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (τSeq : ℕ → Ω → ENNReal) (τ : Ω → ENNReal) : Prop :=
  IsStoppingTime ℱ τ ∧
    (∀ n : ℕ, IsStoppingTime ℱ (τSeq n)) ∧
    ∀ᵐ ω ∂μ,
      Monotone (fun n ↦ τSeq n ω) ∧
        Tendsto (fun n ↦ τSeq n ω) atTop (𝓝 (τ ω))

/-- `M` admits an almost surely increasing stopping-time approximation to `τ` whose stopped
processes are martingales. -/
def HasStoppedMartingaleApproximationUpTo
    (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (τ : Ω → ENNReal) (M : NNReal → Ω → ℝ) : Prop :=
  ∃ τSeq : ℕ → Ω → ENNReal,
    IsStoppingTimeApproximationUpTo ℱ μ τSeq τ ∧
      ∀ n : ℕ, Martingale (stoppedProcess M (τSeq n)) ℱ μ

/-- Unfolding `HasStoppedMartingaleApproximationUpTo` gives the approximation and martingale
conditions. -/
theorem hasStoppedMartingaleApproximationUpTo_iff
    (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (τ : Ω → ENNReal) (M : NNReal → Ω → ℝ) :
    HasStoppedMartingaleApproximationUpTo ℱ μ τ M ↔
      ∃ τSeq : ℕ → Ω → ENNReal,
        IsStoppingTimeApproximationUpTo ℱ μ τSeq τ ∧
          ∀ n : ℕ, Martingale (stoppedProcess M (τSeq n)) ℱ μ :=
  Iff.rfl

/-- `M` admits an almost surely increasing stopping-time approximation to `τ` whose stopped
processes are pathwise bounded martingales. -/
def HasPathwiseBoundedStoppedMartingaleApproximationUpTo
    (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (τ : Ω → ENNReal) (M : NNReal → Ω → ℝ) : Prop :=
  ∃ τSeq : ℕ → Ω → ENNReal,
    IsStoppingTimeApproximationUpTo ℱ μ τSeq τ ∧
      ∀ n : ℕ,
        Martingale (stoppedProcess M (τSeq n)) ℱ μ ∧
          IsPathwiseBoundedProcess (stoppedProcess M (τSeq n))

/-- Unfolding `HasPathwiseBoundedStoppedMartingaleApproximationUpTo` gives the approximation,
martingale, and sample-path boundedness conditions. -/
theorem hasPathwiseBoundedStoppedMartingaleApproximationUpTo_iff
    (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (τ : Ω → ENNReal) (M : NNReal → Ω → ℝ) :
    HasPathwiseBoundedStoppedMartingaleApproximationUpTo ℱ μ τ M ↔
      ∃ τSeq : ℕ → Ω → ENNReal,
        IsStoppingTimeApproximationUpTo ℱ μ τSeq τ ∧
          ∀ n : ℕ,
            Martingale (stoppedProcess M (τSeq n)) ℱ μ ∧
              IsPathwiseBoundedProcess (stoppedProcess M (τSeq n)) :=
  Iff.rfl

/-- `M` admits an almost surely increasing stopping-time approximation to `τ` whose stopped
processes are martingales and are each bounded by a single deterministic constant. -/
def HasBoundedStoppedMartingaleApproximationUpTo
    (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (τ : Ω → ENNReal) (M : NNReal → Ω → ℝ) : Prop :=
  ∃ τSeq : ℕ → Ω → ENNReal,
    IsStoppingTimeApproximationUpTo ℱ μ τSeq τ ∧
      ∀ n : ℕ,
        Martingale (stoppedProcess M (τSeq n)) ℱ μ ∧
          IsBoundedProcess (stoppedProcess M (τSeq n))

/-- Unfolding `HasBoundedStoppedMartingaleApproximationUpTo` gives the approximation, martingale,
and deterministic boundedness conditions. -/
theorem hasBoundedStoppedMartingaleApproximationUpTo_iff
    (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (τ : Ω → ENNReal) (M : NNReal → Ω → ℝ) :
    HasBoundedStoppedMartingaleApproximationUpTo ℱ μ τ M ↔
      ∃ τSeq : ℕ → Ω → ENNReal,
        IsStoppingTimeApproximationUpTo ℱ μ τSeq τ ∧
          ∀ n : ℕ,
            Martingale (stoppedProcess M (τSeq n)) ℱ μ ∧
              IsBoundedProcess (stoppedProcess M (τSeq n)) :=
  Iff.rfl

/-- A deterministically bounded stopped-martingale approximation is pathwise bounded along the
same stopping sequence. -/
theorem HasBoundedStoppedMartingaleApproximationUpTo.toPathwise
    (h : HasBoundedStoppedMartingaleApproximationUpTo ℱ μ τ M) :
    HasPathwiseBoundedStoppedMartingaleApproximationUpTo ℱ μ τ M := by
  rcases h with ⟨τSeq, hApprox, hBounded⟩
  refine ⟨τSeq, hApprox, ?_⟩
  intro n
  exact ⟨(hBounded n).1, ((hBounded n).2).isPathwiseBounded⟩

namespace IsLocalizingSequenceUpTo

/-- Every localizing sequence up to `τ` yields the underlying stopping-time approximation to `τ`.
-/
theorem stoppingTimeApproximationUpTo
    {τ : Ω → ENNReal} {M : NNReal → Ω → ℝ} {τSeq : ℕ → Ω → ENNReal} :
    IsLocalizingSequenceUpTo ℱ μ τ M τSeq →
      IsStoppingTimeApproximationUpTo ℱ μ τSeq τ := by
  rintro ⟨hτ, hτSeq, hlim, _⟩
  exact ⟨hτ, hτSeq, hlim⟩

end IsLocalizingSequenceUpTo

/-- Clipping a stopping-time approximation by the deterministic horizon
`n` termwise still yields an almost surely increasing approximation to the same terminal stopping
time `τ`. -/
lemma stoppingTimeApproximationUpTo_minConst
    {τSeq : ℕ → Ω → ENNReal}
    (hApprox : IsStoppingTimeApproximationUpTo ℱ μ τSeq τ) :
    IsStoppingTimeApproximationUpTo ℱ μ
      (fun n ω ↦ min (τSeq n ω) (n : ENNReal)) τ := by
  rcases hApprox with ⟨hτ, hτSeq, hlim⟩
  refine ⟨hτ, ?_, ?_⟩
  · intro n
    exact (hτSeq n).min_const n
  · filter_upwards [hlim] with ω hω
    rcases hω with ⟨hmono, htendsto⟩
    refine ⟨?_, ?_⟩
    · intro a b hab
      exact min_le_min (hmono hab) (by exact_mod_cast hab)
    · -- Proof comment: `τₙ ω → τ ω` and the deterministic horizons `n` tend to `∞`, so their
      -- pointwise minima still converge to `τ ω`.
      have hpair :
          Tendsto (fun n : ℕ ↦ (τSeq n ω, (n : ENNReal))) atTop (𝓝 (τ ω, (∞ : ENNReal))) :=
        Filter.Tendsto.prodMk_nhds htendsto ENNReal.tendsto_nat_nhds_top
      have hmin : Continuous fun p : ENNReal × ENNReal ↦ min p.1 p.2 :=
        continuous_fst.inf continuous_snd
      have hmin_tendsto :
          Tendsto (fun p : ENNReal × ENNReal ↦ min p.1 p.2)
            (𝓝 (τ ω, (∞ : ENNReal))) (𝓝 (min (τ ω) (∞ : ENNReal))) :=
        hmin.continuousAt.tendsto
      simpa only [Function.comp_def, min_eq_left le_top] using hmin_tendsto.comp hpair


/-- On a probability space, clipping the approximating stopping times at deterministic
horizons gives a pathwise bounded stopped-martingale approximation for a process with continuous
sample paths. -/
lemma HasStoppedMartingaleApproximationUpTo.toPathwiseBounded
    [IsProbabilityMeasure μ]
    (hM_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ M t ω)
    (hApproxMart : HasStoppedMartingaleApproximationUpTo ℱ μ τ M) :
    HasPathwiseBoundedStoppedMartingaleApproximationUpTo ℱ μ τ M := by
  rcases hApproxMart with ⟨τSeq, hApprox, hMart⟩
  let σ : ℕ → Ω → ENNReal := fun n ω ↦ min (τSeq n ω) (n : ENNReal)
  have hApproxσ : IsStoppingTimeApproximationUpTo ℱ μ σ τ :=
    stoppingTimeApproximationUpTo_minConst hApprox
  refine ⟨σ, hApproxσ, ?_⟩
  intro n
  have hDoubleStop :
      stoppedProcess (stoppedProcess M (τSeq n)) (fun _ ↦ (n : ENNReal)) =
        stoppedProcess M (σ n) := by
    -- Proof comment: stopping `M ^ {τₙ}` once more at the deterministic time `n` is the same as
    -- stopping `M` at the clipped time `τₙ ∧ n`.
    have hStop :
        stoppedProcess (stoppedProcess M (τSeq n)) (fun _ ↦ (n : ENNReal)) =
          stoppedProcess M (fun ω ↦ min ((fun _ ↦ (n : ENNReal)) ω) (τSeq n ω)) :=
      stoppedProcess_stoppedProcess'
    exact hStop.trans (congrArg (stoppedProcess M) (funext fun ω ↦ min_comm _ _))
  have hStoppedMart :
      Martingale (stoppedProcess M (σ n)) ℱ μ := by
    have hDetStop :
        Martingale (stoppedProcess (stoppedProcess M (τSeq n)) (fun _ ↦ (n : ENNReal))) ℱ μ ∧
          UniformIntegrable
            (stoppedProcess (stoppedProcess M (τSeq n)) (fun _ ↦ (n : ENNReal))) 1 μ :=
      martingaleUniformIntegrable_stoppedProcessConstTime (hMart n) n
    exact hDoubleStop ▸ hDetStop.1
  have hStoppedBounded :
      IsPathwiseBoundedProcess (stoppedProcess M (σ n)) := by
    -- Proof comment: `σₙ ≤ n` pointwise, so the stopped path only explores the compact interval
    -- `[0, n]`, where continuity makes each sample path bounded.
    refine isPathwiseBoundedProcess_stoppedProcess_of_le_const hM_cont n ?_
    intro ω
    exact min_le_right _ _
  exact ⟨hStoppedMart, hStoppedBounded⟩

/-- On a probability space, for a continuous adapted process `M` and a stopping time `τ`,
being a local martingale up to `τ` is equivalent to
admitting an almost surely increasing sequence of stopping times converging to `τ` whose stopped
processes are martingales. -/
theorem isLocalMartingaleUpTo_iff_hasStoppedApproximation
    [IsProbabilityMeasure μ]
    (hM_adapted : Adapted ℱ M)
    (_hM_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ M t ω) :
    IsLocalMartingaleUpTo ℱ μ τ M ↔ HasStoppedMartingaleApproximationUpTo ℱ μ τ M := by
  constructor
  · intro hLocal
    rcases (isLocalMartingaleUpTo_iff ℱ μ τ M).1 hLocal with ⟨_, τSeq, hSeq⟩
    have hApprox : IsStoppingTimeApproximationUpTo ℱ μ τSeq τ :=
      IsLocalizingSequenceUpTo.stoppingTimeApproximationUpTo hSeq
    rcases hSeq with ⟨_, _, _, hMartUI⟩
    -- A localizing sequence still gives a stopped-martingale approximation after forgetting
    -- uniform integrability.
    exact ⟨τSeq, hApprox, fun n ↦ (hMartUI n).1⟩
  · rintro ⟨τSeq, hApprox, hMart⟩
    let τSeqT : ℕ → Ω → ENNReal := fun n ω ↦ min (τSeq n ω) (n : ENNReal)
    have hApproxT : IsStoppingTimeApproximationUpTo ℱ μ τSeqT τ :=
      stoppingTimeApproximationUpTo_minConst hApprox
    have hMartUIT : ∀ n : ℕ,
        Martingale (stoppedProcess M (τSeqT n)) ℱ μ ∧
          UniformIntegrable (stoppedProcess M (τSeqT n)) 1 μ := by
      intro n
      have hDoubleStop :
          stoppedProcess (stoppedProcess M (τSeq n)) (fun _ ↦ (n : ENNReal)) =
            stoppedProcess M (τSeqT n) := by
        -- Proof comment: stopping `M^τₙ` again at time `n` is the same as stopping `M` once at
        -- the clipped time `τₙ ∧ n`.
        have hStop :
            stoppedProcess (stoppedProcess M (τSeq n)) (fun _ ↦ (n : ENNReal)) =
              stoppedProcess M (fun ω ↦ min ((fun _ ↦ (n : ENNReal)) ω) (τSeq n ω)) :=
          stoppedProcess_stoppedProcess'
        exact hStop.trans (congrArg (stoppedProcess M) (funext fun ω ↦ min_comm _ _))
      have hDetStop :
          Martingale (stoppedProcess (stoppedProcess M (τSeq n)) (fun _ ↦ (n : ENNReal))) ℱ μ ∧
            UniformIntegrable
              (stoppedProcess (stoppedProcess M (τSeq n)) (fun _ ↦ (n : ENNReal))) 1 μ :=
        martingaleUniformIntegrable_stoppedProcessConstTime (hMart n) n
      exact hDoubleStop ▸ hDetStop
    -- Proof comment: the clipped approximation `τₙ ∧ n` keeps the same limit `τ` and turns
    -- each stopped martingale into a uniformly integrable one.
    exact (isLocalMartingaleUpTo_iff ℱ μ τ M).2
      ⟨hM_adapted, τSeqT, ⟨hApproxT.1, hApproxT.2.1, hApproxT.2.2, hMartUIT⟩⟩

/-- An adapted process is a local martingale up to `τ` if and only if it admits an almost surely
increasing sequence of stopping times converging to `τ` whose stopped processes are uniformly
integrable martingales. -/
theorem isLocalMartingaleUpTo_iff_exists_stopped_martingale_sequence
    (hM_adapted : Adapted ℱ M) :
    IsLocalMartingaleUpTo ℱ μ τ M ↔
      ∃ τSeq : ℕ → Ω → ENNReal,
        IsStoppingTimeApproximationUpTo ℱ μ τSeq τ ∧
          ∀ n : ℕ,
            Martingale (stoppedProcess M (τSeq n)) ℱ μ ∧
              UniformIntegrable (stoppedProcess M (τSeq n)) 1 μ := by
  constructor
  · intro hLocal
    rcases (isLocalMartingaleUpTo_iff ℱ μ τ M).1 hLocal with ⟨_, τSeq, hSeq⟩
    have hApprox : IsStoppingTimeApproximationUpTo ℱ μ τSeq τ :=
      IsLocalizingSequenceUpTo.stoppingTimeApproximationUpTo hSeq
    rcases hSeq with ⟨_, _, _, hMartUI⟩
    -- Keep the uniform integrability of each stopped martingale.
    exact ⟨τSeq, hApprox, hMartUI⟩
  · rintro ⟨τSeq, hApprox, hMartUI⟩
    -- The stopping-time approximation and uniformly integrable stopped martingales together
    -- form a localizing sequence.
    exact (isLocalMartingaleUpTo_iff ℱ μ τ M).2
      ⟨hM_adapted, τSeq, ⟨hApprox.1, hApprox.2.1, hApprox.2.2, hMartUI⟩⟩

/-- On a probability space, if a continuous adapted process admits an almost
surely increasing stopping-time approximation to `τ` whose stopped processes are deterministically
bounded martingales, then it is a local martingale up to `τ`. -/
theorem isLocalMartingaleUpTo_of_exists_bounded_stopped_martingale_sequence
    (hM_adapted : Adapted ℱ M)
    (hM_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ M t ω)
    [IsProbabilityMeasure μ] :
    HasBoundedStoppedMartingaleApproximationUpTo ℱ μ τ M →
      IsLocalMartingaleUpTo ℱ μ τ M := by
  rintro ⟨τSeq, hApprox, hMartBounded⟩
  have hStopped :
      HasStoppedMartingaleApproximationUpTo ℱ μ τ M :=
    ⟨τSeq, hApprox, fun n ↦ (hMartBounded n).1⟩
  exact
    (isLocalMartingaleUpTo_iff_hasStoppedApproximation
      hM_adapted hM_cont).2 hStopped

/-- On a probability space, an adapted process `M` with continuous sample paths is a local
martingale up to the stopping time `τ` if and only if it admits a sequence of stopping times
increasing almost surely to `τ` such that every stopped process `M^{τ_n}` is a pathwise bounded
martingale. -/
theorem isLocalMartingaleUpTo_iff_hasPathwiseBoundedApproximation
    (hM_adapted : Adapted ℱ M)
    (hM_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ M t ω)
    [IsProbabilityMeasure μ] :
    IsLocalMartingaleUpTo ℱ μ τ M ↔
      HasPathwiseBoundedStoppedMartingaleApproximationUpTo ℱ μ τ M := by
  constructor
  · intro hLocal
    have hApprox :
        HasStoppedMartingaleApproximationUpTo ℱ μ τ M :=
      (isLocalMartingaleUpTo_iff_hasStoppedApproximation
        hM_adapted hM_cont).1 hLocal
    exact HasStoppedMartingaleApproximationUpTo.toPathwiseBounded
      hM_cont hApprox
  · rintro ⟨τSeq, hApprox, hMartBounded⟩
    have hStopped :
        HasStoppedMartingaleApproximationUpTo ℱ μ τ M :=
      ⟨τSeq, hApprox, fun n ↦ (hMartBounded n).1⟩
    exact (isLocalMartingaleUpTo_iff_hasStoppedApproximation
      hM_adapted hM_cont).2 hStopped

/-- On a probability space, for a continuous adapted process `M` and a stopping
time `τ`, the following are equivalent: `M` is a local martingale up to `τ`; `M` admits an almost
surely increasing sequence of stopping times converging to `τ` whose stopped processes are
martingales; and `M` admits such a sequence whose stopped processes are pathwise bounded
martingales. -/
theorem isLocalMartingaleUpTo_approximation_characterizations
    [IsProbabilityMeasure μ]
    (hM_adapted : Adapted ℱ M)
    (hM_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ M t ω) :
    (IsLocalMartingaleUpTo ℱ μ τ M ↔ HasStoppedMartingaleApproximationUpTo ℱ μ τ M) ∧
      (IsLocalMartingaleUpTo ℱ μ τ M ↔
        HasPathwiseBoundedStoppedMartingaleApproximationUpTo ℱ μ τ M) := by
  refine ⟨?_, ?_⟩
  · exact isLocalMartingaleUpTo_iff_hasStoppedApproximation
      hM_adapted hM_cont
  · exact isLocalMartingaleUpTo_iff_hasPathwiseBoundedApproximation
      hM_adapted hM_cont

end ProbabilityTheory
