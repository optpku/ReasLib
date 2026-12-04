/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.Order.Sub.WithTop
import Mathlib.Tactic.NormNum

/-!
# Stopping times and stopped processes

This module gives a discrete stopping-time criterion using level sets, proves
measurability of adapted processes evaluated at discrete stopping times, and
constructs the filtration of a stopped process. It relates bounded stopping
times to deterministic truncations, proves convergence of truncated evaluations,
and gives order and integrability bounds for stopped values of monotone processes.
It also defines the future path after a stopping time and the integrand that is
cut off after a stopping time.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 9, 17, and 25.
-/

set_option backward.isDefEq.respectTransparency false

public section

universe u v w

open scoped MeasureTheory

namespace MeasureTheory

/-- On a nonnegative-real-indexed filtration, a stopping time valued in the extended nonnegative
reals can fail to remain a stopping time after truncated subtraction of a deterministic
nonnegative constant. The shifted time can have a sublevel event that is not measurable in
the filtration at that time. -/
theorem exists_isStoppingTime_sub_const_not_isStoppingTime :
    ∃ (Ω : Type u) (m : MeasurableSpace Ω) (ℱ : Filtration NNReal m)
      (τ : Ω → WithTop NNReal), IsStoppingTime ℱ τ ∧
        ∃ s : NNReal, ¬ IsStoppingTime ℱ (fun ω ↦ τ ω - (s : WithTop NNReal)) := by
  -- Use a two-point space with a filtration that jumps from `⊥` to `⊤` at time `1`.
  let seq : NNReal → MeasurableSpace (ULift.{u} Bool) := fun t ↦ if t < 1 then ⊥ else ⊤
  have hmono : Monotone seq := by
    intro s t hst
    by_cases ht : t < 1
    · have hs : s < 1 := lt_of_le_of_lt hst ht
      simp [seq, hs, ht]
    · simp [seq, ht]
  have hle : ∀ t : NNReal, seq t ≤ (⊤ : MeasurableSpace (ULift.{u} Bool)) := by
    intro t
    exact le_top
  let ℱ : Filtration NNReal (⊤ : MeasurableSpace (ULift.{u} Bool)) :=
    { seq := seq, mono' := hmono, le' := hle }
  let τ : ULift.{u} Bool → WithTop NNReal :=
    fun ω ↦ if ω.down then ((1 : NNReal) : WithTop NNReal)
      else ((2 : NNReal) : WithTop NNReal)
  -- Before time `1`, neither value of `τ` has occurred yet, so the stopping event is empty.
  have h_event_lt_one : ∀ ⦃t : NNReal⦄, t < 1 → {ω : ULift.{u} Bool | τ ω ≤ t} = ∅ := by
    intro t ht
    have ht_two : t < 2 := by
      have h_one_lt_two : (1 : NNReal) < 2 := by norm_num
      exact lt_trans ht h_one_lt_two
    have h_one_top : (t : WithTop NNReal) < ((1 : NNReal) : WithTop NNReal) :=
      WithTop.coe_lt_coe.mpr ht
    have h_two_top : (t : WithTop NNReal) < ((2 : NNReal) : WithTop NNReal) :=
      WithTop.coe_lt_coe.mpr ht_two
    ext ⟨b⟩
    cases b
    · simp [τ]
      exact h_two_top
    · simp [τ]
      exact h_one_top
  -- After time `1`, the filtration is already `⊤`, so every event is measurable.
  have hτ : IsStoppingTime ℱ τ := by
    intro t
    by_cases ht : t < 1
    · have hFt : ℱ t = (⊥ : MeasurableSpace (ULift.{u} Bool)) := by
        simp [ℱ, seq, ht]
      rw [hFt, h_event_lt_one ht]
      simp
    · have hFt : ℱ t = (⊤ : MeasurableSpace (ULift.{u} Bool)) := by
        simp [ℱ, seq, ht]
      rw [hFt]
      simp
  -- At time `0`, the shifted stopping event becomes `{true}`, which is invisible in `⊥`.
  have h_shift_zero :
      {ω : ULift.{u} Bool | τ ω - (1 : WithTop NNReal) ≤ (0 : NNReal)} =
        ({ULift.up true} : Set _) := by
    have h_two_sub_nn : (2 : NNReal) - 1 = 1 := by
      rw [tsub_eq_iff_eq_add_of_le (by norm_num : (1 : NNReal) ≤ 2)]
      norm_num
    have h_two_sub :
        ((2 : NNReal) : WithTop NNReal) - (1 : WithTop NNReal) =
          ((1 : NNReal) : WithTop NNReal) := by
      rw [← WithTop.coe_one, ← WithTop.coe_sub, h_two_sub_nn]
    have h_one_pos : ((0 : NNReal) : WithTop NNReal) < ((1 : NNReal) : WithTop NNReal) :=
      WithTop.coe_lt_coe.mpr (by norm_num)
    ext ⟨b⟩
    cases b
    · change (((2 : NNReal) : WithTop NNReal) - (1 : WithTop NNReal) ≤ (0 : NNReal)) ↔
        ULift.up false ∈ ({ULift.up true} : Set (ULift.{u} Bool))
      rw [h_two_sub]
      simp only [not_le.mpr h_one_pos, Set.mem_singleton_iff, ULift.up.injEq, Bool.false_eq_true]
    · simp [τ]
  have h_singleton :
      ¬ MeasurableSet[(⊥ : MeasurableSpace (ULift.{u} Bool))] ({ULift.up true} : Set _) := by
    intro hmeas
    rw [MeasurableSpace.measurableSet_bot_iff] at hmeas
    rcases hmeas with h_empty | h_univ
    · have hmem : ULift.up true ∈ ({ULift.up true} : Set (ULift.{u} Bool)) := by simp
      rw [h_empty] at hmem
      exact hmem
    · have hmem : ULift.up false ∈ ({ULift.up true} : Set (ULift.{u} Bool)) := by
        rw [h_univ]
        exact Set.mem_univ _
      simp at hmem
  refine ⟨ULift.{u} Bool, ⊤, ℱ, τ, hτ, 1, ?_⟩
  intro h_shift
  -- Rewriting the time-`0` stopping event yields the forbidden singleton measurable set.
  have hmeas :
      MeasurableSet[(⊥ : MeasurableSpace (ULift.{u} Bool))] ({ULift.up true} : Set _) := by
    have hmeas0 :
        MeasurableSet[ℱ 0] {ω : ULift.{u} Bool | τ ω - (1 : WithTop NNReal) ≤ (0 : NNReal)} :=
      h_shift 0
    have hF0 : ℱ 0 = (⊥ : MeasurableSpace (ULift.{u} Bool)) := by
      norm_num [ℱ, seq]
    rw [hF0, h_shift_zero] at hmeas0
    exact hmeas0
  exact h_singleton hmeas

/-- For a filtration indexed by a countable partial order, a random time is a stopping time
if and only if each level event `{ω | τ ω = t}` is measurable in the time-`t` σ-algebra. -/
theorem isStoppingTime_iff_measurableSet_eq
    {Ω : Type u} {ι : Type v} {mΩ : MeasurableSpace Ω} [PartialOrder ι] [Countable ι]
    (ℱ : Filtration ι mΩ) (τ : Ω → WithTop ι) :
    IsStoppingTime ℱ τ ↔
      ∀ t : ι, MeasurableSet[ℱ t] {ω | τ ω = t} := by
  constructor
  · intro hτ t
    exact hτ.measurableSet_eq_of_countable t
  · intro hτ
    exact isStoppingTime_of_measurableSet_eq hτ

/-- For a filtration indexed by a countable partial order, evaluating an adapted process `X`
at a finite stopping time `τ : Ω → ι` gives a measurable function `ω ↦ X (τ ω) ω`
with respect to the stopping-time σ-algebra. The stopping-time hypothesis uses the
coercion from `ι` to `WithTop ι`. -/
theorem Adapted.measurable_eval_stoppingTime
    {Ω : Type u} {ι : Type v} {S : Type w} {mΩ : MeasurableSpace Ω}
    [PartialOrder ι] [Countable ι] {ℱ : Filtration ι mΩ}
    [MeasurableSpace S] {X : ι → Ω → S} {τ : Ω → ι}
    (hX : Adapted ℱ X) (hτ : IsStoppingTime ℱ fun ω ↦ (τ ω : WithTop ι)) :
    Measurable[hτ.measurableSpace] (fun ω ↦ X (τ ω) ω) := by
  intro A hA
  have h_preimage :
      (fun ω ↦ X (τ ω) ω) ⁻¹' A =
        ⋃ i : ι, X i ⁻¹' A ∩ {ω | (τ ω : WithTop ι) = i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      WithTop.coe_eq_coe]
    constructor
    · intro hω
      exact ⟨τ ω, hω, rfl⟩
    · rintro ⟨i, hi, hτi⟩
      simpa only [hτi] using hi
  rw [h_preimage]
  refine MeasurableSet.iUnion fun i ↦ ?_
  exact (hτ.measurableSet_inter_eq_iff (X i ⁻¹' A) i).mpr
    (((hX i) hA).inter (hτ.measurableSet_eq_of_countable i))

/-- The stopped filtration `𝓕^τ` is the meet of `ℱ` and the constant filtration at the
stopping-time σ-algebra of `τ`. Its time-`t` σ-algebra is `𝓕_{τ ∧ t}`. -/
@[expose]
def stoppedFiltration
    {Ω : Type u} {ι : Type v} {m : MeasurableSpace Ω} [LinearOrder ι]
    (ℱ : Filtration ι m) {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) : Filtration ι m :=
  Filtration.const ι hτ.measurableSpace hτ.measurableSpace_le ⊓ ℱ

/-- At each deterministic time `t`, the stopped filtration agrees with the stopping-time
σ-algebra of `τ ∧ t`. -/
@[simp]
theorem stoppedFiltration_apply
    {Ω : Type u} {ι : Type v} {m : MeasurableSpace Ω} [LinearOrder ι]
    (ℱ : Filtration ι m) {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) (t : ι) :
    stoppedFiltration ℱ hτ t = (hτ.min_const t).measurableSpace := by
  rw [stoppedFiltration, Filtration.coeFn_inf, Pi.inf_apply, Filtration.const_apply]
  exact (hτ.measurableSpace_min_const (i := t)).symm

/-- If a real-valued discrete-time process `X` is adapted to `ℱ` and `τ` is a stopping
time for `ℱ`, then the stopped process `X^τ` is adapted to the stopped filtration. -/
theorem Adapted.stoppedProcess_stoppedFiltration
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {τ : Ω → WithTop ℕ} (hX : Adapted ℱ X) (hτ : IsStoppingTime ℱ τ) :
    Adapted (stoppedFiltration ℱ hτ) (stoppedProcess X τ) := by
  intro n
  -- At time `n`, use the stopped value at `τ ∧ n` and its stopping-time σ-algebra.
  rw [stoppedFiltration_apply ℱ hτ n, stoppedProcess_eq_stoppedValue]
  simpa [min_comm] using
    measurable_stoppedValue (hX.stronglyAdapted.isStronglyProgressive_of_discrete) (hτ.min_const n)

/-- If a finite random time `τ : Ω → ι` is coerced pointwise to `WithTop ι`, the stopped
value of `X` is the pointwise evaluation `ω ↦ X (τ ω) ω`. -/
theorem stoppedValue_coe_eq_eval
    {Ω : Type u} {ι : Type v} {β : Type w} [Nonempty ι]
    (X : ι → Ω → β) (τ : Ω → ι) :
    stoppedValue X (fun ω ↦ (τ ω : WithTop ι)) = fun ω ↦ X (τ ω) ω := rfl

/-- An increasing sequence of stopping times induces a filtration whose stage `n` is the
stopping-time σ-algebra associated with the `n`th stopping time. -/
@[expose]
def Filtration.ofStoppingTimes {Ω : Type u} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (τ : ℕ → Ω → ℕ∞)
    (hτ : ∀ n, IsStoppingTime ℱ (τ n)) (hmono : Monotone τ) : Filtration ℕ mΩ where
  seq := fun n ↦ (hτ n).measurableSpace
  mono' := fun i j hij ↦ (hτ i).measurableSpace_mono (hτ j) (hmono hij)
  le' := fun n ↦ (hτ n).measurableSpace_le

/-- At stage `n`, the filtration induced by an increasing sequence `τ` of stopping times
agrees with the stopping-time σ-algebra of `τ n`. -/
@[simp]
theorem Filtration.ofStoppingTimes_apply {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (τ : ℕ → Ω → ℕ∞)
    (hτ : ∀ n, IsStoppingTime ℱ (τ n)) (hmono : Monotone τ) (n : ℕ) :
    ℱ.ofStoppingTimes τ hτ hmono n = (hτ n).measurableSpace :=
  rfl

/-- Sampling a real-valued strongly adapted process along an increasing sequence of stopping
times preserves strong adaptedness for the filtration of their stopping-time σ-algebras. -/
theorem StronglyAdapted.stoppedValue_of_monotone {Ω : Type u} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX : StronglyAdapted ℱ X)
    {τ : ℕ → Ω → ℕ∞} (hτ : ∀ n, IsStoppingTime ℱ (τ n)) (hmono : Monotone τ) :
    StronglyAdapted (ℱ.ofStoppingTimes τ hτ hmono) (fun n ↦ stoppedValue X (τ n)) := by
  intro n
  rw [Filtration.ofStoppingTimes_apply]
  exact (measurable_stoppedValue hX.isStronglyProgressive_of_discrete (hτ n)).stronglyMeasurable

variable {Ω : Type u} {τ σ : Ω → ℕ∞}

/-- Along a fixed path where `τ ω` is finite, the bounded truncations
eventually stop at the same index as `τ`. -/
theorem stoppedValue_truncation_eventuallyEq_of_ne_top {X : ℕ → Ω → ℝ} (ω : Ω)
    (hω : τ ω ≠ ⊤) :
    ∀ᶠ n : ℕ in Filter.atTop,
      stoppedValue X (fun x ↦ min (τ x) (n : ℕ∞)) ω = stoppedValue X τ ω := by
  -- Once the deterministic cutoff `n` reaches `τ ω`, the minimum `min (τ ω) n` is exactly `τ ω`.
  refine Filter.eventually_atTop.2 ?_
  refine ⟨(τ ω).untop hω, fun n hn ↦ ?_⟩
  have hτ_le_n : τ ω ≤ (n : ℕ∞) := by
    exact (WithTop.untop_le_iff hω).1 (by simpa [ge_iff_le] using hn)
  unfold stoppedValue
  apply congrArg (fun t : WithTop ℕ ↦ X t.untopA ω)
  exact min_eq_left hτ_le_n

variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- If a stopping time is almost surely finite, then the bounded
truncations `ω ↦ min (τ ω) n` eventually stop at exactly the same value as `τ`. -/
theorem stoppedValue_truncation_ae_eventuallyEq {X : ℕ → Ω → ℝ}
    (hτ_ae_ne_top : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in Filter.atTop,
      stoppedValue X (fun x ↦ min (τ x) (n : ℕ∞)) ω = stoppedValue X τ ω := by
  -- Lift the pointwise stabilization lemma to an almost-sure statement using the a.s.-finite
  -- hypothesis on `τ`.
  filter_upwards [hτ_ae_ne_top] with ω hω
  exact stoppedValue_truncation_eventuallyEq_of_ne_top (X := X) ω hω

omit mΩ in
/-- On the event `{σ ≤ n}`, truncating `σ` by `n` does not change the
stopped value. -/
theorem stoppedValue_min_const_eqOn_le_const {X : ℕ → Ω → ℝ} (n : ℕ) :
    Set.EqOn (stoppedValue X (fun ω ↦ min (σ ω) (n : ℕ∞))) (stoppedValue X σ)
      {ω | σ ω ≤ n} := by
  intro ω hω
  -- On `{σ ≤ n}`, the minimum selects the original stopping time.
  have hω_le : σ ω ≤ n := by
    simpa using hω
  unfold stoppedValue
  apply congrArg (fun t : WithTop ℕ ↦ X t.untopA ω)
  exact min_eq_left hω_le

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

variable {I : Type u} {Ω : Type v} {E : Type w} [AddMonoid I]

/-- The post-`τ` future path `t ↦ X_{τ+t}` of the process `X`, viewed through the canonical
`WithTop I`-valued stopping-time API. On the event `{τ = ⊤}` this uses the default value built
into `stoppedValue`; under an almost-sure finiteness hypothesis, that exceptional set is
irrelevant. -/
@[expose]
noncomputable def futurePathAfterStoppingTime (X : I → Ω → E) (τ : Ω → WithTop I) : Ω → I → E :=
  fun ω t ↦ stoppedValue (fun s ω' ↦ X (s + t) ω') τ ω

-- Proof sketch: unfold `futurePathAfterStoppingTime` and `stoppedValue`; away from `τ ω = ⊤`,
-- `WithTop.untopA` recovers the actual stopping time value.
/-- On the event `{τ ≠ ⊤}`, evaluating the future path after `τ` at time `t` gives the process
value at the shifted time `τ + t`. -/
theorem futurePathAfterStoppingTime_apply_of_ne_top
    (X : I → Ω → E) (τ : Ω → WithTop I) (ω : Ω) (t : I) (hτω : τ ω ≠ ⊤) :
    futurePathAfterStoppingTime X τ ω t = X ((τ ω).untop hτω + t) ω := by
  -- Unfold the stopped future path to the underlying `stoppedValue` evaluation.
  simp only [futurePathAfterStoppingTime, stoppedValue]
  -- Replace the default-valued `untopA` by the genuine finite stopping-time value.
  rw [WithTop.untopA_eq_untop hτω]

open scoped ENNReal

/-- The truncation `H^(τ)` of a process `H` at a possibly infinite random time `τ` preserves
`H t ω` up to and including `τ ω` and is zero afterward. -/
@[expose]
noncomputable def processBeforeStoppingTime (H : NNReal → Ω → ℝ) (τ : Ω → ENNReal) :
    NNReal → Ω → ℝ :=
  fun t ↦ Set.indicator {ω | (t : ENNReal) ≤ τ ω} (H t)

/-- Evaluating `processBeforeStoppingTime H τ` gives the pointwise truncation formula
`H_t 1_{ {t ≤ τ} }`. -/
theorem processBeforeStoppingTime_apply (H : NNReal → Ω → ℝ) (τ : Ω → ENNReal)
    (t : NNReal) (ω : Ω) :
    processBeforeStoppingTime H τ t ω = if (t : ENNReal) ≤ τ ω then H t ω else 0 := by
  by_cases h : (t : ENNReal) ≤ τ ω
  · simp [processBeforeStoppingTime, h]
  · simp [processBeforeStoppingTime, h]

/-- If two processes agree at all times up to the stopping time `τ`, then their cutoff
integrands before `τ` coincide. -/
theorem processBeforeStoppingTime_congr
    {H G : NNReal → Ω → ℝ} {τ : Ω → ENNReal}
    (hEq : ∀ (t : NNReal) ω, (t : ENNReal) ≤ τ ω → H t ω = G t ω) :
    processBeforeStoppingTime H τ = processBeforeStoppingTime G τ := by
  funext t ω
  by_cases h : (t : ENNReal) ≤ τ ω
  · simp [processBeforeStoppingTime, h, hEq t ω h]
  · simp [processBeforeStoppingTime, h]

end ProbabilityTheory
