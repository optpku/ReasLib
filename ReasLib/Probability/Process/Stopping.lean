/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Algebra.Order.Sub.WithTop
import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas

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

/-- Truncate a random time in `ℕ∞` at the deterministic horizon `n` and return the result in
`ℕ`. In particular, an infinite time is sent to `n`. -/
@[expose]
noncomputable def truncateStoppingTimeToNat {Ω : Type u} (τ : Ω → ℕ∞) (n : ℕ) : Ω → ℕ :=
  fun ω ↦
    if h : τ ω ≤ n then
      (τ ω).untop (ne_top_of_le_ne_top (show (n : ℕ∞) ≠ ⊤ by simp) h)
    else n

/-- Casting the natural-valued truncation back to `ℕ∞` gives the pointwise minimum with the
deterministic horizon. -/
theorem coe_truncateStoppingTimeToNat_eq_min {Ω : Type u} (τ : Ω → ℕ∞) (n : ℕ) :
    (fun ω ↦ (truncateStoppingTimeToNat τ n ω : ℕ∞)) = fun ω ↦ min (n : ℕ∞) (τ ω) := by
  funext ω
  by_cases h : τ ω ≤ n
  · rw [truncateStoppingTimeToNat, dite_eq_left h, min_eq_right h]
    exact WithTop.coe_untop (τ ω) _
  · simp [truncateStoppingTimeToNat, h, min_eq_left (le_of_not_ge h)]

/-- Evaluating `stoppedValue` at the cast of the natural-valued truncation agrees with the
stopped process at the deterministic horizon. -/
theorem stoppedValue_truncateStoppingTimeToNat_eq_stoppedProcess
    {Ω : Type u} {β : Type v} (u : ℕ → Ω → β) (τ : Ω → ℕ∞) (n : ℕ) :
    stoppedValue u (fun ω ↦ (truncateStoppingTimeToNat τ n ω : ℕ∞)) =
      stoppedProcess u τ n := by
  rw [coe_truncateStoppingTimeToNat_eq_min]
  exact (congrFun stoppedProcess_eq_stoppedValue n).symm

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

/-- The increment of a stopped process from `n` to `n + 1` equals the original
increment on the event that the stopping time exceeds `n`, and is zero elsewhere. -/
lemma stoppedProcess_succ_sub_eq_indicator
    {E : Type v} [AddGroup E]
    (τ : Ω → ℕ∞) (f : ℕ → Ω → E) (n : ℕ) :
    stoppedProcess f τ (n + 1) - stoppedProcess f τ n =
      Set.indicator {ω | τ ω ≤ n}ᶜ (f (n + 1) - f n) := by
  -- after the stopping time both stopped values are frozen, while before the
  -- stopping time the stopped increment is the original increment.
  ext ω
  by_cases h : τ ω ≤ n
  · have h' : τ ω ≤ n + 1 := h.trans (by exact_mod_cast Nat.le_succ n)
    simp [stoppedProcess_eq_of_ge h, stoppedProcess_eq_of_ge h', h]
  · have h' : (n + 1 : ℕ∞) ≤ τ ω := by
      cases hτω : τ ω with
      | top =>
          simp
      | coe a =>
          have hn : ¬ a ≤ n := by
            simpa [hτω] using h
          have hna : n < a := lt_of_not_ge hn
          exact_mod_cast Nat.succ_le_of_lt hna
    have hn : (n : ℕ∞) ≤ τ ω := by
      exact le_trans (by exact_mod_cast Nat.le_succ n) h'
    simp [stoppedProcess_eq_of_le hn, stoppedProcess_eq_of_le h', h]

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

open Filter
open scoped ENNReal NNReal Topology

section ContinuousTime

variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration NNReal mΩ} {μ : Measure Ω}

/-- Clipping at a deterministic time gives the corresponding slice of the stopped process. -/
lemma stoppedValue_min_const_eq_stoppedProcess
    {X : NNReal → Ω → E} {σ : Ω → ENNReal} {t : NNReal} :
    stoppedValue X (fun ω ↦ min (σ ω) (t : ENNReal)) =
      stoppedProcess X σ t := by
  funext ω
  change X (min (σ ω) (t : ENNReal)).untopA ω =
    X (min (t : ENNReal) (σ ω)).untopA ω
  -- Proof comment: both sides evaluate `X` at the same clipped time, up to commutativity of
  -- `min`.
  rw [min_comm]

/-- At a deterministic time dominating the clock, the stopped process equals the stopped value. -/
lemma stoppedValue_eq_stoppedProcess_of_le_const
    {X : NNReal → Ω → E} {σ : Ω → ENNReal} {T : NNReal}
    (hσ_le : ∀ ω, σ ω ≤ T) :
    stoppedValue X σ = stoppedProcess X σ T := by
  funext ω
  -- Proof comment: once the deterministic horizon dominates `σ(ω)`, the stopped process has
  -- already frozen at the terminal stopped value.
  exact (stoppedProcess_eq_of_ge (ω := ω) (τ := σ) (i := T) (hσ_le ω)).symm

/-- Evaluating at a finite clock below a previous stop gives the original stopped value. -/
lemma stoppedValue_stoppedProcess_eq_stoppedValue_of_le
    {X : NNReal → Ω → E} {σ τ : Ω → ENNReal}
    (hσ_le_τ : ∀ ω, σ ω ≤ τ ω) (hσ_fin : ∀ ω, σ ω ≠ ∞) :
    stoppedValue (stoppedProcess X τ) σ = stoppedValue X σ := by
  funext ω
  -- Proof comment: the second stop evaluates `X` at `σ(ω) ∧ τ(ω)`, which is just `σ(ω)` under
  -- the order hypothesis.
  rw [stoppedValue_stoppedProcess_apply
    (u := X) (τ := τ) (σ := σ) (ω := ω) (hσ_fin ω)]
  change X ((min (σ ω) (τ ω)).untopA) ω = X ((σ ω).untopA) ω
  rw [min_eq_left (hσ_le_τ ω)]

private lemma stoppedValue_min_const_min_eq_stoppedProcess
    {X : NNReal → Ω → E} {σ : Ω → ENNReal} {s t : NNReal} (hst : s ≤ t) :
    stoppedValue X (fun ω ↦ min (s : ENNReal) (min (σ ω) (t : ENNReal))) =
      stoppedProcess X σ s := by
  funext ω
  rw [stoppedProcess_eq_stoppedValue_apply (u := X) (τ := σ) (i := s)]
  change X (min (s : ENNReal) (min (σ ω) (t : ENNReal))).untopA ω =
    X (min (s : ENNReal) (σ ω)).untopA ω
  have hst' : (s : ENNReal) ≤ (t : ENNReal) := by
    exact_mod_cast hst
  have hmin : min (s : ENNReal) (min (σ ω) (t : ENNReal)) = min (s : ENNReal) (σ ω) := by
    calc
      min (s : ENNReal) (min (σ ω) (t : ENNReal)) =
          min (min (s : ENNReal) (σ ω)) (t : ENNReal) := by
            rw [min_assoc]
      _ = min (s : ENNReal) (σ ω) := by
            rw [min_eq_left (le_trans (min_le_left _ _) hst')]
  -- Proof comment: after reducing the nested minimum to the canonical `s ∧ σ`, both sides are
  -- the same stopped value.
  simp [hmin]

private lemma stoppedValue_stoppedProcess_const_eq_stoppedValue
    {X : NNReal → Ω → E} {ρ : Ω → ENNReal} {T : NNReal}
    (hρ_le : ∀ ω, ρ ω ≤ T) :
    stoppedValue (stoppedProcess X (fun _ ↦ (T : ENNReal))) ρ = stoppedValue X ρ := by
  funext ω
  have hρ_ne_top : ρ ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hρ_le ω)
  -- Proof comment: after the outer stop at the deterministic horizon `T`, the additional stop at
  -- `ρ` only sees the minimum `ρ(ω) ∧ T`, which equals `ρ(ω)` under the bound hypothesis.
  rw [stoppedValue_stoppedProcess_apply
    (u := X) (τ := fun _ ↦ (T : ENNReal)) (σ := ρ) (ω := ω) hρ_ne_top]
  change X (min (ρ ω) (T : ENNReal)).untopA ω = X (ρ ω).untopA ω
  rw [min_eq_left (hρ_le ω)]

private lemma stoppedValue_stoppedProcess_const_eq_stoppedProcess
    {X : NNReal → Ω → E} {σ : Ω → ENNReal} {T t : NNReal}
    (hσ_le : ∀ ω, σ ω ≤ T) :
    stoppedValue (stoppedProcess X (fun _ ↦ (T : ENNReal)))
        (fun ω ↦ min (σ ω) (t : ENNReal)) =
      stoppedProcess X σ t := by
  calc
    stoppedValue (stoppedProcess X (fun _ ↦ (T : ENNReal)))
        (fun ω ↦ min (σ ω) (t : ENNReal)) =
      stoppedValue X (fun ω ↦ min (σ ω) (t : ENNReal)) := by
        -- Proof comment: `σ ∧ t` is still bounded by `T`, so the previous normalization applies.
        refine stoppedValue_stoppedProcess_const_eq_stoppedValue ?_
        intro ω
        exact (min_le_left _ _).trans (hσ_le ω)
    _ = stoppedProcess X σ t := by
      -- Proof comment: a deterministic-time slice of the stopped process is the stopped value at
      -- the clipped stopping time `σ ∧ t`.
      exact stoppedValue_min_const_eq_stoppedProcess

variable [TopologicalSpace E]

/-- Along continuous paths, evaluations at converging finite clocks converge. -/
lemma stoppedValue_tendsto_of_timeApprox
    {X : NNReal → Ω → E}
    (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ X t ω)
    {ρm : ℕ → Ω → NNReal} {ρ : Ω → NNReal}
    (hρ : ∀ ω, Tendsto (fun m ↦ ρm m ω) atTop (𝓝 (ρ ω))) :
    ∀ ω,
      Tendsto
        (fun m ↦ stoppedValue X (fun ω' ↦ ((ρm m ω' : NNReal) : ENNReal)) ω)
        atTop
        (𝓝 (stoppedValue X (fun ω' ↦ ((ρ ω' : NNReal) : ENNReal)) ω)) := by
  intro ω
  -- Proof comment: for `NNReal`-valued stopping times, `stoppedValue` is evaluation at that
  -- finite time, so continuity of the sample path gives the limit immediately.
  exact ((hX_cont ω).tendsto (ρ ω)).comp (hρ ω)

/-- At a finite clock, the stopped path is eventually constant at the stopped value. -/
lemma tendsto_stoppedProcess_atTop_to_stoppedValue
    {X : NNReal → Ω → E} {σ : Ω → ENNReal}
    (hσ_fin : ∀ ω : Ω, σ ω ≠ ∞) :
    ∀ ω, Tendsto (fun t : NNReal ↦ stoppedProcess X σ t ω) atTop (𝓝 (stoppedValue X σ ω)) := by
  intro ω
  have hEventuallyEq :
      (fun t : NNReal ↦ stoppedProcess X σ t ω) =ᶠ[atTop] fun _ ↦ stoppedValue X σ ω := by
    filter_upwards [eventually_ge_atTop ((σ ω).untopA)] with t ht
    have hστ : σ ω ≤ (t : ENNReal) :=
      (WithTop.untopA_le_iff (x := σ ω) (hx := hσ_fin ω)).1 ht
    -- Proof comment: once `t` dominates the finite stop `σ(ω)`, the process is already frozen.
    simpa [stoppedValue] using
      (stoppedProcess_eq_of_ge (u := X) (τ := σ) (ω := ω) (i := t) hστ)
  exact Tendsto.congr' hEventuallyEq.symm tendsto_const_nhds

/-- Monotone paths preserve the order of clocks when the upper clock is finite. -/
lemma stoppedValue_le_stoppedValue_of_monotone
    {X : NNReal → Ω → ℝ}
    (hX_mono : ∀ ω : Ω, Monotone (fun t : NNReal ↦ X t ω))
    {σ ρ : Ω → ENNReal} (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρ_fin : ∀ ω : Ω, ρ ω ≠ ∞) :
    ∀ ω, stoppedValue X σ ω ≤ stoppedValue X ρ ω := by
  intro ω
  have hσ_idx_le_ρ_idx : (σ ω).untopA ≤ (ρ ω).untopA :=
    WithTop.untopA_mono (hρ_fin ω) (hσρ ω)
  -- Proof comment: finite stopping times evaluate the monotone path at ordered deterministic
  -- indices.
  simpa [stoppedValue] using hX_mono ω hσ_idx_le_ρ_idx

/-- An increasing real-valued path starting at zero has nonnegative stopped values. -/
lemma stoppedValue_nonneg_of_monotone_zero
    {X : NNReal → Ω → ℝ}
    (hX_zero : X 0 = 0)
    (hX_mono : ∀ ω : Ω, Monotone (fun t : NNReal ↦ X t ω))
    {σ : Ω → ENNReal} :
    ∀ ω, 0 ≤ stoppedValue X σ ω := by
  intro ω
  -- Proof comment: the stopped value is the path evaluated at the finite index `σ(ω).untopA`,
  -- which is above time `0`.
  simpa [stoppedValue, hX_zero] using
    hX_mono ω (show (0 : NNReal) ≤ (σ ω).untopA from bot_le)

/-- An adapted continuous increasing process starting at zero has an integrable stopped value
at every stopping time below a finite stopping time with integrable stopped value. -/
lemma integrable_stoppedValue_of_monotone_of_le
    {X : NNReal → Ω → ℝ} (hX_adapted : Adapted ℱ X)
    (hX_zero : X 0 = 0)
    (hX_mono : ∀ ω : Ω, Monotone (fun t : NNReal ↦ X t ω))
    (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ X t ω)
    {σ ρ : Ω → ENNReal} (hσ : IsStoppingTime ℱ σ) (_hρ : IsStoppingTime ℱ ρ)
    (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρ_fin : ∀ ω : Ω, ρ ω ≠ ∞)
    (hρ_int : Integrable (stoppedValue X ρ) μ) :
    Integrable (stoppedValue X σ) μ := by
  have hσ_meas :
      AEStronglyMeasurable (stoppedValue X σ) μ := by
    exact
      (measurable_stoppedValue
        (hX_adapted.stronglyAdapted.isStronglyProgressive_of_continuous hX_cont)
        hσ |>.mono hσ.measurableSpace_le le_rfl).aestronglyMeasurable
  refine Integrable.mono' hρ_int hσ_meas ?_
  filter_upwards [
    Filter.Eventually.of_forall
      (stoppedValue_nonneg_of_monotone_zero
        (X := X) hX_zero hX_mono (σ := σ)),
    Filter.Eventually.of_forall
      (stoppedValue_le_stoppedValue_of_monotone
        (X := X) hX_mono (σ := σ) (ρ := ρ) hσρ hρ_fin)
  ] with ω hσ_nonneg hσ_le_ρ
  -- Proof comment: nonnegativity removes the absolute value, so pointwise domination by the
  -- terminal stopped value yields the integrability transfer.
  rw [Real.norm_of_nonneg hσ_nonneg]
  exact hσ_le_ρ

/-- The expectations of two integrable stopped values along increasing paths are ordered
when the clocks are ordered and the later clock is finite. -/
lemma integral_stoppedValue_le_of_monotone_of_le
    {X : NNReal → Ω → ℝ}
    (hX_mono : ∀ ω : Ω, Monotone (fun t : NNReal ↦ X t ω))
    {σ ρ : Ω → ENNReal} (hσρ : ∀ ω, σ ω ≤ ρ ω) (hρ_fin : ∀ ω : Ω, ρ ω ≠ ∞)
    (hσ_int : Integrable (stoppedValue X σ) μ)
    (hρ_int : Integrable (stoppedValue X ρ) μ) :
    (∫ ω, stoppedValue X σ ω ∂μ) ≤ ∫ ω, stoppedValue X ρ ω ∂μ := by
  -- Proof comment: after proving the pointwise order for stopped values, monotonicity of the
  -- integral gives the expectation bound.
  refine integral_mono_ae hσ_int hρ_int ?_
  exact Filter.Eventually.of_forall
    (stoppedValue_le_stoppedValue_of_monotone
      (X := X) hX_mono (σ := σ) (ρ := ρ) hσρ hρ_fin)

end ContinuousTime

end ProbabilityTheory
