module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Data.NNReal.Defs
public import Mathlib.Algebra.Order.Sub.WithTop
import Mathlib.Tactic.NormNum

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
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq,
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

end MeasureTheory
