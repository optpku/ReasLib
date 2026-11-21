module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import ReasLib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.AtTopBotIxx

public section

open MeasureTheory Set

namespace StieltjesFunction

/-- A Stieltjes function `f` on `ℝ` determines a unique σ-finite Borel measure whose mass
on every half-open interval `(a, b]` is `ENNReal.ofReal (f b - f a)`. -/
theorem existsUnique_measure (f : StieltjesFunction ℝ) :
    ∃! μ : Measure ℝ, SigmaFinite μ ∧ ∀ a b : ℝ, μ (Ioc a b) = ENNReal.ofReal (f b - f a) := by
  refine ⟨f.measure, ⟨inferInstance, f.measure_Ioc⟩, ?_⟩
  intro μ hμ
  exact (Measure.ext_of_Ioc f.measure μ fun a b _ ↦
    (f.measure_Ioc a b).trans (hμ.2 a b).symm).symm

end StieltjesFunction

open Filter

open scoped ENNReal Topology

noncomputable section

namespace MeasureTheory.Measure

/-- The cumulative mass of a real Borel measure, anchored at zero. It is the real mass of
`(0, t]` for `t ≥ 0` and the negative real mass of `(t, 0]` for `t < 0`. -/
@[expose] def anchoredCumulative (μ : Measure ℝ) : ℝ → ℝ :=
  fun t ↦ if 0 ≤ t then μ.real (Set.Ioc 0 t) else -μ.real (Set.Ioc t 0)

/-- For a locally finite real Borel measure, the increment of its anchored cumulative mass
from `a` to `b`, with `a ≤ b`, is the real mass of `(a, b]`. -/
theorem anchoredCumulative_sub
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] {a b : ℝ} (hab : a ≤ b) :
    anchoredCumulative μ b - anchoredCumulative μ a =
      μ.real (Set.Ioc a b) := by
  have split {u v w : ℝ} (huv : u ≤ v) (hvw : v ≤ w) :
      μ.real (Ioc u w) = μ.real (Ioc u v) + μ.real (Ioc v w) := by
    rw [← Ioc_union_Ioc_eq_Ioc huv hvw]
    exact measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      measure_Ioc_lt_top.ne measure_Ioc_lt_top.ne
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ b := ha.trans hab
    have hadd := split ha hab
    simp only [anchoredCumulative, if_pos ha, if_pos hb]
    linarith
  · by_cases hb : 0 ≤ b
    · have hadd := split (le_of_not_ge ha) hb
      simp only [anchoredCumulative, if_neg ha, if_pos hb]
      linarith
    · have hadd := split hab (le_of_not_ge hb)
      simp only [anchoredCumulative, if_neg ha, if_neg hb]
      linarith

/-- The masses `μ (t, y]` tend to `0` when `y` decreases to `t`. -/
private theorem tendsto_measureReal_Ioc_nhdsGT
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (t : ℝ) :
    Tendsto (fun y : ℝ ↦ μ.real (Set.Ioc t y)) (𝓝[>] t) (𝓝 0) := by
  have h_measure_sub :
      Tendsto (fun y : Set.Ioi t ↦ μ (Set.Ioc t (y : ℝ))) atBot
        (𝓝 (μ (⋂ y : Set.Ioi t, Set.Ioc t (y : ℝ)))) := by
    refine tendsto_measure_iInter_atBot (μ := μ)
      (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) ?_ ?_
    · intro a b hab
      exact Set.Ioc_subset_Ioc_right hab
    · refine ⟨⟨t + 1, lt_add_of_pos_right t zero_lt_one⟩, measure_Ioc_lt_top.ne⟩
  have h_inter : (⋂ y : Set.Ioi t, Set.Ioc t (y : ℝ)) = (∅ : Set ℝ) := by
    ext z
    constructor
    · intro hz
      simp only [Set.mem_iInter, Set.mem_Ioc] at hz
      have htz : t < z := (hz ⟨t + 1, lt_add_of_pos_right t zero_lt_one⟩).1
      obtain ⟨y, hty, hyz⟩ := exists_between htz
      exact (not_le_of_gt hyz) (hz ⟨y, hty⟩).2
    · intro hz
      simp at hz
  rw [h_inter, measure_empty] at h_measure_sub
  have h_real_sub :
      Tendsto (fun y : Set.Ioi t ↦ μ.real (Set.Ioc t (y : ℝ))) atBot (𝓝 0) := by
    -- Passing from `μ` to `μ.real` turns the `ENNReal` limit `0` into the real limit `0`.
    simpa only [Function.comp_def, ENNReal.toReal_zero, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_measure_sub
  simpa using
    (tendsto_comp_coe_Ioi_atBot (f := fun y : ℝ ↦ μ.real (Set.Ioc t y)) (a := t)).1 h_real_sub

/-- The anchored cumulative mass function is right-continuous. -/
private theorem anchoredCumulative_tendsto_nhdsGT
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (t : ℝ) :
    Tendsto (anchoredCumulative μ) (𝓝[>] t)
      (𝓝 (anchoredCumulative μ t)) := by
  have hdiff :
      (fun y : ℝ ↦
          anchoredCumulative μ y -
            anchoredCumulative μ t) =ᶠ[𝓝[>] t]
        (fun y ↦ μ.real (Set.Ioc t y)) := by
    -- On a right-neighborhood of `t`, the interval-increment formula identifies the difference.
    filter_upwards [Ioc_mem_nhdsGT (show t < t + 1 by linarith)] with y hy
    exact anchoredCumulative_sub μ hy.1.le
  have hzero :
      Tendsto
        (fun y : ℝ ↦
          anchoredCumulative μ y -
            anchoredCumulative μ t)
        (𝓝[>] t) (𝓝 0) := by
    exact Tendsto.congr' hdiff.symm (tendsto_measureReal_Ioc_nhdsGT μ t)
  -- Add back the constant anchor value to recover continuity of the original function.
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    hzero.add_const (anchoredCumulative μ t)

/-- The anchored cumulative mass function is monotone because its
increments are interval masses. -/
private theorem anchoredCumulative_monotone
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    Monotone (anchoredCumulative μ) := by
  intro a b hab
  rw [← sub_nonneg, anchoredCumulative_sub μ hab]
  exact measureReal_nonneg

/-- The Stieltjes function attached to a locally finite measure by
right-regularizing the anchored cumulative mass function. -/
def toStieltjesFunction
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] : StieltjesFunction ℝ :=
  (anchoredCumulative_monotone μ).stieltjesFunction

/-- The Stieltjes regularization agrees pointwise with the anchored
cumulative mass function because that function is already right-continuous. -/
theorem toStieltjesFunction_apply
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (t : ℝ) :
    toStieltjesFunction μ t = anchoredCumulative μ t := by
  rw [toStieltjesFunction, Monotone.stieltjesFunction_eq]
  exact rightLim_eq_of_tendsto (anchoredCumulative_tendsto_nhdsGT μ t)

/-- The Stieltjes measure of the anchored cumulative mass function
reconstructs the original locally finite measure. -/
theorem toStieltjesFunction_measure
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    (toStieltjesFunction μ).measure = μ := by
  apply Measure.ext_of_Ioc _ μ
  intro a b hab
  -- Compare the two measures on half-open intervals, where both have the same increment formula.
  rw [StieltjesFunction.measure_Ioc]
  rw [toStieltjesFunction_apply μ a,
    toStieltjesFunction_apply μ b,
    anchoredCumulative_sub μ (le_of_lt hab)]
  exact ENNReal.ofReal_toReal (measure_Ioc_lt_top.ne : μ (Set.Ioc a b) ≠ ⊤)

/-- Every locally finite Borel measure on `ℝ` comes from a Stieltjes
function. -/
theorem exists_stieltjesFunction
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    ∃ F : StieltjesFunction ℝ, F.measure = μ := by
  -- Package the anchored cumulative mass function and use the interval comparison above.
  exact ⟨toStieltjesFunction μ, toStieltjesFunction_measure μ⟩

-- Proof sketch: the forward direction uses local finiteness of every Stieltjes measure and the
-- first theorem, while the reverse direction constructs a Stieltjes function from the locally
-- finite weighted atomic measure supplied by bounded summability.
/-- The weighted atomic measure `∑' n, α n δ_(x n)` on `ℝ` is a
Lebesgue--Stieltjes measure if and only if the total weight of the atoms in every bounded set
`[-K, K]` is finite. -/
theorem exists_stieltjesFunction_sum_smul_dirac_iff
    (x : ℕ → ℝ) (α : ℕ → NNReal) :
    (∃ F : StieltjesFunction ℝ,
      F.measure = Measure.sum (fun n ↦ (α n : ℝ≥0∞) • Measure.dirac (x n))) ↔
      ∀ K : ℝ, 0 < K → Summable (fun n ↦ if |x n| ≤ K then α n else 0) := by
  rw [← isLocallyFiniteMeasure_sum_smul_dirac_iff x α]
  constructor
  · rintro ⟨F, hF⟩
    rw [← hF]
    exact F.instIsLocallyFiniteMeasure
  · intro hμ
    exact @exists_stieltjesFunction _ hμ

/-- A real Borel measure is finite-or-Stieltjes if it is finite or is the measure of a
Stieltjes function. -/
@[expose] def IsFiniteOrStieltjes (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∨ ∃ f : StieltjesFunction ℝ, μ = f.measure

/-- A real Borel measure is finite-or-Stieltjes if and only if it is locally finite. -/
theorem isFiniteOrStieltjes_iff_isLocallyFiniteMeasure (μ : Measure ℝ) :
    IsFiniteOrStieltjes μ ↔ IsLocallyFiniteMeasure μ := by
  constructor
  · rintro (hμ | ⟨f, rfl⟩)
    · exact @IsFiniteMeasure.toIsLocallyFiniteMeasure _ _ _ μ hμ
    · exact f.instIsLocallyFiniteMeasure
  · intro hμ
    obtain ⟨f, hf⟩ := @exists_stieltjesFunction μ hμ
    exact Or.inr ⟨f, hf.symm⟩

/-- Every finite-or-Stieltjes Borel measure on `ℝ` is σ-finite. -/
theorem IsFiniteOrStieltjes.sigmaFinite {μ : Measure ℝ} (hμ : IsFiniteOrStieltjes μ) :
    SigmaFinite μ :=
  @sigmaFinite_of_locallyFinite _ _ μ _ _
    ((isFiniteOrStieltjes_iff_isLocallyFiniteMeasure μ).mp hμ)

/-- The half-open intervals `(-(n + 1), n + 1]` have finite mass for a finite-or-Stieltjes
measure and exhaust the real line. -/
@[expose] def IsFiniteOrStieltjes.finiteSpanningSetsIn_Ioc
    {μ : Measure ℝ} (hμ : IsFiniteOrStieltjes μ) :
    μ.FiniteSpanningSetsIn {S : Set ℝ | ∃ l u, l < u ∧ Ioc l u = S} := by
  refine ⟨fun n ↦ Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1), ?_, ?_, ?_⟩
  · intro n
    refine ⟨-((n : ℝ) + 1), (n : ℝ) + 1, ?_, rfl⟩
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · intro n
    rcases hμ with hμ | ⟨f, rfl⟩
    · exact @MeasureTheory.measure_lt_top _ _ μ hμ _
    · rw [f.measure_Ioc]
      exact ENNReal.ofReal_lt_top
  · ext x
    simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine ⟨n, ?_, ?_⟩
    · have hx : -|x| ≤ x := neg_abs_le x
      linarith
    · have hx : x ≤ |x| := le_abs_self x
      linarith

end MeasureTheory.Measure
