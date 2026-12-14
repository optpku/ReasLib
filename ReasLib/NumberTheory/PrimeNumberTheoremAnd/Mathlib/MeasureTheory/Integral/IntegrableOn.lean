module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Domination for `IntegrableOn`

A small `IntegrableOn` wrapper for a.e. norm domination on a restricted measure.
-/

@[expose] public section

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
variable {μ : Measure α} {s : Set α}

/-- If `‖f x‖ ≤ g x` a.e. on `s` and `g` is integrable on `s`, then so is `f`. -/
lemma IntegrableOn.mono' {f : α → E} {g : α → ℝ} (hg : IntegrableOn g s μ)
    (hf : AEStronglyMeasurable f (μ.restrict s))
    (h : ∀ᵐ x ∂μ.restrict s, ‖f x‖ ≤ g x) : IntegrableOn f s μ := by
  exact Integrable.mono' hg hf h

end MeasureTheory


open MeasureTheory Set

/-- Split an interval integral at two ordered interior points. -/
theorem intervalIntegral.integral_split_three_of_integrableOn_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {s a b e : ℝ} (hf : IntegrableOn f (Icc s e)) (hab : s < a ∧ a < b ∧ b < e) :
    (∫ x in s..e, f x) = (∫ x in s..a, f x) + (∫ x in a..b, f x) + (∫ x in b..e, f x) := by
  have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le
    (hab.1.trans (hab.2.1.trans hab.2.2)).le).2 hf
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a),
    ← intervalIntegral.integral_add_adjacent_intervals (a := a) (b := b)]
  · exact (add_assoc _ _ _).symm
  all_goals
    apply IntervalIntegrable.mono_set hint
    apply uIcc_subset_uIcc <;> apply mem_uIcc_of_le <;> linarith [hab.1, hab.2.1, hab.2.2]
