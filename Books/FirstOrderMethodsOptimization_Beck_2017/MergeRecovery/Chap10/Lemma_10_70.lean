import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_70
import Mathlib.Data.Real.Basic
import ReasLib.Analysis.Optimization.QuadraticStepRecurrence
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

section

/- `prompt_add/` is absent in this workspace, so the owner-abstraction review is done against
mathlib and the nearby Chapter 10/11 files.

Domain sampling for this scalar recurrence uses:
- `PosReal` from Definition 6.7 as the chapter's owner for genuinely positive scalar parameters;
- `non_euclidean_gradient_step_decrease_ge_sq_objective_gap` from Lemma 10.69 as the direct
  upstream source of the recurrence in Theorem 10.71; and
- `nonnegative_sequence_le_max_geometric_or_sublinear_of_quadratic_step_recurrence` from
  Chapter 11 as the nearby same-domain sequence-rate lemma.

This item is therefore kept `source-facing`: the public owner is still the plain sequence
`a : ℕ → ℝ`, while the positive recurrence constant is refined to the existing owner `PosReal`
instead of a raw real together with a separate positivity proof. The reciprocal-step estimate
below is derived API, kept private. The chapter's textbook nonnegativity hypothesis is redundant
for this source-facing conclusion, so it is not kept as primitive theorem input. -/

private lemma reciprocal_step_of_quadratic_decrease
    {a b : ℝ} {γ : PosReal} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hstep : a - b ≥ (1 / (γ : ℝ)) * a ^ (2 : ℕ)) :
    1 / b - 1 / a ≥ 1 / (γ : ℝ) := by
  have hden : 0 < a * b := mul_pos ha hb
  have hrecip : 1 / b - 1 / a = (a - b) / (a * b) := by
    field_simp [ha.ne', hb.ne']
  rw [hrecip]
  have hab_nonneg : 0 ≤ a - b := sub_nonneg.mpr hba
  have hmul : a * b ≤ a ^ (2 : ℕ) := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hba ha.le
  have hdiv : (a - b) / (a ^ (2 : ℕ)) ≤ (a - b) / (a * b) := by
    exact div_le_div_of_nonneg_left hab_nonneg hden hmul
  have hsq_pos : 0 < a ^ (2 : ℕ) := by positivity
  have hstep_div : 1 / γ ≤ (a - b) / (a ^ (2 : ℕ)) := by
    rw [le_div_iff₀ hsq_pos]
    simpa [mul_assoc] using hstep
  exact le_trans hstep_div hdiv

-- Proof sketch: the recurrence implies `a (k + 1) ≤ a k`, hence monotonicity. If `a k ≤ 0`,
-- then the bound is immediate because `γ / k > 0`. If `a k > 0`, monotonicity forces every
-- earlier term `a n` with `n ≤ k` to be positive, so dividing by `a k * a (k + 1)` gives
-- `1 / a (k + 1) - 1 / a k ≥ 1 / γ`. Summing this inequality from `0` to `k - 1` yields
-- `1 / a k ≥ k / γ`, hence `a k ≤ γ / k` for every `k ≥ 1`.
/- Lemma 10.70: a real sequence satisfying
`a k - a (k + 1) ≥ (1 / γ) * (a k)^2` for every `k` obeys the sublinear bound
`a k ≤ γ / k` for every `k ≥ 1`. -/
end
