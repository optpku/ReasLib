module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.NormNum

@[expose] public section

open scoped Topology

namespace Polynomial

/-- A real polynomial of odd natural degree and nonzero leading coefficient has a real root. -/
theorem exists_eval_eq_zero_of_odd_natDegree {p : Polynomial ℝ} (hodd : Odd p.natDegree)
    (h₀ : p.leadingCoeff ≠ 0) : ∃ x : ℝ, p.eval x = 0 := by
  classical
  have hdeg_nat : 0 < p.natDegree := hodd.pos
  have hdeg : 0 < p.degree := (Polynomial.natDegree_pos_iff_degree_pos).1 hdeg_nat
  set q : Polynomial ℝ := p.comp (-Polynomial.X)
  have hq_eval : ∀ x : ℝ, q.eval x = p.eval (-x) := by
    intro x
    simp [q, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
  have hq_nat : q.natDegree = p.natDegree := by
    simp [q, Polynomial.natDegree_comp]
  have hq_deg : 0 < q.degree := by
    have : 0 < q.natDegree := by simpa [hq_nat] using hdeg_nat
    exact (Polynomial.natDegree_pos_iff_degree_pos).1 this
  have hq_leadingCoeff : q.leadingCoeff = -p.leadingCoeff := by
    have hpow : (-1 : ℝ) ^ p.natDegree = -1 := by simpa using hodd.neg_one_pow (α := ℝ)
    simp [q, hpow]
  have hcont : Continuous fun x : ℝ => p.eval x := p.continuous
  have hsign := lt_or_gt_of_ne (a := p.leadingCoeff) (b := 0) h₀
  cases hsign with
  | inl hneg =>
      have hto_neg := p.tendsto_atBot_of_leadingCoeff_nonpos hdeg hneg.le
      have hq_nonneg : 0 ≤ q.leadingCoeff := by
        have hpos : 0 < q.leadingCoeff := by
          simpa [hq_leadingCoeff] using neg_pos_of_neg hneg
        exact hpos.le
      have hto_pos := q.tendsto_atTop_of_leadingCoeff_nonneg hq_deg hq_nonneg
      obtain ⟨R₁, hR₁⟩ :=
        Filter.eventually_atTop.1 (Filter.tendsto_atBot.1 hto_neg (-1))
      obtain ⟨R₂, hR₂⟩ :=
        Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hto_pos 1)
      set R : ℝ := max (max R₁ R₂) 1
      have hmax_le : max R₁ R₂ ≤ R := le_max_left _ _
      have hR₁_le : R₁ ≤ R := le_trans (le_max_left _ _) hmax_le
      have hR₂_le : R₂ ≤ R := le_trans (le_max_right _ _) hmax_le
      have hR_pos : 0 < R :=
        lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) (le_max_right _ _)
      have hneg_eval : p.eval R < 0 := by
        have hle : p.eval R ≤ -1 := hR₁ _ hR₁_le
        exact lt_of_le_of_lt hle (by norm_num)
      have hpos_eval : 0 < p.eval (-R) := by
        have hge : 1 ≤ q.eval R := hR₂ _ hR₂_le
        have hge' : 1 ≤ p.eval (-R) := by simpa [hq_eval] using hge
        exact lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) hge'
      have hab : -R < R := neg_lt_self hR_pos
      have hcont_on :
          ContinuousOn (fun x : ℝ => p.eval x) (Set.Icc (-R) R) := hcont.continuousOn
      obtain ⟨c, _, hc⟩ :=
        intermediate_value_Ioo' hab.le hcont_on ⟨hneg_eval, hpos_eval⟩
      exact ⟨c, hc⟩
  | inr hpos =>
      have hto_pos := p.tendsto_atTop_of_leadingCoeff_nonneg hdeg hpos.le
      have hq_nonpos : q.leadingCoeff ≤ 0 := by
        have hneg' : q.leadingCoeff < 0 := by
          simpa [hq_leadingCoeff] using neg_neg_of_pos hpos
        exact hneg'.le
      have hto_neg := q.tendsto_atBot_of_leadingCoeff_nonpos hq_deg hq_nonpos
      obtain ⟨R₁, hR₁⟩ :=
        Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hto_pos 1)
      obtain ⟨R₂, hR₂⟩ :=
        Filter.eventually_atTop.1 (Filter.tendsto_atBot.1 hto_neg (-1))
      set R : ℝ := max (max R₁ R₂) 1
      have hmax_le : max R₁ R₂ ≤ R := le_max_left _ _
      have hR₁_le : R₁ ≤ R := le_trans (le_max_left _ _) hmax_le
      have hR₂_le : R₂ ≤ R := le_trans (le_max_right _ _) hmax_le
      have hR_pos : 0 < R :=
        lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) (le_max_right _ _)
      have hpos_eval : 0 < p.eval R := by
        have hge : 1 ≤ p.eval R := hR₁ _ hR₁_le
        exact lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num) hge
      have hneg_eval : p.eval (-R) < 0 := by
        have hle : p.eval (-R) ≤ -1 := by
          have : q.eval R ≤ -1 := hR₂ _ hR₂_le
          simpa [hq_eval] using this
        exact lt_of_le_of_lt hle (by norm_num)
      have hab : -R < R := neg_lt_self hR_pos
      have hcont_on :
          ContinuousOn (fun x : ℝ => p.eval x) (Set.Icc (-R) R) := hcont.continuousOn
      obtain ⟨c, _, hc⟩ :=
        intermediate_value_Ioo hab.le hcont_on ⟨hneg_eval, hpos_eval⟩
      exact ⟨c, hc⟩

end Polynomial
