/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Instances.Sign
import ReasLib.Topology.Order.Connected

/-!
# Real roots of polynomials

A real polynomial of odd degree and nonzero leading coefficient has a real root.
The odd degree gives opposite signs on the two tails, so the intermediate value
theorem gives a zero. On a bounded open interval where the derivative never
vanishes, the polynomial has exactly one root if and only if its values at
the endpoints have opposite signs.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 3, Section 3.3.
-/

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

open SignType (sign)

/-- A polynomial without derivative roots in
an open interval is strictly monotone or strictly antitone on its closure. -/
private lemma strictMonoOrAntiOnOfDerivativeNonzero {p : ℝ[X]} {a b : ℝ}
    (hab : a < b) (h : ∀ x ∈ Set.Ioo a b, p.derivative.eval x ≠ 0) :
    StrictMonoOn p.eval (Set.Icc a b) ∨ StrictAntiOn p.eval (Set.Icc a b) := by
  -- The derivative has the same sign as its value at any one interior point.
  obtain ⟨sample, hs⟩ := Set.nonempty_Ioo.mpr hab
  have hsign x (hx : x ∈ Set.Ioo a b) :=
    isPreconnected_Ioo.sign_eq_of_continuousOn p.derivative.continuousOn h hx hs
  rcases (h sample hs).lt_or_gt with hneg | hpos
  · refine Or.inr (strictAntiOn_of_deriv_neg (convex_Icc _ _) p.continuousOn ?_)
    rw [interior_Icc]
    intro x hx
    rw [p.deriv, ← sign_eq_neg_one_iff, hsign x hx]
    exact sign_eq_neg_one_iff.mpr hneg
  · refine Or.inl (strictMonoOn_of_deriv_pos (convex_Icc _ _) p.continuousOn ?_)
    rw [interior_Icc]
    intro x hx
    rw [p.deriv, ← sign_eq_one_iff, hsign x hx]
    exact sign_eq_one_iff.mpr hpos

/-- In a bounded derivative-root-free gap,
the polynomial has a unique root exactly when the endpoint values have opposite signs. -/
lemma existsUnique_isRoot_Ioo_iff {p : ℝ[X]} {a b : ℝ}
    (hab : a < b) (h : ∀ x ∈ Set.Ioo a b, p.derivative.eval x ≠ 0) :
    (∃! x, x ∈ Set.Ioo a b ∧ p.IsRoot x) ↔ p.eval a * p.eval b < 0 := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
  obtain hp | hp := strictMonoOrAntiOnOfDerivativeNonzero hab h
  · constructor
    · rintro ⟨x, ⟨hx, hzero⟩, _⟩
      -- Strict increase puts zero strictly between the endpoint values.
      have hleft := hp ha (Set.Ioo_subset_Icc_self hx) hx.1
      have hright := hp (Set.Ioo_subset_Icc_self hx) hb hx.2
      rw [IsRoot.def] at hzero
      exact mul_neg_of_neg_of_pos (hzero ▸ hleft) (hzero ▸ hright)
    · intro hprod
      have hends := hp ha hb hab
      have hzero : 0 ∈ Set.Ioo (p.eval a) (p.eval b) := by
        rcases mul_neg_iff.mp hprod with hsign | hsign
        · exact (not_lt_of_gt (hsign.2.trans hsign.1) hends).elim
        · exact hsign
      obtain ⟨x, hx, hroot⟩ := intermediate_value_Ioo hab.le p.continuousOn hzero
      exact ⟨x, ⟨hx, hroot⟩, fun y hy ↦
        hp.injOn (Set.Ioo_subset_Icc_self hy.1) (Set.Ioo_subset_Icc_self hx) (hy.2.trans hroot.symm)⟩
  · constructor
    · rintro ⟨x, ⟨hx, hzero⟩, _⟩
      -- Strict decrease gives the reverse order of endpoint signs.
      have hleft := hp ha (Set.Ioo_subset_Icc_self hx) hx.1
      have hright := hp (Set.Ioo_subset_Icc_self hx) hb hx.2
      rw [IsRoot.def] at hzero
      exact mul_neg_of_pos_of_neg (hzero ▸ hleft) (hzero ▸ hright)
    · intro hprod
      have hends := hp ha hb hab
      have hzero : 0 ∈ Set.Ioo (p.eval b) (p.eval a) := by
        rcases mul_neg_iff.mp hprod with hsign | hsign
        · exact ⟨hsign.2, hsign.1⟩
        · exact (not_lt_of_gt (hsign.1.trans hsign.2) hends).elim
      obtain ⟨x, hx, hroot⟩ := intermediate_value_Ioo' hab.le p.continuousOn hzero
      exact ⟨x, ⟨hx, hroot⟩, fun y hy ↦
        hp.injOn (Set.Ioo_subset_Icc_self hy.1) (Set.Ioo_subset_Icc_self hx) (hy.2.trans hroot.symm)⟩

end Polynomial
