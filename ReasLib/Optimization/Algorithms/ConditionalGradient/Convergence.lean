/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bounds and limits for conditional-gradient convergence

The gap estimate converts an upper bound on `min s (s² / C)` into an upper bound on
`s` by the maximum of the linear and square-root bounds. A decreasing real sequence
bounded below has successive decreases tending to zero. The extended-real lemmas
bound the objective at a subsequential limit by lower semicontinuity and allow a
finite additive constant to pass through a sequential limit inferior.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 13.
-/

@[expose] public section

noncomputable section

universe u

/-- if `min{s, s² / C}` is at most `B`, then `s` is controlled by the
larger of the linear and square-root scales determined by `B` and `C`. -/
lemma gap_le_max_of_min_gap_le
    {s C B : ℝ}
    (hs : 0 ≤ s)
    (hC : 0 < C)
    (hmin : min s (s ^ (2 : ℕ) / C) ≤ B) :
    s ≤ max B (Real.sqrt (C * B)) := by
  -- Split into the branch where the linear term already controls `s`, and the complementary
  -- branch where the quadratic term does.
  by_cases hsB : s ≤ B
  · exact le_trans hsB (le_max_left _ _)
  · have hB_nonneg : 0 ≤ B := by
      have hmin_nonneg : 0 ≤ min s (s ^ (2 : ℕ) / C) := by
        refine le_min hs ?_
        exact div_nonneg (sq_nonneg s) hC.le
      exact le_trans hmin_nonneg hmin
    have hBs : B < s := lt_of_not_ge hsB
    have hquad_le : s ^ (2 : ℕ) / C ≤ B := by
      by_cases hsq_le_s : s ^ (2 : ℕ) / C ≤ s
      · simpa [min_eq_right hsq_le_s] using hmin
      · have hs_le_B : s ≤ B := by
          have hs_min : min s (s ^ (2 : ℕ) / C) = s := by
            exact min_eq_left (le_of_not_ge hsq_le_s)
          simpa [hs_min] using hmin
        exact False.elim ((not_le_of_gt hBs) hs_le_B)
    have hsq_le : s ^ (2 : ℕ) ≤ C * B := by
      have hsq_le' : s ^ (2 : ℕ) ≤ B * C := by
        exact (div_le_iff₀ hC).mp hquad_le
      simpa [mul_comm] using hsq_le'
    have hs_le_sqrt : s ≤ Real.sqrt (C * B) := by
      have hsqrt_sq : (Real.sqrt (C * B)) ^ (2 : ℕ) = C * B := by
        simpa using Real.sq_sqrt (mul_nonneg hC.le hB_nonneg)
      nlinarith [hs, Real.sqrt_nonneg (C * B), hsqrt_sq, hsq_le]
    exact le_trans hs_le_sqrt (le_max_right _ _)

/-- a bounded-below antitone real sequence has successive differences
converging to `0`. -/
lemma objective_difference_tendsto_zero_of_antitone_bddBelow
    {a : ℕ → ℝ}
    (hanti : Antitone a)
    (hbelow : BddBelow (Set.range a)) :
    Filter.Tendsto (fun k ↦ a k - a (k + 1)) Filter.atTop (nhds 0) := by
  let ℓ : ℝ := ⨅ k, a k
  have hlim :
      Filter.Tendsto (fun k ↦ a k) Filter.atTop (nhds ℓ) :=
    tendsto_atTop_ciInf hanti hbelow
  have hshift :
      Filter.Tendsto (fun k ↦ a (k + 1)) Filter.atTop (nhds ℓ) := by
    have hsucc :
        Filter.Tendsto (fun k : ℕ ↦ k + 1) Filter.atTop Filter.atTop :=
      (show StrictMono (fun k : ℕ ↦ k + 1) from
        fun m n hmn ↦ Nat.add_lt_add_right hmn 1).tendsto_atTop
    simpa [ℓ] using! hlim.comp hsucc
  -- Subtract the shifted copy of the convergent monotone sequence.
  simpa [ℓ] using hlim.sub hshift

section

variable {E : Type u} [TopologicalSpace E]

/-- lower semicontinuity bounds the value at the limit point by the
`liminf` along a convergent sequence. -/
lemma lowerSemicontinuous_value_le_liminf_along_subsequence
    {h : E → EReal} (hclosed : LowerSemicontinuous h) {b : ℕ → E} {bBar : E}
    (hb : Filter.Tendsto b Filter.atTop (nhds bBar)) :
    h bBar ≤ Filter.liminf (fun k ↦ h (b k)) Filter.atTop := by
  -- Compare the neighborhood-filter liminf at `bBar` with the mapped sequence filter.
  calc
    h bBar ≤ Filter.liminf h (nhds bBar) := hclosed.le_liminf bBar
    _ ≤ Filter.liminf h (Filter.map b Filter.atTop) := Filter.liminf_le_liminf_of_le hb
    _ = Filter.liminf (fun k ↦ h (b k)) Filter.atTop := by
      rw [← Filter.liminf_comp]
      rfl

end

/-- adding a finite real constant on the right is continuous on `EReal`
at every base point. -/
lemma ereal_continuousAt_add_real (c : ℝ) (a : EReal) :
    ContinuousAt (fun x : EReal ↦ x + ((c : ℝ) : EReal)) a := by
  -- Use the generic `EReal` addition continuity API with the finite-real witnesses for `c`.
  let cE : EReal := ((c : ℝ) : EReal)
  have hadd :
      ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2) (a, cE) :=
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  simpa [cE] using hadd.comp₂ continuousAt_id continuousAt_const

/-- adding a fixed finite real constant commutes with `Filter.liminf`
on `EReal`. -/
lemma ereal_liminf_add_coe_real (u : ℕ → EReal) (c : ℝ) :
    Filter.liminf (fun n ↦ u n + ((c : ℝ) : EReal)) Filter.atTop =
      Filter.liminf u Filter.atTop + ((c : ℝ) : EReal) := by
  let cE : EReal := ((c : ℝ) : EReal)
  let negcE : EReal := (((-c : ℝ) : EReal))
  have hc_pos :
      Filter.liminf (fun _ : ℕ ↦ cE) Filter.atTop = cE := by
    simpa [cE] using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ cE)
      Filter.atTop (nhds cE)).liminf_eq
  have hc_neg :
      Filter.liminf (fun _ : ℕ ↦ negcE) Filter.atTop = negcE := by
    simpa [negcE] using (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ negcE)
      Filter.atTop (nhds negcE)).liminf_eq
  have hc_add_neg : cE + negcE = 0 := by
    dsimp [cE, negcE]
    rw [← EReal.coe_neg, ← EReal.coe_add]
    norm_num
  apply le_antisymm
  · -- Cancel the finite shift after comparing `(u + c) + (-c)` with `u`.
    have hshift_back :
        Filter.liminf (fun n ↦ u n + cE) Filter.atTop + negcE ≤ Filter.liminf u Filter.atTop := by
      calc
        Filter.liminf (fun n ↦ u n + cE) Filter.atTop + negcE
            = Filter.liminf (fun n ↦ u n + cE) Filter.atTop +
                Filter.liminf (fun _ : ℕ ↦ negcE) Filter.atTop := by
                  rw [hc_neg]
        _ ≤ Filter.liminf (fun n ↦ (u n + cE) + negcE) Filter.atTop := by
              have hle :
                  Filter.liminf (fun n ↦ u n + cE) Filter.atTop +
                      Filter.liminf (fun _ : ℕ ↦ negcE) Filter.atTop ≤
                    Filter.liminf (fun n ↦ (u n + cE) + negcE) Filter.atTop :=
                EReal.le_liminf_add
              simpa using hle
        _ = Filter.liminf u Filter.atTop := by
              refine Filter.liminf_congr (Filter.Eventually.of_forall ?_)
              intro n
              simpa [cE, negcE, add_assoc] using congrArg (fun t : EReal ↦ u n + t) hc_add_neg
    have hcancel :
        Filter.liminf (fun n ↦ u n + cE) Filter.atTop + negcE ≤
          (Filter.liminf u Filter.atTop + cE) + negcE := by
      calc
        Filter.liminf (fun n ↦ u n + cE) Filter.atTop + negcE ≤ Filter.liminf u Filter.atTop :=
          hshift_back
        _ = (Filter.liminf u Filter.atTop + cE) + negcE := by
              simpa [add_assoc, hc_add_neg]
    exact (EReal.addLECancellable_coe (-c)).add_le_add_iff_right.mp hcancel
  · -- The forward direction is the direct `EReal.le_liminf_add` inequality with the constant
    -- sequence.
    calc
      Filter.liminf u Filter.atTop + cE
          = Filter.liminf u Filter.atTop + Filter.liminf (fun _ : ℕ ↦ cE) Filter.atTop := by
              rw [hc_pos]
      _ ≤ Filter.liminf (fun n ↦ u n + cE) Filter.atTop := by
            have hle :
                Filter.liminf u Filter.atTop + Filter.liminf (fun _ : ℕ ↦ cE) Filter.atTop ≤
                  Filter.liminf (fun n ↦ u n + cE) Filter.atTop :=
              EReal.le_liminf_add
            simpa using hle

end

end
