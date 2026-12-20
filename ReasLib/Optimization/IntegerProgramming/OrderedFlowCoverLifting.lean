/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.FlowCover
public import ReasLib.Optimization.IntegerProgramming.OrderedFlowCover
public import ReasLib.Optimization.IntegerProgramming.FlowCoverLifting
public import ReasLib.Optimization.IntegerProgramming.Lifting
import all ReasLib.Optimization.IntegerProgramming.Lifting
import ReasLib.Algebra.BigOperators.BoundedSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Convert
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifting functions for ordered flow covers

Sorting the cover weights in decreasing order gives a description of the lifting
function through prefix sums and a cut index determined by the cover excess.
The module evaluates the function on the resulting constant intervals and gaps
and proves superadditivity for nonnegative arguments whose sum stays in the
admissible interval.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.3.
-/

public section

open scoped BigOperators
open OrderedFlowCover

variable {n : ℕ}
variable (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
variable (coverOrder : Fin C.card ↪ Fin n) (r : ℕ)
variable (z : ℝ)

/-- When `coverOrder` enumerates `C`, the final ordered partial sum satisfies
`μ_|C| = b + flow_cover_excess a b C`. -/
theorem partialSum_card_eq_rhs_add_excess
    (hcoverOrder : enumerates C coverOrder) :
    partialSum C a coverOrder C.card = b + flow_cover_excess a b C := by
  -- Rewrite `μ_|C|` as the cover sum and then expand the excess parameter.
  rw [partialSum_card_eq_cover_sum (a := a) (C := C) (coverOrder := coverOrder) hcoverOrder]
  rw [flow_cover_excess_eq_sum_sub]
  ring

/-- Every ordered coefficient before the cut index still exceeds the
excess parameter `flow_cover_excess a b C`. -/
theorem coverWeight_gt_excess_before_cutIndex
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {h : ℕ} (hh : h < r) :
    flow_cover_excess a b C < weight C a coverOrder (h + 1) := by
  rcases hr with ⟨hr_pos, hr_le_card, hr_gt, _⟩
  have hh_lt_card : h < C.card := lt_of_lt_of_le hh hr_le_card
  have hpred_lt_card : r - 1 < C.card := by
    exact lt_of_lt_of_le (Nat.pred_lt (Nat.ne_of_gt hr_pos)) hr_le_card
  have hr_gt' : flow_cover_excess a b C < a (coverOrder ⟨r - 1, hpred_lt_card⟩) := by
    -- Rewrite the cut-index witness `weight r` into the underlying ordered coefficient.
    have hweight_r :
        weight C a coverOrder r = a (coverOrder ⟨r - 1, hpred_lt_card⟩) := by
      have htmp := weight_succ C a coverOrder (h := r - 1) hpred_lt_card
      have hr_eq : (r - 1) + 1 = r := Nat.sub_add_cancel hr_pos
      simpa [hr_eq] using htmp
    rw [hweight_r] at hr_gt
    exact hr_gt
  have hmono :
      a (coverOrder ⟨r - 1, hpred_lt_card⟩) ≤ a (coverOrder ⟨h, hh_lt_card⟩) := by
    -- Antitonicity moves the strict cut-index inequality backward along the order.
    exact hordered (Nat.le_pred_of_lt hh)
  rw [weight_succ _ _ _ hh_lt_card]
  linarith

/-- For antitone cover coefficients and a threshold cutoff `k ≤ r` at or before the cut
index `r`, the selector objective is the clipped tail capacity plus the prefix penalty
`μ_k - k λ`, where `λ` is the cover excess. -/
theorem thresholdSelector_objective_eq
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {k : ℕ} (hk : k ≤ r) :
    selectorObjective b (flow_cover_excess a b C) (a ∘ coverOrder) z
        (thresholdSelector (t := C.card) k) =
      min (b - z) (partialSum C a coverOrder C.card - partialSum C a coverOrder k) +
        (partialSum C a coverOrder k - (k : ℝ) * flow_cover_excess a b C) := by
  have hk_card : k ≤ C.card := le_trans hk hr.2.1
  have hcapacity :
      selectorCapacity (a ∘ coverOrder) (thresholdSelector (t := C.card) k) =
        ∑ i : Fin C.card, if k ≤ i.1 then a (coverOrder i) else 0 := by
    -- The threshold selector keeps exactly the tail coordinates from `k` onward.
    unfold selectorCapacity thresholdSelector
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases hik : k ≤ i.1
    · simp [hik, Function.comp]
    · simp [hik, Function.comp]
  have hpenalty :
      selectorPenalty (flow_cover_excess a b C) (a ∘ coverOrder)
          (thresholdSelector (t := C.card) k) =
        ∑ i : Fin C.card,
          if i.1 < k then a (coverOrder i) - flow_cover_excess a b C else 0 := by
    -- Because `k ≤ r`, every penalized threshold coordinate still lies before the cut index.
    unfold selectorPenalty thresholdSelector
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases hik : i.1 < k
    · have hir : i.1 < r := lt_of_lt_of_le hik hk
      have hlt :
          flow_cover_excess a b C < a (coverOrder i) := by
        simpa [weight_succ C a coverOrder i.isLt] using
          coverWeight_gt_excess_before_cutIndex
            (a := a)
            (b := b)
            (C := C)
            (coverOrder := coverOrder)
            (r := r)
            hordered
            hr
            (h := i.1)
            hir
      have hmax :
          max (a (coverOrder i) - flow_cover_excess a b C) 0 =
            a (coverOrder i) - flow_cover_excess a b C := by
        rw [max_eq_left]
        linarith
      have hnotle : ¬ k ≤ i.1 := Nat.not_le_of_lt hik
      simp [Function.comp, hik, hnotle, hmax]
    · have hk_le_i : k ≤ i.1 := Nat.le_of_not_gt hik
      simp [Function.comp, hik, hk_le_i]
  -- Replace the threshold capacity and penalty by the ordered partial-sum identities.
  rw [selectorObjective, hcapacity, hpenalty]
  rw [OrderedFlowCover.suffixCapacity_eq_partialSum_sub
    (a := a) (C := C) (coverOrder := coverOrder) (k := k) hk_card]
  rw [prefixPenaltySum_eq
    (a := a)
    (C := C)
    (coverOrder := coverOrder)
    (lam := flow_cover_excess a b C)
    (k := k)
    hk_card]

/-- For an enumerated cover with antitone coefficients and excess `λ`, if `h < r`
for the cut index `r` and `z ∈ [μ_h, μ_(h+1) - λ)`, the threshold selector with
cutoff `h + 1` attains objective value `b - h λ`. -/
theorem constantInterval_thresholdSelector_objective_eq
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h' : Fin C.card ↦ a (coverOrder h'))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {h : ℕ} (hh : h < r)
    (hzpiece :
      z ∈ Set.Ico
        (partialSum C a coverOrder h)
        (partialSum C a coverOrder (h + 1) - flow_cover_excess a b C)) :
    selectorObjective b (flow_cover_excess a b C) (a ∘ coverOrder) z
        (thresholdSelector (t := C.card) (h + 1)) =
      b - (h : ℝ) * flow_cover_excess a b C := by
  have hk : h + 1 ≤ r := Nat.succ_le_of_lt hh
  have hcard :
      partialSum C a coverOrder C.card = b + flow_cover_excess a b C := by
    -- Rewrite the full ordered sum to the source identity `μ_|C| = b + λ`.
    simpa using
      partialSum_card_eq_rhs_add_excess
        (a := a)
        (b := b)
        (C := C)
        (coverOrder := coverOrder)
        hcoverOrder
  have htail_le_demand :
      partialSum C a coverOrder C.card - partialSum C a coverOrder (h + 1) ≤ b - z := by
    -- On a constant interval the residual demand dominates the threshold tail capacity.
    rw [hcard]
    linarith [hzpiece.2]
  -- Evaluate the threshold selector and force the `min` onto the tail-capacity branch.
  rw [thresholdSelector_objective_eq
    (a := a)
    (b := b)
    (C := C)
    (coverOrder := coverOrder)
    (r := r)
    (z := z)
    hordered
    hr
    hk]
  rw [min_eq_right htail_le_demand, hcard]
  calc
    b + flow_cover_excess a b C - partialSum C a coverOrder (h + 1) +
        (partialSum C a coverOrder (h + 1) - ↑(h + 1) * flow_cover_excess a b C)
        = b + flow_cover_excess a b C - ↑(h + 1) * flow_cover_excess a b C := by ring
    _ = b - (h : ℝ) * flow_cover_excess a b C := by
          have hsucc : ((h + 1 : ℕ) : ℝ) = (h : ℝ) + 1 := by
            exact_mod_cast Nat.succ_eq_add_one h
          rw [hsucc]
          ring

/-- For an enumerated cover with antitone coefficients and excess `λ`, if `h < r`
for the cut index `r` and `z ∈ [μ_h - λ, μ_h)`, the threshold selector with
cutoff `h` attains objective value `b - z + μ_h - h λ`. -/
theorem gapInterval_thresholdSelector_objective_eq
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h' : Fin C.card ↦ a (coverOrder h'))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {h : ℕ} (hh₂ : h < r)
    (hzpiece :
      z ∈ Set.Ico
        (partialSum C a coverOrder h - flow_cover_excess a b C)
        (partialSum C a coverOrder h)) :
    selectorObjective b (flow_cover_excess a b C) (a ∘ coverOrder) z
        (thresholdSelector (t := C.card) h) =
      b - z + partialSum C a coverOrder h - (h : ℝ) * flow_cover_excess a b C := by
  have hk : h ≤ r := Nat.le_of_lt hh₂
  have hcard :
      partialSum C a coverOrder C.card = b + flow_cover_excess a b C := by
    simpa using
      partialSum_card_eq_rhs_add_excess
        (a := a)
        (b := b)
        (C := C)
        (coverOrder := coverOrder)
        hcoverOrder
  have hdemand_le_tail :
      b - z ≤ partialSum C a coverOrder C.card - partialSum C a coverOrder h := by
    rw [hcard]
    linarith [hzpiece.1]
  -- On a gap interval the residual demand fits inside the threshold tail capacity.
  rw [thresholdSelector_objective_eq
    (a := a)
    (b := b)
    (C := C)
    (coverOrder := coverOrder)
    (r := r)
    (z := z)
    hordered
    hr
    hk]
  rw [min_eq_left hdemand_le_tail]
  ring

/-- Increasing omitted ordered mass can only increase the clipped
profile `min d (T - O) + O`. -/
private theorem min_sub_add_monotone
    {d T u v : ℝ} (huv : u ≤ v) :
    min d (T - u) + u ≤ min d (T - v) + v := by
  by_cases hv : d ≤ T - v
  · have hu : d ≤ T - u := by
      linarith
    -- When both clips are inactive, the profile grows exactly with the omitted mass.
    rw [min_eq_left hu, min_eq_left hv]
    linarith
  · have hv' : T - v < d := lt_of_not_ge hv
    calc
      min d (T - u) + u ≤ (T - u) + u := by
            gcongr
            exact min_le_right _ _
      _ = T := by ring
      _ = min d (T - v) + v := by
            rw [min_eq_right (le_of_lt hv')]
            ring

/-- Before the cut index, the adjusted prefix `μ_k - k λ` is monotone in
`k`. -/
theorem OrderedFlowCover.partialSum_sub_card_mul_excess_mono_before_cutIndex
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {k h : ℕ} (hkh : k ≤ h) (hh : h < r) :
    partialSum C a coverOrder k - (k : ℝ) * flow_cover_excess a b C ≤
      partialSum C a coverOrder h - (h : ℝ) * flow_cover_excess a b C := by
  have hh_card : h ≤ C.card := le_trans (Nat.le_of_lt hh) hr.2.1
  have hk_card : k ≤ C.card := le_trans hkh hh_card
  rw [← prefixPenaltySum_eq
    (a := a)
    (C := C)
    (coverOrder := coverOrder)
    (lam := flow_cover_excess a b C)
    (k := k)
    hk_card]
  rw [← prefixPenaltySum_eq
    (a := a)
    (C := C)
    (coverOrder := coverOrder)
    (lam := flow_cover_excess a b C)
    (k := h)
    hh_card]
  -- Compare the guarded prefix sums pointwise before the cut index.
  refine Finset.sum_le_sum ?_
  intro i hi
  by_cases hik : i.1 < k
  · have hih : i.1 < h := lt_of_lt_of_le hik hkh
    simp [hik, hih]
  · by_cases hih : i.1 < h
    · have hir : i.1 < r := lt_of_lt_of_le hih (Nat.le_of_lt hh)
      have hlt :
          flow_cover_excess a b C < a (coverOrder i) := by
        simpa [weight_succ C a coverOrder i.isLt] using
          coverWeight_gt_excess_before_cutIndex
            (a := a)
            (b := b)
            (C := C)
            (coverOrder := coverOrder)
            (r := r)
            hordered
            hr
            (h := i.1)
            hir
      have hnonneg : 0 ≤ a (coverOrder i) - flow_cover_excess a b C := by
        linarith
      simp [hik, hih, hnonneg]
    · simp [hik, hih]

/-- Every selector objective is bounded above by the omitted-prefix profile
that records only the false positions before the cut index. -/
private theorem selectorObjective_le_falsePrefixProfile
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (x : Fin C.card → Bool) :
    selectorObjective b (flow_cover_excess a b C) (a ∘ coverOrder) z x ≤
      let K : Finset (Fin C.card) :=
        Finset.univ.filter (fun i : Fin C.card ↦ i.1 < r ∧ x i = false)
      let O : ℝ := Finset.sum K (fun i ↦ a (coverOrder i))
      min (b - z) (partialSum C a coverOrder C.card - O) +
        (O - (K.card : ℝ) * flow_cover_excess a b C) := by
  let lam := flow_cover_excess a b C
  let K : Finset (Fin C.card) :=
    Finset.univ.filter (fun i : Fin C.card ↦ i.1 < r ∧ x i = false)
  let O : ℝ := Finset.sum K (fun i ↦ a (coverOrder i))
  have hfull :
      partialSum C a coverOrder C.card = ∑ i : Fin C.card, a (coverOrder i) := by
    -- The full ordered partial sum is the sum of all ordered cover coefficients.
    simpa using
      (prefixPenaltySum_eq
        (a := a)
        (C := C)
        (coverOrder := coverOrder)
        (lam := (0 : ℝ))
        (k := C.card)
        (hk := le_rfl)).symm
  have hO_sum :
      O = ∑ i : Fin C.card, if i.1 < r ∧ x i = false then a (coverOrder i) else 0 := by
    -- Rewrite the omitted-prefix mass as a full guarded sum over the ordered cover.
    dsimp [O, K]
    simp [Finset.sum_filter]
  have hcapacity_le :
      selectorCapacity (a ∘ coverOrder) x ≤ partialSum C a coverOrder C.card - O := by
    have hcap_guarded :
        selectorCapacity (a ∘ coverOrder) x ≤
          ∑ i : Fin C.card,
            (a (coverOrder i) -
              if i.1 < r ∧ x i = false then a (coverOrder i) else 0) := by
      -- A selected coordinate contributes at most the full coefficient minus the omitted-prefix loss.
      unfold selectorCapacity
      refine Finset.sum_le_sum ?_
      intro i hi
      by_cases hir : i.1 < r <;> cases hxi : x i <;>
        simp [Function.comp, hir, hxi, ha_nonneg (coverOrder i)]
    calc
      selectorCapacity (a ∘ coverOrder) x
          ≤ ∑ i : Fin C.card,
              (a (coverOrder i) -
                if i.1 < r ∧ x i = false then a (coverOrder i) else 0) := hcap_guarded
      _ = (∑ i : Fin C.card, a (coverOrder i)) -
            ∑ i : Fin C.card,
              if i.1 < r ∧ x i = false then a (coverOrder i) else 0 := by
            rw [Finset.sum_sub_distrib]
      _ = partialSum C a coverOrder C.card - O := by
            rw [← hfull, ← hO_sum]
  have hpenalty_eq :
      selectorPenalty lam (a ∘ coverOrder) x = O - (K.card : ℝ) * lam := by
    have hpenalty_split :
        (∑ i : Fin C.card, if i.1 < r ∧ x i = false then a (coverOrder i) - lam else 0) =
          (∑ i : Fin C.card, if i.1 < r ∧ x i = false then a (coverOrder i) else 0) -
            ∑ i : Fin C.card, if i.1 < r ∧ x i = false then lam else 0 := by
      calc
        (∑ i : Fin C.card, if i.1 < r ∧ x i = false then a (coverOrder i) - lam else 0)
            = ∑ i : Fin C.card,
                ((if i.1 < r ∧ x i = false then a (coverOrder i) else 0) -
                  (if i.1 < r ∧ x i = false then lam else 0)) := by
                apply Finset.sum_congr rfl
                intro i hi
                by_cases hix : i.1 < r ∧ x i = false <;> simp [hix]
        _ = (∑ i : Fin C.card, if i.1 < r ∧ x i = false then a (coverOrder i) else 0) -
              ∑ i : Fin C.card, if i.1 < r ∧ x i = false then lam else 0 := by
                rw [Finset.sum_sub_distrib]
    have hlam_sum :
        (∑ i : Fin C.card, if i.1 < r ∧ x i = false then lam else 0) =
          (K.card : ℝ) * lam := by
      calc
        (∑ i : Fin C.card, if i.1 < r ∧ x i = false then lam else 0)
            = Finset.sum K (fun _ ↦ lam) := by
                dsimp [K]
                simpa using
                  (Finset.sum_filter
                    (s := Finset.univ)
                    (f := fun _ : Fin C.card ↦ lam)
                    (p := fun i : Fin C.card ↦ i.1 < r ∧ x i = false)).symm
        _ = (K.card : ℝ) * lam := by
              simp
    have hpenalty_guarded :
        selectorPenalty lam (a ∘ coverOrder) x =
          ∑ i : Fin C.card,
            if i.1 < r ∧ x i = false then a (coverOrder i) - lam else 0 := by
      -- Before the cut index a false selector pays `a_i - λ`, and after the cut index the penalty vanishes.
      unfold selectorPenalty
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases hir : i.1 < r
      · have hlt :
          lam < a (coverOrder i) := by
          simpa [lam, weight_succ C a coverOrder i.isLt] using
            coverWeight_gt_excess_before_cutIndex
              (a := a)
              (b := b)
              (C := C)
              (coverOrder := coverOrder)
              (r := r)
              hordered
              hr
              (h := i.1)
              hir
        have hmax :
            max (a (coverOrder i) - lam) 0 = a (coverOrder i) - lam := by
          rw [max_eq_left]
          linarith
        cases hxi : x i <;> simp [Function.comp, hir, hxi, hmax]
      · have hir' : r ≤ i.1 := Nat.le_of_not_gt hir
        have htail :
            weight C a coverOrder (i.1 + 1) ≤ lam := by
          exact hr.2.2.2 (i.1 + 1) (lt_of_le_of_lt hir' (Nat.lt_succ_self _))
            (Nat.succ_le_of_lt i.isLt)
        have hmax :
            max (a (coverOrder i) - lam) 0 = 0 := by
          rw [max_eq_right]
          have hle : a (coverOrder i) ≤ lam := by
            simpa [lam, weight_succ C a coverOrder i.isLt] using htail
          linarith
        cases hxi : x i <;> simp [Function.comp, hir, hxi, hmax]
    calc
      selectorPenalty lam (a ∘ coverOrder) x
          = ∑ i : Fin C.card,
              if i.1 < r ∧ x i = false then a (coverOrder i) - lam else 0 := hpenalty_guarded
      _ = (∑ i : Fin C.card, if i.1 < r ∧ x i = false then a (coverOrder i) else 0) -
            ∑ i : Fin C.card, if i.1 < r ∧ x i = false then lam else 0 := hpenalty_split
      _ = O - (K.card : ℝ) * lam := by
            rw [← hO_sum, hlam_sum]
  have hprofile :
      selectorObjective b lam (a ∘ coverOrder) z x ≤
        min (b - z) (partialSum C a coverOrder C.card - O) +
          (O - (K.card : ℝ) * lam) := by
    -- Replace the selector capacity and penalty by the scalar omitted-prefix profile.
    calc
      selectorObjective b lam (a ∘ coverOrder) z x
          = min (b - z) (selectorCapacity (a ∘ coverOrder) x) +
              selectorPenalty lam (a ∘ coverOrder) x := by
                rw [selectorObjective]
      _ ≤ min (b - z) (partialSum C a coverOrder C.card - O) +
            selectorPenalty lam (a ∘ coverOrder) x := by
              gcongr
      _ = min (b - z) (partialSum C a coverOrder C.card - O) +
            (O - (K.card : ℝ) * lam) := by
              rw [hpenalty_eq]
  dsimp [lam, K, O] at hprofile ⊢
  exact hprofile

/-- Every selector is dominated by the threshold selector with the same
number of false before-cut positions. -/
theorem selectorObjective_le_thresholdByFalsePrefixCount
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (x : Fin C.card → Bool) :
    selectorObjective b (flow_cover_excess a b C) (a ∘ coverOrder) z x ≤
      let K : Finset (Fin C.card) :=
        Finset.univ.filter (fun i : Fin C.card ↦ i.1 < r ∧ x i = false)
      selectorObjective b (flow_cover_excess a b C) (a ∘ coverOrder) z
        (thresholdSelector (t := C.card) K.card) := by
  let lam := flow_cover_excess a b C
  let K : Finset (Fin C.card) :=
    Finset.univ.filter (fun i : Fin C.card ↦ i.1 < r ∧ x i = false)
  let O : ℝ := Finset.sum K (fun i ↦ a (coverOrder i))
  have hK_lt : ∀ i ∈ K, i.1 < r := by
    intro i hi
    simpa [K] using (Finset.mem_filter.mp hi).2.1
  have hK_card : K.card ≤ r := by
    exact OrderedFlowCover.card_le_of_val_lt (C := C) (K := K) hK_lt
  have hO_le : O ≤ partialSum C a coverOrder K.card := by
    -- The omitted-prefix mass is dominated by the first `|K|` ordered coefficients.
    simpa [O] using
      OrderedFlowCover.orderedSubsetSum_le_partialSum_card
        (a := a)
        (C := C)
        (coverOrder := coverOrder)
        hordered
        K
  have hprofile_le :
      min (b - z) (partialSum C a coverOrder C.card - O) +
          (O - (K.card : ℝ) * lam) ≤
        min (b - z) (partialSum C a coverOrder C.card - partialSum C a coverOrder K.card) +
          (partialSum C a coverOrder K.card - (K.card : ℝ) * lam) := by
    -- Increasing the omitted mass can only increase the scalar profile.
    have hbase :=
      min_sub_add_monotone
        (d := b - z)
        (T := partialSum C a coverOrder C.card)
        (u := O)
        (v := partialSum C a coverOrder K.card)
        hO_le
    linarith
  -- Combine the omitted-mass bound with the threshold objective formula.
  calc
    selectorObjective b lam (a ∘ coverOrder) z x
        ≤ min (b - z) (partialSum C a coverOrder C.card - O) +
            (O - (K.card : ℝ) * lam) := by
              simpa [lam, K, O] using
                selectorObjective_le_falsePrefixProfile
                  (a := a)
                  (b := b)
                  (C := C)
                  (coverOrder := coverOrder)
                  (r := r)
                  (z := z)
                  ha_nonneg
                  hordered
                  hr
                  x
    _ ≤ min (b - z) (partialSum C a coverOrder C.card - partialSum C a coverOrder K.card) +
          (partialSum C a coverOrder K.card - (K.card : ℝ) * lam) := hprofile_le
    _ = selectorObjective b lam (a ∘ coverOrder) z
          (thresholdSelector (t := C.card) K.card) := by
          symm
          simpa [lam] using
            thresholdSelector_objective_eq
              (a := a)
              (b := b)
              (C := C)
              (coverOrder := coverOrder)
              (r := r)
              (z := z)
              hordered
              hr
              hK_card

/-- Every threshold selector on a constant interval is bounded by the
constant branch target. -/
private theorem thresholdObjective_le_constantIntervalTarget
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {h k : ℕ} (hh : h < r) (hk : k ≤ r)
    (hzpiece :
      z ∈ Set.Ico
        (partialSum C a coverOrder h)
        (partialSum C a coverOrder (h + 1) - flow_cover_excess a b C)) :
    selectorObjective b (flow_cover_excess a b C) (a ∘ coverOrder) z
        (thresholdSelector (t := C.card) k) ≤
      b - (h : ℝ) * flow_cover_excess a b C := by
  let lam := flow_cover_excess a b C
  have hlam_pos : 0 < lam := by
    -- Flow-cover excess is positive on a genuine flow cover.
    simpa [lam] using flow_cover_excess_pos a b C hC
  have hcard :
      partialSum C a coverOrder C.card = b + lam := by
    -- Normalize the full ordered sum once before the scalar case split.
    simpa [lam] using
      partialSum_card_eq_rhs_add_excess
        (a := a)
        (b := b)
        (C := C)
        (coverOrder := coverOrder)
        hcoverOrder
  rw [thresholdSelector_objective_eq
    (a := a)
    (b := b)
    (C := C)
    (coverOrder := coverOrder)
    (r := r)
    (z := z)
    hordered
    hr
    hk]
  by_cases hkh : k ≤ h
  · have hprefix_mono :
        partialSum C a coverOrder k - (k : ℝ) * lam ≤
          partialSum C a coverOrder h - (h : ℝ) * lam := by
      -- Before the cut index the scalar profile `μ_k - k λ` is monotone.
      simpa [lam] using
        OrderedFlowCover.partialSum_sub_card_mul_excess_mono_before_cutIndex
          (a := a)
          (b := b)
          (C := C)
          (coverOrder := coverOrder)
          (r := r)
          hordered
          hr
          hkh
          hh
    have hmin_le : min (b - z) (partialSum C a coverOrder C.card - partialSum C a coverOrder k) ≤
        b - z := min_le_left _ _
    -- If `k ≤ h`, clip by the demand and compare the prefix profile at `k` to the one at `h`.
    calc
      min (b - z) (partialSum C a coverOrder C.card - partialSum C a coverOrder k) +
          (partialSum C a coverOrder k - (k : ℝ) * lam)
          ≤ (b - z) + (partialSum C a coverOrder h - (h : ℝ) * lam) := by
              exact add_le_add hmin_le hprefix_mono
      _ ≤ b - (h : ℝ) * lam := by
            linarith [hzpiece.1]
  · have hhk : h < k := lt_of_not_ge hkh
    have hsucc_le_k : h + 1 ≤ k := Nat.succ_le_of_lt hhk
    have hk_card : k ≤ C.card := le_trans hk hr.2.1
    have hsucc_mono :
        partialSum C a coverOrder (h + 1) ≤ partialSum C a coverOrder k := by
      -- Later thresholds have at least as much ordered capacity as the first one past `h`.
      exact partialSum_mono_of_nonneg
        (a := a)
        (C := C)
        (coverOrder := coverOrder)
        ha_nonneg
        hsucc_le_k
        hk_card
    have htail_le_demand :
        partialSum C a coverOrder C.card - partialSum C a coverOrder k ≤ b - z := by
      -- Once `k > h`, the interval upper bound already forces the tail-capacity branch of the `min`.
      rw [hcard]
      linarith [hzpiece.2, hsucc_mono]
    have hk_real : (h + 1 : ℝ) ≤ k := by
      exact_mod_cast hsucc_le_k
    -- If `k > h`, the exact threshold value is `b - (k - 1) λ`, which is at most `b - h λ`.
    rw [min_eq_right htail_le_demand, hcard]
    ring_nf
    nlinarith

/-- Every threshold selector on a gap interval is bounded by the affine
gap branch target. -/
private theorem thresholdObjective_le_gapIntervalTarget
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {h k : ℕ} (hh₁ : 1 ≤ h) (hh₂ : h < r) (hk : k ≤ r)
    (hzpiece :
      z ∈ Set.Ico
        (partialSum C a coverOrder h - flow_cover_excess a b C)
        (partialSum C a coverOrder h)) :
    selectorObjective b (flow_cover_excess a b C) (a ∘ coverOrder) z
        (thresholdSelector (t := C.card) k) ≤
      b - z + partialSum C a coverOrder h - (h : ℝ) * flow_cover_excess a b C := by
  let lam := flow_cover_excess a b C
  have hlam_pos : 0 < lam := by
    -- The affine gap comparison also relies on positivity of the excess parameter.
    simpa [lam] using flow_cover_excess_pos a b C hC
  have hcard :
      partialSum C a coverOrder C.card = b + lam := by
    -- Normalize the terminal ordered sum before splitting on the threshold index.
    simpa [lam] using
      partialSum_card_eq_rhs_add_excess
        (a := a)
        (b := b)
        (C := C)
        (coverOrder := coverOrder)
        hcoverOrder
  rw [thresholdSelector_objective_eq
    (a := a)
    (b := b)
    (C := C)
    (coverOrder := coverOrder)
    (r := r)
    (z := z)
    hordered
    hr
    hk]
  by_cases hkh : k ≤ h
  · have hprefix_mono :
        partialSum C a coverOrder k - (k : ℝ) * lam ≤
          partialSum C a coverOrder h - (h : ℝ) * lam := by
      -- Before the cut index the same monotone prefix profile controls the gap branch.
      simpa [lam] using
        OrderedFlowCover.partialSum_sub_card_mul_excess_mono_before_cutIndex
          (a := a)
          (b := b)
          (C := C)
          (coverOrder := coverOrder)
          (r := r)
          hordered
          hr
          hkh
          hh₂
    have hmin_le : min (b - z) (partialSum C a coverOrder C.card - partialSum C a coverOrder k) ≤
        b - z := min_le_left _ _
    calc
      min (b - z) (partialSum C a coverOrder C.card - partialSum C a coverOrder k) +
          (partialSum C a coverOrder k - (k : ℝ) * lam)
          ≤ (b - z) + (partialSum C a coverOrder h - (h : ℝ) * lam) := by
              exact add_le_add hmin_le hprefix_mono
      _ = b - z + partialSum C a coverOrder h - (h : ℝ) * lam := by
            ring
  · have hhk : h < k := lt_of_not_ge hkh
    have hsucc_le_k : h + 1 ≤ k := Nat.succ_le_of_lt hhk
    have hk_card : k ≤ C.card := le_trans hk hr.2.1
    have hsucc_mono :
        partialSum C a coverOrder (h + 1) ≤ partialSum C a coverOrder k := by
      -- Any later threshold has at least the `(h + 1)`-tail capacity.
      exact partialSum_mono_of_nonneg
        (a := a)
        (C := C)
        (coverOrder := coverOrder)
        ha_nonneg
        hsucc_le_k
        hk_card
    have hweight_gt :
        lam < weight C a coverOrder (h + 1) := by
      -- The first coefficient after `h` still lies before the cut, so it exceeds `λ`.
      simpa [lam] using
        coverWeight_gt_excess_before_cutIndex
          (a := a)
          (b := b)
          (C := C)
          (coverOrder := coverOrder)
          (r := r)
          hordered
          hr
          (h := h)
          hh₂
    have hnext_gap :
        partialSum C a coverOrder h <
          partialSum C a coverOrder (h + 1) - lam := by
      -- The gap upper endpoint sits strictly before the next shifted breakpoint.
      have hweight_gt' :
          lam < a (coverOrder ⟨h, lt_of_lt_of_le hh₂ hr.2.1⟩) := by
        simpa [weight_succ C a coverOrder (lt_of_lt_of_le hh₂ hr.2.1)] using hweight_gt
      rw [partialSum_succ, weight_succ C a coverOrder (lt_of_lt_of_le hh₂ hr.2.1)]
      linarith
    have htail_le_demand :
        partialSum C a coverOrder C.card - partialSum C a coverOrder k ≤ b - z := by
      -- Since `z < μ_h < μ_{h+1} - λ ≤ μ_k - λ`, the `min` again takes the tail-capacity branch.
      rw [hcard]
      linarith [hzpiece.2, hnext_gap, hsucc_mono]
    have hk_real : (h + 1 : ℝ) ≤ k := by
      exact_mod_cast hsucc_le_k
    have hbase :
        b + lam - (k : ℝ) * lam ≤ b - (h : ℝ) * lam := by
      -- The exact threshold value decays once the cutoff moves beyond `h`.
      nlinarith
    have htarget_ge :
        b - (h : ℝ) * lam ≤ b - lam * ↑h - z + partialSum C a coverOrder h := by
      -- The affine target dominates the constant level because `z < μ_h`.
      linarith [hzpiece.2]
    rw [min_eq_right htail_le_demand, hcard]
    ring_nf
    exact le_trans hbase htarget_ge

/-- Let `C` be a flow cover with nonnegative capacities enumerated in nonincreasing
order. Write `λ` for the cover excess, `μ_h` for the ordered prefix sums, and `r`
for the cut index at `λ`. For `z ∈ [0, b]` and `h < r`, the lifting function
equals `h λ` on `[μ_h, μ_(h+1) - λ)`. -/
theorem flow_cover_lifting_function_eq_constant_on_cover_intervals
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hz : z ∈ Set.Icc (0 : ℝ) b)
    {h : ℕ} (hh : h < r)
    (hzpiece :
      z ∈ Set.Ico
        (partialSum C a coverOrder h)
        (partialSum C a coverOrder (h + 1) - flow_cover_excess a b C)) :
    flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) z =
      (h : ℝ) * flow_cover_excess a b C := by
  let lam := flow_cover_excess a b C
  let S := flow_cover_lifting_objective_values b lam (a ∘ coverOrder) z
  let targetSup : ℝ := b - (h : ℝ) * lam
  have hdemand_nonneg : 0 ≤ b - z := by
    -- The global interval hypothesis places `z` inside `[0,b]`.
    linarith [hz.2]
  have hS_bdd : BddAbove S := by
    -- A coarse demand-plus-penalty bound already controls the objective set.
    simpa [S, lam] using
      flow_cover_lifting_objective_values_bddAbove b lam (a ∘ coverOrder) z
  have hthreshold_value :
      selectorObjective b lam (a ∘ coverOrder) z
          (thresholdSelector (t := C.card) (h + 1)) = targetSup := by
    -- The source threshold witness with cutoff `h + 1` realizes the constant-piece value.
    simpa [lam, targetSup] using
      constantInterval_thresholdSelector_objective_eq
        (a := a)
        (b := b)
        (C := C)
        (coverOrder := coverOrder)
        (r := r)
        (z := z)
        hcoverOrder
        hordered
        hr
        hh
        hzpiece
  have hthreshold_mem :
      selectorObjective b lam (a ∘ coverOrder) z
          (thresholdSelector (t := C.card) (h + 1)) ∈ S := by
    -- Realize the threshold objective by a feasible bounded fill.
    simpa [S, lam] using
      selectorObjective_mem
        (a := a ∘ coverOrder)
        (b := b)
        (lam := lam)
        (z := z)
        (ha_nonneg := fun i ↦ ha_nonneg (coverOrder i))
        hdemand_nonneg
        (thresholdSelector (t := C.card) (h + 1))
  have htarget_mem : targetSup ∈ S := by
    -- Rewrite the threshold witness value to the target objective level.
    simpa [hthreshold_value] using hthreshold_mem
  have hfun_le :
      flow_cover_lifting_function b lam (a ∘ coverOrder) z ≤ (h : ℝ) * lam := by
    -- The explicit threshold witness gives the textbook lower bound on the supremum.
    have hsSup_ge : targetSup ≤ sSup S := le_csSup hS_bdd htarget_mem
    change b - sSup S ≤ (h : ℝ) * lam
    linarith
  have hobjective_upper :
      ∀ {v : ℝ}, v ∈ S → v ≤ targetSup := by
    intro v hv
    rcases objectiveValue_le_selectorObjective hv with ⟨x, hxv⟩
    let K : Finset (Fin C.card) :=
      Finset.univ.filter (fun i : Fin C.card ↦ i.1 < r ∧ x i = false)
    have hK_lt : ∀ i ∈ K, i.1 < r := by
      intro i hi
      simpa [K] using (Finset.mem_filter.mp hi).2.1
    have hK_card : K.card ≤ r := by
      exact OrderedFlowCover.card_le_of_val_lt (C := C) (K := K) hK_lt
    have hnormalize :
        selectorObjective b lam (a ∘ coverOrder) z x ≤
          selectorObjective b lam (a ∘ coverOrder) z
            (thresholdSelector (t := C.card) K.card) := by
      -- Normalize the arbitrary selector by the number of false before-cut positions.
      simpa [lam, K] using
        selectorObjective_le_thresholdByFalsePrefixCount
          (a := a)
          (b := b)
          (C := C)
          (coverOrder := coverOrder)
          (r := r)
          (z := z)
          ha_nonneg
          hordered
          hr
          x
    have hthreshold_upper :
        selectorObjective b lam (a ∘ coverOrder) z
            (thresholdSelector (t := C.card) K.card) ≤ targetSup := by
      -- Every threshold selector on this interval is bounded by the constant branch target.
      simpa [lam, targetSup] using
        thresholdObjective_le_constantIntervalTarget
          (a := a)
          (b := b)
          (C := C)
          (coverOrder := coverOrder)
          (r := r)
          (z := z)
          ha_nonneg
          hC
          hcoverOrder
          hordered
          hr
          (h := h)
          (k := K.card)
          hh
          hK_card
          hzpiece
    exact le_trans hxv (le_trans hnormalize hthreshold_upper)
  have hS_nonempty : S.Nonempty := ⟨targetSup, htarget_mem⟩
  have hfun_ge :
      (h : ℝ) * lam ≤ flow_cover_lifting_function b lam (a ∘ coverOrder) z := by
    -- Bounding every feasible value by the same target closes the reverse inequality.
    have hsSup_le : sSup S ≤ targetSup := csSup_le hS_nonempty (by
      intro v hv
      exact hobjective_upper hv)
    change (h : ℝ) * lam ≤ b - sSup S
    linarith
  -- The two bounds pin down the constant piece of the lifting function.
  simpa [lam] using le_antisymm hfun_le hfun_ge

/-- Let `C` be a flow cover with nonnegative capacities enumerated in nonincreasing
order. Write `λ` for the cover excess, `μ_h` for the ordered prefix sums, and `r`
for the cut index at `λ`. For `z ∈ [0, b]` and `1 ≤ h < r`, the lifting function
equals `z - μ_h + h λ` on `[μ_h - λ, μ_h)`. -/
theorem flow_cover_lifting_function_eq_affine_on_gap_intervals
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hz : z ∈ Set.Icc (0 : ℝ) b)
    {h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : h < r)
    (hzpiece :
      z ∈ Set.Ico
        (partialSum C a coverOrder h - flow_cover_excess a b C)
        (partialSum C a coverOrder h)) :
    flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) z =
      z - partialSum C a coverOrder h + (h : ℝ) * flow_cover_excess a b C := by
  let lam := flow_cover_excess a b C
  let S := flow_cover_lifting_objective_values b lam (a ∘ coverOrder) z
  let targetSup : ℝ := b - z + partialSum C a coverOrder h - (h : ℝ) * lam
  have hdemand_nonneg : 0 ≤ b - z := by
    -- The global interval hypothesis places `z` inside `[0,b]`.
    linarith [hz.2]
  have hS_bdd : BddAbove S := by
    -- A coarse demand-plus-penalty bound already controls the objective set.
    simpa [S, lam] using
      flow_cover_lifting_objective_values_bddAbove b lam (a ∘ coverOrder) z
  have hthreshold_value :
      selectorObjective b lam (a ∘ coverOrder) z
          (thresholdSelector (t := C.card) h) = targetSup := by
    -- The source threshold witness with cutoff `h` realizes the affine gap value.
    simpa [lam, targetSup] using
      gapInterval_thresholdSelector_objective_eq
        (a := a)
        (b := b)
        (C := C)
        (coverOrder := coverOrder)
        (r := r)
        (z := z)
        hcoverOrder
        hordered
        hr
        hh₂
        hzpiece
  have hthreshold_mem :
      selectorObjective b lam (a ∘ coverOrder) z
          (thresholdSelector (t := C.card) h) ∈ S := by
    -- Realize the threshold objective by a feasible bounded fill.
    simpa [S, lam] using
      selectorObjective_mem
        (a := a ∘ coverOrder)
        (b := b)
        (lam := lam)
        (z := z)
        (ha_nonneg := fun i ↦ ha_nonneg (coverOrder i))
        hdemand_nonneg
        (thresholdSelector (t := C.card) h)
  have htarget_mem : targetSup ∈ S := by
    -- Rewrite the threshold witness value to the target objective level.
    simpa [hthreshold_value] using hthreshold_mem
  have hfun_le :
      flow_cover_lifting_function b lam (a ∘ coverOrder) z ≤
        z - partialSum C a coverOrder h + (h : ℝ) * lam := by
    -- The explicit threshold witness gives the textbook lower bound on the supremum.
    have hsSup_ge : targetSup ≤ sSup S := le_csSup hS_bdd htarget_mem
    change b - sSup S ≤ z - partialSum C a coverOrder h + (h : ℝ) * lam
    linarith
  have hobjective_upper :
      ∀ {v : ℝ}, v ∈ S → v ≤ targetSup := by
    intro v hv
    rcases objectiveValue_le_selectorObjective hv with ⟨x, hxv⟩
    let K : Finset (Fin C.card) :=
      Finset.univ.filter (fun i : Fin C.card ↦ i.1 < r ∧ x i = false)
    have hK_lt : ∀ i ∈ K, i.1 < r := by
      intro i hi
      simpa [K] using (Finset.mem_filter.mp hi).2.1
    have hK_card : K.card ≤ r := by
      exact OrderedFlowCover.card_le_of_val_lt (C := C) (K := K) hK_lt
    have hnormalize :
        selectorObjective b lam (a ∘ coverOrder) z x ≤
          selectorObjective b lam (a ∘ coverOrder) z
            (thresholdSelector (t := C.card) K.card) := by
      -- Normalize the arbitrary selector by the same false-prefix count used in the constant case.
      simpa [lam, K] using
        selectorObjective_le_thresholdByFalsePrefixCount
          (a := a)
          (b := b)
          (C := C)
          (coverOrder := coverOrder)
          (r := r)
          (z := z)
          ha_nonneg
          hordered
          hr
          x
    have hthreshold_upper :
        selectorObjective b lam (a ∘ coverOrder) z
            (thresholdSelector (t := C.card) K.card) ≤ targetSup := by
      -- The branch-specific threshold bound now matches the affine gap target.
      simpa [lam, targetSup] using
        thresholdObjective_le_gapIntervalTarget
          (a := a)
          (b := b)
          (C := C)
          (coverOrder := coverOrder)
          (r := r)
          (z := z)
          ha_nonneg
          hC
          hcoverOrder
          hordered
          hr
          (h := h)
          (k := K.card)
          hh₁
          hh₂
          hK_card
          hzpiece
    exact le_trans hxv (le_trans hnormalize hthreshold_upper)
  have hS_nonempty : S.Nonempty := ⟨targetSup, htarget_mem⟩
  have hfun_ge :
      z - partialSum C a coverOrder h + (h : ℝ) * lam ≤
        flow_cover_lifting_function b lam (a ∘ coverOrder) z := by
    -- The selector normalization and threshold comparison control every feasible value.
    have hsSup_le : sSup S ≤ targetSup := csSup_le hS_nonempty (by
      intro v hv
      exact hobjective_upper hv)
    change z - partialSum C a coverOrder h + (h : ℝ) * lam ≤ b - sSup S
    linarith
  -- The matching inequalities force the affine gap formula.
  simpa [lam] using le_antisymm hfun_le hfun_ge

/-- Let `C` be a flow cover with nonnegative capacities enumerated in nonincreasing
order. Write `λ` for the cover excess, `μ_r` for the ordered prefix sum at the cut
index `r` for `λ`, and take `z ∈ [0, b]`. On the closed interval
`[μ_r - λ, b]` the lifting function equals `z - μ_r + r λ`. -/
theorem flow_cover_lifting_function_eq_affine_on_final_interval
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hz : z ∈ Set.Icc (0 : ℝ) b)
    (hzpiece :
      z ∈ Set.Icc (partialSum C a coverOrder r - flow_cover_excess a b C) b) :
    flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) z =
      z - partialSum C a coverOrder r + (r : ℝ) * flow_cover_excess a b C := by
  let lam := flow_cover_excess a b C
  let S := flow_cover_lifting_objective_values b lam (a ∘ coverOrder) z
  let targetSup : ℝ := b - z + (partialSum C a coverOrder r - (r : ℝ) * lam)
  have hk : r ≤ C.card := hr.2.1
  let tailCapacity : Fin C.card → ℝ := fun i ↦
    if r ≤ i.1 then a (coverOrder i) else 0
  have htailCapacity_nonneg : ∀ i, 0 ≤ tailCapacity i := by
    intro i
    by_cases hir : r ≤ i.1
    · simp [tailCapacity, hir]
      exact ha_nonneg (coverOrder i)
    · simp [tailCapacity, hir]
  have hdemand_nonneg : 0 ≤ b - z := by
    -- The global interval hypothesis places `z` inside `[0,b]`.
    linarith [hz.2]
  have hdemand_le_tail :
      b - z ≤ ∑ i : Fin C.card, tailCapacity i := by
    -- The terminal interval starts exactly when the tail capacity from `r + 1` onward
    -- becomes large enough to absorb the residual demand `b - z`.
    have htailSum :
        (∑ i : Fin C.card, tailCapacity i) =
          partialSum C a coverOrder C.card - partialSum C a coverOrder r := by
      simpa [tailCapacity] using
        OrderedFlowCover.suffixCapacity_eq_partialSum_sub
          (a := a) (C := C) (coverOrder := coverOrder) (k := r) hk
    have hcard :
        partialSum C a coverOrder C.card = b + lam := by
      simpa [lam] using
        partialSum_card_eq_rhs_add_excess
          (a := a) (b := b) (C := C) (coverOrder := coverOrder) hcoverOrder
    rw [htailSum, hcard]
    linarith [hzpiece.1]
  obtain ⟨yWitness, hyWitness_nonneg, hyWitness_le, hyWitness_sum⟩ :=
    Fin.exists_bounded_sum_eq
      (w := tailCapacity)
      htailCapacity_nonneg
      hdemand_nonneg
      hdemand_le_tail
  let xWitness : Fin C.card → Bool := fun i ↦ if r ≤ i.1 then true else false
  have hprefixPenalty :
      (∑ i : Fin C.card, if i.1 < r then a (coverOrder i) - lam else 0) =
        partialSum C a coverOrder r - (r : ℝ) * lam := by
    simpa [lam] using
      prefixPenaltySum_eq
        (a := a) (C := C) (coverOrder := coverOrder) (lam := lam)
        (k := r) hk
  have htarget_mem : targetSup ∈ S := by
    -- The source witness turns every after-cut selector on, fills exactly `b - z` tail capacity,
    -- and keeps all earlier selectors off.
    refine (mem_flow_cover_lifting_objective_values_iff b lam (a ∘ coverOrder) z targetSup).2 ?_
    refine ⟨xWitness, yWitness, hyWitness_nonneg, ?_, ?_, ?_⟩
    · simpa [targetSup] using hyWitness_sum.le
    · intro i
      by_cases hir : r ≤ i.1
      · simpa [tailCapacity, xWitness, hir] using hyWitness_le i
      · simpa [tailCapacity, xWitness, hir] using hyWitness_le i
    · have hpenalty_eval :
          (∑ i : Fin C.card,
              max (a (coverOrder i) - lam) 0 *
                (1 - if xWitness i then (1 : ℝ) else 0)) =
            ∑ i : Fin C.card, if i.1 < r then a (coverOrder i) - lam else 0 := by
        -- The witness leaves the first `r` selectors off and turns all later selectors on.
        refine Finset.sum_congr rfl ?_
        intro i hi
        by_cases hik : i.1 < r
        · have hlt :
              lam < a (coverOrder i) := by
            simpa [lam, weight_succ C a coverOrder i.isLt] using
              coverWeight_gt_excess_before_cutIndex
                (a := a) (b := b) (C := C) (coverOrder := coverOrder)
                (r := r) hordered hr (h := i.1) hik
          have hpenalty_eq : max (a (coverOrder i) - lam) 0 = a (coverOrder i) - lam := by
            rw [max_eq_left]
            linarith
          have hx_false : xWitness i = false := by
            simp [xWitness, Nat.not_le_of_lt hik]
          simp [hik, hx_false, hpenalty_eq]
        · have hx_true : xWitness i = true := by
            simp [xWitness, Nat.le_of_not_gt hik]
          simp [hik, hx_true]
      calc
        targetSup
            = (∑ i : Fin C.card, yWitness i) +
                ∑ i : Fin C.card,
                  max (a (coverOrder i) - lam) 0 *
                    (1 - if xWitness i then (1 : ℝ) else 0) := by
              rw [hyWitness_sum, hpenalty_eval, hprefixPenalty]
        _ =
            ∑ i : Fin C.card,
              (yWitness i +
                max (a (coverOrder i) - lam) 0 *
                  (1 - if xWitness i then (1 : ℝ) else 0)) := by
              rw [Finset.sum_add_distrib]
  have hobjective_upper :
      ∀ {v : ℝ}, v ∈ S → v ≤ targetSup := by
    intro v hv
    rcases (mem_flow_cover_lifting_objective_values_iff b lam (a ∘ coverOrder) z v).1 hv with
      ⟨x, y, hy_nonneg, hy_sum, hy_cap, hv_eq⟩
    have hpenalty_le :
        (∑ i : Fin C.card,
            max (a (coverOrder i) - lam) 0 *
              (1 - if x i then (1 : ℝ) else 0)) ≤
          ∑ i : Fin C.card, if i.1 < r then a (coverOrder i) - lam else 0 := by
      -- Before the cut the penalty factor is at most the exact difference `a_i - λ`,
      -- while after the cut the penalty itself vanishes.
      refine Finset.sum_le_sum ?_
      intro i hi
      by_cases hik : i.1 < r
      · have hlt :
            lam < a (coverOrder i) := by
          simpa [lam, weight_succ C a coverOrder i.isLt] using
            coverWeight_gt_excess_before_cutIndex
              (a := a) (b := b) (C := C) (coverOrder := coverOrder)
              (r := r) hordered hr (h := i.1) hik
        have hpenalty_eq : max (a (coverOrder i) - lam) 0 = a (coverOrder i) - lam := by
          rw [max_eq_left]
          linarith
        cases hxi : x i
        · simp [hik, hxi, hpenalty_eq]
        · have hnonneg : 0 ≤ a (coverOrder i) - lam := by
            linarith
          simp [hik, hxi, hpenalty_eq, hnonneg]
      · have hir : r ≤ i.1 := Nat.le_of_not_gt hik
        have htail :
            weight C a coverOrder (i.1 + 1) ≤ lam := by
          exact hr.2.2.2 (i.1 + 1) (lt_of_le_of_lt hir (Nat.lt_succ_self _))
            (Nat.succ_le_of_lt i.isLt)
        have hpenalty_zero : max (a (coverOrder i) - lam) 0 = 0 := by
          rw [max_eq_right]
          have hle : a (coverOrder i) ≤ lam := by
            simpa [lam, weight_succ C a coverOrder i.isLt] using htail
          linarith
        simp [hik, hpenalty_zero]
    have hv_split :
        v =
          (∑ i : Fin C.card, y i) +
            ∑ i : Fin C.card,
              max (a (coverOrder i) - lam) 0 *
                (1 - if x i then (1 : ℝ) else 0) := by
      rw [hv_eq, Finset.sum_add_distrib]
      simp [Function.comp]
    calc
      v ≤ (b - z) +
            ∑ i : Fin C.card, if i.1 < r then a (coverOrder i) - lam else 0 := by
            rw [hv_split]
            linarith
      _ = targetSup := by
            rw [hprefixPenalty]
  have hS_bdd : BddAbove S := ⟨targetSup, by
    intro v hv
    exact hobjective_upper hv⟩
  have hS_nonempty : S.Nonempty := ⟨targetSup, htarget_mem⟩
  have hfun_upper :
      flow_cover_lifting_function b lam (a ∘ coverOrder) z ≤
        z - partialSum C a coverOrder r + (r : ℝ) * lam := by
    -- The explicit textbook witness gives a lower bound on the supremum.
    have hsSup_ge : targetSup ≤ sSup S := le_csSup hS_bdd htarget_mem
    change b - sSup S ≤ z - partialSum C a coverOrder r + (r : ℝ) * lam
    linarith
  have hfun_lower :
      z - partialSum C a coverOrder r + (r : ℝ) * lam ≤
        flow_cover_lifting_function b lam (a ∘ coverOrder) z := by
    -- Any feasible witness has objective at most the same textbook value.
    have hsSup_le : sSup S ≤ targetSup := csSup_le hS_nonempty (by
      intro v hv
      exact hobjective_upper hv)
    change z - partialSum C a coverOrder r + (r : ℝ) * lam ≤ b - sSup S
    linarith
  -- The matching upper and lower bounds force the final affine formula.
  simpa [lam] using le_antisymm hfun_upper hfun_lower

/-- For a flow cover with nonnegative capacities enumerated in nonincreasing order,
let `λ` be its excess, `μ_h` its ordered prefix sums, and `r` the cut index at `λ`.
For `z ∈ [0, b]`, the lifting function equals `h λ` on `[μ_h, μ_(h+1) - λ)`
when `h < r`, equals `z - μ_h + h λ` on `[μ_h - λ, μ_h)` when `1 ≤ h < r`,
and equals `z - μ_r + r λ` on `[μ_r - λ, b]`. -/
theorem flow_cover_lifting_function_piecewise
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hz : z ∈ Set.Icc (0 : ℝ) b) :
    (∀ {h : ℕ}, h < r →
      z ∈ Set.Ico
        (partialSum C a coverOrder h)
        (partialSum C a coverOrder (h + 1) - flow_cover_excess a b C) →
      flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) z =
        (h : ℝ) * flow_cover_excess a b C) ∧
    (∀ {h : ℕ}, 1 ≤ h → h < r →
      z ∈ Set.Ico
        (partialSum C a coverOrder h - flow_cover_excess a b C)
        (partialSum C a coverOrder h) →
      flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) z =
        z - partialSum C a coverOrder h + (h : ℝ) * flow_cover_excess a b C) ∧
    (z ∈ Set.Icc (partialSum C a coverOrder r - flow_cover_excess a b C) b →
      flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) z =
        z - partialSum C a coverOrder r + (r : ℝ) * flow_cover_excess a b C) := by
  constructor
  · intro h hh hzpiece
    -- Reuse the constant-piece companion theorem on the current interval.
    exact flow_cover_lifting_function_eq_constant_on_cover_intervals
      (a := a)
      (b := b)
      (C := C)
      (coverOrder := coverOrder)
      (r := r)
      (z := z)
      ha_nonneg
      hC
      hcoverOrder
      hordered
      hr
      hz
      hh
      hzpiece
  constructor
  · intro h hh₁ hh₂ hzpiece
    -- Reuse the gap-piece companion theorem on the current interval.
    exact flow_cover_lifting_function_eq_affine_on_gap_intervals
      (a := a)
      (b := b)
      (C := C)
      (coverOrder := coverOrder)
      (r := r)
      (z := z)
      ha_nonneg
      hC
      hcoverOrder
      hordered
      hr
      hz
      hh₁
      hh₂
      hzpiece
  · intro hzpiece
    -- Reuse the final affine companion theorem on the terminal interval.
    exact flow_cover_lifting_function_eq_affine_on_final_interval
      (a := a)
      (b := b)
      (C := C)
      (coverOrder := coverOrder)
      (r := r)
      (z := z)
      ha_nonneg
      hC
      hcoverOrder
      hordered
      hr
      hz
      hzpiece

end

public section

open scoped BigOperators
open OrderedFlowCover
open SequenceIndependentLifting

/-- For an antitone cover order with cut index `r` at the cover excess `λ`, the adjusted
prefix `μ_k - k * λ` is subadditive for indices at most `r` when their sum is capped at `r`. -/
theorem OrderedFlowCover.adjustedPartialSum_min_add_le
    {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n) (r : ℕ)
    (hordered : Antitone fun i : Fin C.card ↦ a (coverOrder i))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {h k : ℕ} (hh : h ≤ r) (hk : k ≤ r) :
    partialSum C a coverOrder (min r (h + k)) -
        ((min r (h + k) : ℕ) : ℝ) * flow_cover_excess a b C ≤
      (partialSum C a coverOrder h - (h : ℝ) * flow_cover_excess a b C) +
        (partialSum C a coverOrder k - (k : ℝ) * flow_cover_excess a b C) := by
  let lam := flow_cover_excess a b C
  induction k with
  | zero =>
      -- Capping `h + 0` does nothing, and the adjusted zeroth prefix is zero.
      simp [Nat.min_eq_right hh, partialSum]
  | succ k ih =>
      have hk_le : k ≤ r := by
        omega
      have hstep :
          partialSum C a coverOrder (k + 1) - (k + 1 : ℝ) * lam =
            (partialSum C a coverOrder k - (k : ℝ) * lam) +
              (weight C a coverOrder (k + 1) - lam) := by
        -- Peel off the last adjusted weight using the normalized successor interface.
        exact adjustedPartialSum_succ a C coverOrder lam k
      by_cases hsum : h + k < r
      · have hsum_card : h + k < C.card := lt_of_lt_of_le hsum hr.2.1
        have hk_card : k < C.card := by
          omega
        have hweight :
            weight C a coverOrder (h + k + 1) ≤ weight C a coverOrder (k + 1) := by
          rw [weight_succ C a coverOrder hsum_card, weight_succ C a coverOrder hk_card]
          have hindex : (⟨k, hk_card⟩ : Fin C.card) ≤ ⟨h + k, hsum_card⟩ := by
            exact_mod_cast Nat.le_add_left k h
          exact hordered hindex
        have hleftStep :
            partialSum C a coverOrder (h + k + 1) - (h + k + 1 : ℝ) * lam =
              (partialSum C a coverOrder (h + k) - (h + k : ℝ) * lam) +
                (weight C a coverOrder (h + k + 1) - lam) := by
          -- Advance the uncapped sum by the same adjusted-weight successor rule.
          simpa only [Nat.cast_add, Nat.cast_one] using
            adjustedPartialSum_succ a C coverOrder lam (h + k)
        have hmin_old : min r (h + k) = h + k := Nat.min_eq_right hsum.le
        have hmin_new : min r (h + (k + 1)) = h + k + 1 := by
          omega
        have ih' := ih hk_le
        rw [hmin_old] at ih'
        push_cast at ih'
        rw [hmin_new]
        push_cast
        dsimp [lam] at hleftStep hstep
        rw [hleftStep, hstep]
        linarith
      · have hmin_old : min r (h + k) = r := Nat.min_eq_left (Nat.le_of_not_gt hsum)
        have hmin_new : min r (h + (k + 1)) = r := by
          omega
        have hk_lt : k < r := by
          omega
        have hweight_pos : lam < weight C a coverOrder (k + 1) := by
          simpa [lam] using
            coverWeight_gt_excess_before_cutIndex
              (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r)
              hordered hr hk_lt
        have ih' := ih hk_le
        rw [hmin_old] at ih'
        rw [hmin_new]
        push_cast
        dsimp [lam] at hstep
        rw [hstep]
        linarith

/-- At every point of `[0, b]`, the lifting function of an antitone flow cover with
nonnegative capacities and cut index `r` follows either the final affine formula or the
max-deficit formula of an active stage before `r`. -/
theorem flowCoverLiftingFunction_stageProfile
    {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n) (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun i : Fin C.card ↦ a (coverOrder i))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) b) :
    (partialSum C a coverOrder r - flow_cover_excess a b C ≤ z ∧
      flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) z =
        z - partialSum C a coverOrder r + (r : ℝ) * flow_cover_excess a b C) ∨
    ∃ h, h < r ∧
      partialSum C a coverOrder h - flow_cover_excess a b C ≤ z ∧
      z < partialSum C a coverOrder (h + 1) - flow_cover_excess a b C ∧
      flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) z =
        (h : ℝ) * flow_cover_excess a b C -
          max 0 (partialSum C a coverOrder h - z) := by
  let lam := flow_cover_excess a b C
  have hlam_pos : 0 < lam := by
    simpa [lam] using flow_cover_excess_pos a b C hC
  by_cases hfinal : partialSum C a coverOrder r - lam ≤ z
  · left
    refine ⟨hfinal, ?_⟩
    -- Apply the terminal affine formula on its defining interval.
    simpa [lam] using
      flow_cover_lifting_function_eq_affine_on_final_interval
        (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r) (z := z)
        ha_nonneg hC hcoverOrder hordered hr hz ⟨hfinal, hz.2⟩
  · have hz_lt_final : z < partialSum C a coverOrder r - lam := lt_of_not_ge hfinal
    have hr_pos : 1 ≤ r := hr.1
    have hr_pred : r - 1 < r := Nat.pred_lt (Nat.ne_of_gt hr_pos)
    have hr_succ : r - 1 + 1 = r := Nat.sub_add_cancel hr_pos
    have hexists :
        ∃ q : ℕ, q < r ∧ z < partialSum C a coverOrder (q + 1) - lam := by
      exact ⟨r - 1, hr_pred, by simpa [hr_succ] using hz_lt_final⟩
    let h := Nat.find hexists
    have hh : h < r := (Nat.find_spec hexists).1
    have hupper : z < partialSum C a coverOrder (h + 1) - lam :=
      (Nat.find_spec hexists).2
    have hlower : partialSum C a coverOrder h - lam ≤ z := by
      by_cases hh_zero : h = 0
      · have hpartial_zero : partialSum C a coverOrder h = 0 := by
          simp [hh_zero, partialSum]
        rw [hpartial_zero]
        linarith [hz.1]
      · have hh_pos : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh_zero
        by_contra hnot
        have hprev :
            h - 1 < r ∧ z < partialSum C a coverOrder (h - 1 + 1) - lam := by
          have hprev_lt : h - 1 < r := by
            omega
          have hprev_upper : z < partialSum C a coverOrder (h - 1 + 1) - lam := by
            simpa [Nat.sub_add_cancel hh_pos] using lt_of_not_ge hnot
          exact ⟨hprev_lt, hprev_upper⟩
        have hfind_le : h ≤ h - 1 := by
          simpa [h] using Nat.find_min' hexists hprev
        omega
    right
    refine ⟨h, hh, hlower, hupper, ?_⟩
    by_cases hz_mu : z < partialSum C a coverOrder h
    · have hh_pos : 1 ≤ h := by
        by_contra hnot
        have hh_zero : h = 0 := by omega
        have hnot_lt : ¬ z < partialSum C a coverOrder h := by
          simpa [hh_zero, partialSum] using not_lt_of_ge hz.1
        exact hnot_lt hz_mu
      have hgap :=
        flow_cover_lifting_function_eq_affine_on_gap_intervals
          (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r) (z := z)
          ha_nonneg hC hcoverOrder hordered hr hz hh_pos hh ⟨hlower, hz_mu⟩
      have hdeficit_nonneg : 0 ≤ partialSum C a coverOrder h - z := by
        linarith
      rw [max_eq_right hdeficit_nonneg]
      rw [hgap]
      ring
    · have hconstant :=
        flow_cover_lifting_function_eq_constant_on_cover_intervals
          (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r) (z := z)
          ha_nonneg hC hcoverOrder hordered hr hz hh ⟨le_of_not_gt hz_mu, hupper⟩
      have hdeficit_nonpos : partialSum C a coverOrder h - z ≤ 0 := by
        linarith
      rw [max_eq_left hdeficit_nonpos]
      simpa [lam] using hconstant

/-- For an antitone flow cover with nonnegative capacities and excess `λ`, once
`z ∈ [0, b]` reaches `μ_s - λ` for a stage index `s ≤ r`, the max-deficit value
`s * λ - max 0 (μ_s - z)` is a lower bound for the lifting function at `z`. -/
theorem flowCoverLiftingFunction_stageSupport
    {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n) (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun i : Fin C.card ↦ a (coverOrder i))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {s : ℕ} (hs : s ≤ r)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) b)
    (hstart : partialSum C a coverOrder s - flow_cover_excess a b C ≤ z) :
    (s : ℝ) * flow_cover_excess a b C -
        max 0 (partialSum C a coverOrder s - z) ≤
      flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) z := by
  let lam := flow_cover_excess a b C
  have hlam_pos : 0 < lam := by
    simpa [lam] using flow_cover_excess_pos a b C hC
  have hprofile :=
    flowCoverLiftingFunction_stageProfile
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hz
  rcases hprofile with hfinal | ⟨q, hq, hq_lower, hq_upper, hq_value⟩
  · by_cases hsr : s = r
    · subst s
      by_cases hz_mu : z ≤ partialSum C a coverOrder r
      · have hdeficit_nonneg : 0 ≤ partialSum C a coverOrder r - z := by
          linarith
        rw [max_eq_right hdeficit_nonneg, hfinal.2]
        linarith
      · have hdeficit_nonpos : partialSum C a coverOrder r - z ≤ 0 := by
          linarith
        rw [max_eq_left hdeficit_nonpos, hfinal.2]
        linarith
    · have hs_lt : s < r := lt_of_le_of_ne hs hsr
      have hs_cast : (s : ℝ) ≤ (r : ℝ) - 1 := by
        have hs_succ : s + 1 ≤ r := Nat.succ_le_iff.mpr hs_lt
        have hs_succ_cast : (s : ℝ) + 1 ≤ (r : ℝ) := by
          exact_mod_cast hs_succ
        linarith
      have hsupport_le :
          (s : ℝ) * lam - max 0 (partialSum C a coverOrder s - z) ≤
            (s : ℝ) * lam := by
        linarith [le_max_left (0 : ℝ) (partialSum C a coverOrder s - z)]
      have hfinal_ge :
          ((r : ℝ) - 1) * lam ≤
            flow_cover_lifting_function b lam (a ∘ coverOrder) z := by
        rw [hfinal.2]
        linarith [hfinal.1]
      dsimp [lam] at hsupport_le hfinal_ge ⊢
      nlinarith
  · have hs_le_q : s ≤ q := by
      by_contra hnot
      have hq_s : q + 1 ≤ s := by
        omega
      have hs_card : s ≤ C.card := le_trans hs hr.2.1
      have hpartial :
          partialSum C a coverOrder (q + 1) ≤ partialSum C a coverOrder s :=
        partialSum_mono_of_nonneg
          (a := a) (C := C) (coverOrder := coverOrder) ha_nonneg hq_s hs_card
      linarith
    rcases Nat.eq_or_lt_of_le hs_le_q with rfl | hs_lt
    · -- At the active stage, the support line is the exact profile formula.
      simpa [lam] using le_of_eq hq_value.symm
    · have hs_cast : (s : ℝ) ≤ (q : ℝ) - 1 := by
        have hs_succ : s + 1 ≤ q := Nat.succ_le_iff.mpr hs_lt
        have hs_succ_cast : (s : ℝ) + 1 ≤ (q : ℝ) := by
          exact_mod_cast hs_succ
        linarith
      have hdeficit_le : max 0 (partialSum C a coverOrder q - z) ≤ lam := by
        have hraw_le : partialSum C a coverOrder q - z ≤ lam := by
          linarith [hq_lower]
        exact max_le_iff.mpr ⟨hlam_pos.le, hraw_le⟩
      have hsupport_le :
          (s : ℝ) * lam - max 0 (partialSum C a coverOrder s - z) ≤
            (s : ℝ) * lam := by
        linarith [le_max_left (0 : ℝ) (partialSum C a coverOrder s - z)]
      have hactive_ge :
          ((q : ℝ) - 1) * lam ≤
            flow_cover_lifting_function b lam (a ∘ coverOrder) z := by
        rw [hq_value]
        linarith
      dsimp [lam] at hsupport_le hactive_ge ⊢
      nlinarith

/-- For nonnegative capacities and a flow cover enumerated in antitone order, the
flow-cover lifting function of the enumerated coefficients at the cover excess is
superadditive on `[0, b]`. -/
theorem flowCoverLiftingFunction_superadditive_of_ordered
    {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun i : Fin C.card ↦ a (coverOrder i)) :
    is_superadditive_on_Icc
      (flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder)) b := by
  let lam := flow_cover_excess a b C
  have hlam_pos : 0 < lam := by
    simpa [lam] using flow_cover_excess_pos a b C hC
  have hordered_sum : ∑ i : Fin C.card, a (coverOrder i) = ∑ j ∈ C, a j := by
    have hprefix :
        partialSum C a coverOrder C.card = ∑ i : Fin C.card, a (coverOrder i) := by
      simpa using
        (prefixPenaltySum_eq
          (a := a) (C := C) (coverOrder := coverOrder) (lam := (0 : ℝ))
          (k := C.card) le_rfl).symm
    calc
      ∑ i : Fin C.card, a (coverOrder i) = partialSum C a coverOrder C.card := hprefix.symm
      _ = ∑ j ∈ C, a j := partialSum_card_eq_cover_sum a C coverOrder hcoverOrder
  have hcover_sum : b < ∑ i : Fin C.card, (a ∘ coverOrder) i := by
    simpa [Function.comp_def, hordered_sum] using IsFlowCover.sum_gt_budget hC
  by_cases hlarge : ∃ i : Fin C.card, lam < a (coverOrder i)
  · obtain ⟨r, hr⟩ :=
      existsCutIndex_of_exists_gt a C coverOrder lam hordered hlarge
    have hrSource :
        isCutIndex a C coverOrder (flow_cover_excess a b C) r := by
      simpa [lam] using hr
    intro u v hu hv huv
    have hprofile_u :=
      flowCoverLiftingFunction_stageProfile
        a b C coverOrder r ha_nonneg hC hcoverOrder hordered hrSource hu
    have hprofile_v :=
      flowCoverLiftingFunction_stageProfile
        a b C coverOrder r ha_nonneg hC hcoverOrder hordered hrSource hv
    rcases hprofile_u with hfinal_u | ⟨h, hh, hu_lower, hu_upper, hfu⟩
    · have hsum_final : partialSum C a coverOrder r - lam ≤ u + v := by
        linarith [hfinal_u.1, hv.1]
      have hsum_final_source :
          partialSum C a coverOrder r - flow_cover_excess a b C ≤ u + v := by
        simpa [lam] using hsum_final
      have hsum_piece :
          u + v ∈ Set.Icc
            (partialSum C a coverOrder r - flow_cover_excess a b C) b :=
        ⟨hsum_final_source, huv.2⟩
      have hsum_value :=
        flow_cover_lifting_function_eq_affine_on_final_interval
          (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r) (z := u + v)
          ha_nonneg hC hcoverOrder hordered hrSource huv hsum_piece
      have hfv_le :
          flow_cover_lifting_function b lam (a ∘ coverOrder) v ≤ v :=
        flowCoverLiftingFunction_le_self b lam (a ∘ coverOrder)
          (fun i ↦ ha_nonneg (coverOrder i)) hcover_sum hv
      have hgoal :
          flow_cover_lifting_function b lam (a ∘ coverOrder) u +
              flow_cover_lifting_function b lam (a ∘ coverOrder) v ≤
            flow_cover_lifting_function b lam (a ∘ coverOrder) (u + v) := by
        rw [hfinal_u.2, hsum_value]
        linarith
      simpa [lam] using hgoal
    · rcases hprofile_v with hfinal_v | ⟨k, hk, hv_lower, hv_upper, hfv⟩
      · have hsum_final : partialSum C a coverOrder r - lam ≤ u + v := by
          linarith [hfinal_v.1, hu.1]
        have hsum_final_source :
            partialSum C a coverOrder r - flow_cover_excess a b C ≤ u + v := by
          simpa [lam] using hsum_final
        have hsum_piece :
            u + v ∈ Set.Icc
              (partialSum C a coverOrder r - flow_cover_excess a b C) b :=
          ⟨hsum_final_source, huv.2⟩
        have hsum_value :=
          flow_cover_lifting_function_eq_affine_on_final_interval
            (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r) (z := u + v)
            ha_nonneg hC hcoverOrder hordered hrSource huv hsum_piece
        have hfu_le :
            flow_cover_lifting_function b lam (a ∘ coverOrder) u ≤ u :=
          flowCoverLiftingFunction_le_self b lam (a ∘ coverOrder)
            (fun i ↦ ha_nonneg (coverOrder i)) hcover_sum hu
        have hgoal :
            flow_cover_lifting_function b lam (a ∘ coverOrder) u +
                flow_cover_lifting_function b lam (a ∘ coverOrder) v ≤
              flow_cover_lifting_function b lam (a ∘ coverOrder) (u + v) := by
          rw [hfinal_v.2, hsum_value]
          linarith
        simpa [lam] using hgoal
      · by_cases hh_zero : h = 0
        · subst h
          have hfu_zero : flow_cover_lifting_function b lam (a ∘ coverOrder) u = 0 := by
            have hdeficit : max 0 (partialSum C a coverOrder 0 - u) = 0 := by
              simp [partialSum, hu.1]
            simpa [lam, hdeficit] using hfu
          have hv_le_sum : v ≤ u + v := by
            linarith [hu.1]
          have hmono :
              flow_cover_lifting_function b lam (a ∘ coverOrder) v ≤
                flow_cover_lifting_function b lam (a ∘ coverOrder) (u + v) :=
            flowCoverLiftingFunction_mono b lam (a ∘ coverOrder)
              (fun i ↦ ha_nonneg (coverOrder i)) hv_le_sum huv.2
          simpa [lam, hfu_zero] using hmono
        · by_cases hk_zero : k = 0
          · subst k
            have hfv_zero : flow_cover_lifting_function b lam (a ∘ coverOrder) v = 0 := by
              have hdeficit : max 0 (partialSum C a coverOrder 0 - v) = 0 := by
                simp [partialSum, hv.1]
              simpa [lam, hdeficit] using hfv
            have hu_le_sum : u ≤ u + v := by
              linarith [hv.1]
            have hmono :
                flow_cover_lifting_function b lam (a ∘ coverOrder) u ≤
                  flow_cover_lifting_function b lam (a ∘ coverOrder) (u + v) :=
              flowCoverLiftingFunction_mono b lam (a ∘ coverOrder)
                (fun i ↦ ha_nonneg (coverOrder i)) hu_le_sum huv.2
            simpa [lam, hfv_zero] using hmono
          · have hh_pos : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh_zero
            have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_zero
            let A := max 0 (partialSum C a coverOrder h - u)
            let B := max 0 (partialSum C a coverOrder k - v)
            have hA_nonneg : 0 ≤ A := le_max_left _ _
            have hB_nonneg : 0 ≤ B := le_max_left _ _
            have hu_mu : partialSum C a coverOrder h ≤ u + A := by
              dsimp [A]
              linarith [le_max_right (0 : ℝ) (partialSum C a coverOrder h - u)]
            have hv_mu : partialSum C a coverOrder k ≤ v + B := by
              dsimp [B]
              linarith [le_max_right (0 : ℝ) (partialSum C a coverOrder k - v)]
            have hsum_value :
                flow_cover_lifting_function b lam (a ∘ coverOrder) u +
                    flow_cover_lifting_function b lam (a ∘ coverOrder) v =
                  (h + k : ℕ) * lam - (A + B) := by
              dsimp [A, B]
              rw [hfu, hfv]
              push_cast
              ring
            have hD :=
              adjustedPartialSum_min_add_le
                a b C coverOrder r hordered hrSource hh.le hk.le
            by_cases hsum_le : h + k ≤ r
            · have hmin : min r (h + k) = h + k := Nat.min_eq_right hsum_le
              rw [hmin] at hD
              push_cast at hD
              have hpartial :
                  partialSum C a coverOrder (h + k) ≤
                    partialSum C a coverOrder h + partialSum C a coverOrder k := by
                linarith
              by_cases hAB : A + B < lam
              · have hraw :
                    partialSum C a coverOrder (h + k) - (u + v) ≤ A + B := by
                  linarith [hu_mu, hv_mu, hpartial]
                have hstart :
                    partialSum C a coverOrder (h + k) - lam ≤ u + v := by
                  linarith
                have hstartSource :
                    partialSum C a coverOrder (h + k) - flow_cover_excess a b C ≤
                      u + v := by
                  simpa [lam] using hstart
                have hmax :
                    max 0 (partialSum C a coverOrder (h + k) - (u + v)) ≤ A + B :=
                  max_le_iff.mpr ⟨add_nonneg hA_nonneg hB_nonneg, hraw⟩
                have hsupport :=
                  flowCoverLiftingFunction_stageSupport
                    a b C coverOrder r ha_nonneg hC hcoverOrder hordered
                    hrSource hsum_le huv hstartSource
                rw [hsum_value]
                have hgoal :
                    (h + k : ℕ) * lam - (A + B) ≤
                      flow_cover_lifting_function b lam (a ∘ coverOrder) (u + v) := by
                  push_cast
                  linarith
                simpa [lam] using hgoal
              · have hAB_ge : lam ≤ A + B := le_of_not_gt hAB
                let s := h + k - 1
                have hs_lt : s < r := by
                  dsimp [s]
                  omega
                have hs_succ : s + 1 = h + k := by
                  dsimp [s]
                  omega
                have hweight_pos : lam < weight C a coverOrder (s + 1) := by
                  simpa [lam] using
                    coverWeight_gt_excess_before_cutIndex
                      (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r)
                      hordered hrSource hs_lt
                have hprev :
                    partialSum C a coverOrder s + lam ≤
                      partialSum C a coverOrder h + partialSum C a coverOrder k := by
                  rw [← hs_succ, partialSum_succ] at hpartial
                  linarith
                have hstart : partialSum C a coverOrder s - lam ≤ u + v := by
                  have hu_start : partialSum C a coverOrder h - lam ≤ u := by
                    simpa [lam] using hu_lower
                  have hv_start : partialSum C a coverOrder k - lam ≤ v := by
                    simpa [lam] using hv_lower
                  linarith
                have hstartSource :
                    partialSum C a coverOrder s - flow_cover_excess a b C ≤ u + v := by
                  simpa [lam] using hstart
                have hraw :
                    partialSum C a coverOrder s - (u + v) ≤ A + B - lam := by
                  linarith [hu_mu, hv_mu, hprev]
                have hmax :
                    max 0 (partialSum C a coverOrder s - (u + v)) ≤ A + B - lam := by
                  have hright_nonneg : 0 ≤ A + B - lam := by
                    linarith
                  exact max_le_iff.mpr ⟨hright_nonneg, hraw⟩
                have hs_le : s ≤ r := hs_lt.le
                have hsupport :=
                  flowCoverLiftingFunction_stageSupport
                    a b C coverOrder r ha_nonneg hC hcoverOrder hordered
                    hrSource hs_le huv hstartSource
                have hs_cast : (s : ℝ) = ((h + k : ℕ) : ℝ) - 1 := by
                  have hsum_pos : 1 ≤ h + k := by
                    omega
                  dsimp [s]
                  rw [Nat.cast_sub hsum_pos]
                  norm_num
                rw [hsum_value]
                have hgoal :
                    (h + k : ℕ) * lam - (A + B) ≤
                      flow_cover_lifting_function b lam (a ∘ coverOrder) (u + v) := by
                  rw [hs_cast] at hsupport
                  push_cast
                  nlinarith
                simpa [lam] using hgoal
            · have hr_sum : r + 1 ≤ h + k := by
                omega
              have hmin : min r (h + k) = r := Nat.min_eq_left (Nat.le_of_not_ge hsum_le)
              rw [hmin] at hD
              have hgap_cast : (1 : ℝ) ≤ (h + k : ℕ) - (r : ℝ) := by
                have hr_cast : (r : ℝ) + 1 ≤ ((h + k : ℕ) : ℝ) := by
                  exact_mod_cast hr_sum
                linarith
              have hsum_final : partialSum C a coverOrder r - lam ≤ u + v := by
                have hu_start : partialSum C a coverOrder h - lam ≤ u := by
                  simpa [lam] using hu_lower
                have hv_start : partialSum C a coverOrder k - lam ≤ v := by
                  simpa [lam] using hv_lower
                nlinarith
              have hsum_final_source :
                  partialSum C a coverOrder r - flow_cover_excess a b C ≤ u + v := by
                simpa [lam] using hsum_final
              have hsum_piece :
                  u + v ∈ Set.Icc
                    (partialSum C a coverOrder r - flow_cover_excess a b C) b :=
                ⟨hsum_final_source, huv.2⟩
              have hsum_final_value :=
                flow_cover_lifting_function_eq_affine_on_final_interval
                  (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r) (z := u + v)
                  ha_nonneg hC hcoverOrder hordered hrSource huv hsum_piece
              rw [hsum_value]
              have hgoal :
                  (h + k : ℕ) * lam - (A + B) ≤
                    flow_cover_lifting_function b lam (a ∘ coverOrder) (u + v) := by
                rw [hsum_final_value]
                push_cast
                nlinarith [hu_mu, hv_mu]
              simpa [lam] using hgoal
  · have ha_le : ∀ i : Fin C.card, (a ∘ coverOrder) i ≤ lam := by
      intro i
      exact le_of_not_gt (not_exists.mp hlarge i)
    intro u v hu hv huv
    -- With no positive penalty coefficient, all three lifting values are their arguments.
    rw [flowCoverLiftingFunction_eq_self_of_forall_le b lam (a ∘ coverOrder)
        (fun i ↦ ha_nonneg (coverOrder i)) hcover_sum ha_le hu,
      flowCoverLiftingFunction_eq_self_of_forall_le b lam (a ∘ coverOrder)
        (fun i ↦ ha_nonneg (coverOrder i)) hcover_sum ha_le hv,
      flowCoverLiftingFunction_eq_self_of_forall_le b lam (a ∘ coverOrder)
        (fun i ↦ ha_nonneg (coverOrder i)) hcover_sum ha_le huv]

/-- For a finite tuple of nonnegative capacities whose full index set is a flow cover,
the flow-cover lifting function at the full-cover excess is superadditive on `[0, b]`.
The capacities may be in arbitrary order. -/
theorem flow_cover_lifting_function_is_superadditive_on_Icc
    {t : ℕ} (b : ℝ) (a : Fin t → ℝ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b Finset.univ) :
    is_superadditive_on_Icc
      (flow_cover_lifting_function b (flow_cover_excess a b Finset.univ) a) b := by
  classical
  -- Sort the full cover once, prove the ordered statement, and transport all three evaluations
  -- back through the same coordinate equivalence.
  obtain ⟨e, hcoverOrder, hordered⟩ := existsAntitoneFullCoverOrder a
  have horderedEmbedding : Antitone (a ∘ e.toEmbedding) := by
    rwa [Equiv.coe_toEmbedding]
  have hsuperOrdered :=
    flowCoverLiftingFunction_superadditive_of_ordered
      a b Finset.univ e.toEmbedding ha_nonneg hC hcoverOrder horderedEmbedding
  have hsuperEquiv :
      is_superadditive_on_Icc
        (flow_cover_lifting_function b (flow_cover_excess a b Finset.univ) (a ∘ e)) b := by
    simpa only [Equiv.coe_toEmbedding] using hsuperOrdered
  intro u v hu hv huv
  calc
    flow_cover_lifting_function b (flow_cover_excess a b Finset.univ) a u +
        flow_cover_lifting_function b (flow_cover_excess a b Finset.univ) a v =
      flow_cover_lifting_function b (flow_cover_excess a b Finset.univ) (a ∘ e) u +
        flow_cover_lifting_function b (flow_cover_excess a b Finset.univ) (a ∘ e) v := by
          rw [flowCoverLiftingFunction_comp_equiv e b
              (flow_cover_excess a b Finset.univ) u a,
            flowCoverLiftingFunction_comp_equiv e b
              (flow_cover_excess a b Finset.univ) v a]
    _ ≤ flow_cover_lifting_function b (flow_cover_excess a b Finset.univ) (a ∘ e) (u + v) :=
      hsuperEquiv hu hv huv
    _ = flow_cover_lifting_function b (flow_cover_excess a b Finset.univ) a (u + v) :=
      flowCoverLiftingFunction_comp_equiv e b
        (flow_cover_excess a b Finset.univ) (u + v) a

end

public section

open scoped BigOperators

namespace OrderedFlowCover

variable {n : ℕ}

/-- Summation along an enumerating order is summation over the cover. -/
theorem sum_comp_order
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (hcoverOrder : enumerates C coverOrder)
    (g : Fin n → ℝ) :
    ∑ i : Fin C.card, g (coverOrder i) = ∑ j ∈ C, g j := by
  classical
  have himage : Finset.univ.map coverOrder = C := by
    apply Finset.ext
    intro j
    constructor
    · intro hj
      rcases Finset.mem_map.mp hj with ⟨i, -, rfl⟩
      exact enumerates_mem C coverOrder hcoverOrder i
    · intro hj
      have hjSet : j ∈ (↑C : Set (Fin n)) := by simpa using hj
      rw [← hcoverOrder] at hjSet
      rcases hjSet with ⟨i, rfl⟩
      exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
  calc
    ∑ i : Fin C.card, g (coverOrder i) =
        ∑ j ∈ Finset.univ.map coverOrder, g j := by rw [Finset.sum_map]
    _ = ∑ j ∈ C, g j := by rw [himage]

/-- A valid cut index forces the cover to be nonempty. -/
theorem cutIndex_nonempty
    (a : Fin n → ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    {lam : ℝ} {r : ℕ}
    (hr : isCutIndex a C coverOrder lam r) :
    C.Nonempty := by
  -- Unpack the source cut-index bounds to see that the ordered cover has positive cardinality.
  rcases hr with ⟨hr_pos, hr_le, _, _⟩
  have hcard_pos : 0 < C.card := lt_of_lt_of_le hr_pos hr_le
  exact Finset.card_pos.mp hcard_pos

/-- A valid cut index exhibits a cover coefficient strictly above the excess parameter `λ`. -/
theorem exists_gt_of_cutIndex
    (a : Fin n → ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    {lam : ℝ} {r : ℕ}
    (hcoverOrder : enumerates C coverOrder)
    (hr : isCutIndex a C coverOrder lam r) :
    ∃ j ∈ C, lam < a j := by
  rcases hr with ⟨hr_pos, hr_le, hlt, _⟩
  have hpred_lt_r : r - 1 < r := Nat.pred_lt (Nat.ne_of_gt hr_pos)
  have hpred_lt_card : r - 1 < C.card := lt_of_lt_of_le hpred_lt_r hr_le
  have hweight :
      weight C a coverOrder r = a (coverOrder ⟨r - 1, hpred_lt_card⟩) := by
    -- Specialize `weight_succ` before rewriting the dependent index bound.
    have hweightPred := weight_succ C a coverOrder hpred_lt_card
    rw [Nat.sub_add_cancel hr_pos] at hweightPred
    exact hweightPred
  refine ⟨coverOrder ⟨r - 1, hpred_lt_card⟩, ?_, ?_⟩
  · -- The cut position lies in the enumerated cover.
    exact enumerates_mem C coverOrder hcoverOrder ⟨r - 1, hpred_lt_card⟩
  · -- The strict source inequality `λ < a_{j_r}` is exactly the required witness.
    simpa [hweight] using hlt

/-- Enumerating the cover does not change the flow-cover excess after reindexing the cover
capacities by `coverOrder`. -/
theorem excess_comp_order
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (hcoverOrder : enumerates C coverOrder) :
    flow_cover_excess (a ∘ coverOrder) b Finset.univ = flow_cover_excess a b C := by
  simp only [flow_cover_excess_eq_sum_sub, Function.comp_apply]
  rw [sum_comp_order C coverOrder hcoverOrder a]

/-- Reindexing a flow cover by an enumerating order gives a full-support flow cover. -/
theorem isFlowCover_comp_order
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder) :
    IsFlowCover (a ∘ coverOrder) b Finset.univ := by
  have hexcess := excess_comp_order a b C coverOrder hcoverOrder
  rw [flow_cover_excess_eq_sum_sub, flow_cover_excess_eq_sum_sub] at hexcess
  simp only [Function.comp_apply] at hexcess
  -- The reindexed sum is the original cover sum, so strict cover excess is preserved.
  rw [isFlowCover_iff]
  change b < ∑ j : Fin C.card, a (coverOrder j)
  linarith [IsFlowCover.sum_gt_budget hC]

/-- The excess parameter `λ` lies below the first ordered cover coefficient. -/
theorem excess_lt_first_weight
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r) :
    flow_cover_excess a b C < weight C a coverOrder 1 := by
  exact coverWeight_gt_excess_before_cutIndex
    (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r)
    hordered hr (h := 0) (Nat.lt_of_lt_of_le Nat.zero_lt_one hr.1)

/-- The excess parameter `λ` lies strictly below the full cover sum. -/
theorem excess_lt_cover_sum
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r) :
    flow_cover_excess a b C < ∑ j ∈ C, a j := by
  have hzero_lt_card : 0 < C.card := by
    rcases hr with ⟨hr_pos, hr_le, _, _⟩
    exact lt_of_lt_of_le hr_pos hr_le
  have hfirst_mem : coverOrder ⟨0, hzero_lt_card⟩ ∈ C :=
    enumerates_mem C coverOrder hcoverOrder ⟨0, hzero_lt_card⟩
  have hfirst_le_sum :
      a (coverOrder ⟨0, hzero_lt_card⟩) ≤ ∑ j ∈ C, a j := by
    -- A single nonnegative cover coefficient is bounded by the whole nonnegative cover sum.
    exact Finset.single_le_sum (fun j hj ↦ ha_nonneg j) hfirst_mem
  have hlt_first :
      flow_cover_excess a b C < weight C a coverOrder 1 :=
    excess_lt_first_weight a b C coverOrder r hordered hr
  have hfirstWeight :
      weight C a coverOrder 1 = a (coverOrder ⟨0, hzero_lt_card⟩) := by
    -- Normalize the first ordered weight before comparing it to the cover sum.
    simpa using weight_succ C a coverOrder hzero_lt_card
  rw [hfirstWeight] at hlt_first
  exact lt_of_lt_of_le hlt_first hfirst_le_sum

/-- The common lifting function takes the value `0` at the origin. -/
theorem liftingFunction_zero
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r) :
    flow_cover_lifting_function
        b
        (flow_cover_excess a b C)
        (a ∘ coverOrder)
        0 = 0 := by
  have hb_pos : 0 < b := by
    -- The cut-index coefficient bound forces the excess to stay strictly below the cover sum.
    have hlt_sum :
        flow_cover_excess a b C < ∑ j ∈ C, a j :=
      excess_lt_cover_sum a b C coverOrder r ha_nonneg hcoverOrder hordered hr
    rw [flow_cover_excess_eq_sum_sub] at hlt_sum
    linarith
  have hz : (0 : ℝ) ∈ Set.Icc (0 : ℝ) b := ⟨le_rfl, hb_pos.le⟩
  have hzero_lt_r : 0 < r := by
    rcases hr with ⟨hr_pos, _, _, _⟩
    exact Nat.succ_le_iff.mp hr_pos
  have hlt_first :
      flow_cover_excess a b C < weight C a coverOrder 1 :=
    excess_lt_first_weight a b C coverOrder r hordered hr
  have hzpiece :
      (0 : ℝ) ∈
        Set.Ico
          (partialSum C a coverOrder 0)
          (partialSum C a coverOrder (0 + 1) - flow_cover_excess a b C) := by
    constructor
    · -- The origin is the left endpoint of the first cover interval.
      simp [partialSum]
    · -- The first cover interval is nontrivial because the first ordered weight exceeds `λ`.
      have hlt_partial :
          flow_cover_excess a b C < partialSum C a coverOrder 1 := by
        simpa [partialSum_succ, partialSum] using hlt_first
      linarith
  have hzeroEval :=
    flow_cover_lifting_function_eq_constant_on_cover_intervals
      a
      b
      C
      coverOrder
      r
      0
      ha_nonneg
      hC
      hcoverOrder
      hordered
      hr
      hz
      hzero_lt_r
      hzpiece
  -- The origin belongs to the first constant piece, so the constant-piece formula gives zero.
  simpa using hzeroEval

/-- The ordered flow-cover lifting profile is nonnegative throughout its feasible residual
interval. -/
theorem liftingFunction_nonneg
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) b) :
    0 ≤
      flow_cover_lifting_function
        b
        (flow_cover_excess a b C)
        (a ∘ coverOrder)
        z := by
  have hmono :=
    flowCoverLiftingFunction_mono
      b
      (flow_cover_excess a b C)
      (a ∘ coverOrder)
      (fun i ↦ ha_nonneg (coverOrder i))
      hz.1
      hz.2
  -- Monotonicity from the normalized origin gives the desired lower bound.
  rw [liftingFunction_zero a b C coverOrder r
    ha_nonneg hC hcoverOrder hordered hr] at hmono
  exact hmono

/-- The ordered-cover lifting profile is superadditive on the feasible residual interval. -/
theorem liftingFunction_superadditive
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder) :
    SequenceIndependentLifting.is_superadditive_on_Icc
      (flow_cover_lifting_function
        b
        (flow_cover_excess a b C)
        (a ∘ coverOrder))
      b := by
  have hsuper :=
    flow_cover_lifting_function_is_superadditive_on_Icc
      b
      (a ∘ coverOrder)
      (fun i ↦ ha_nonneg (coverOrder i))
      (isFlowCover_comp_order a b C coverOrder hC hcoverOrder)
  -- Normalize the reindexed excess in the profile in the full-support superadditivity theorem.
  rw [excess_comp_order a b C coverOrder hcoverOrder] at hsuper
  exact hsuper

/-- At the cover breakpoint `μ_h`, the common lifting function takes the value `h λ`. -/
theorem liftingFunction_at_prefix
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {h : ℕ} (hh : h < r)
    (hz : partialSum C a coverOrder h ∈ Set.Icc (0 : ℝ) b) :
    flow_cover_lifting_function
        b
        (flow_cover_excess a b C)
        (a ∘ coverOrder)
        (partialSum C a coverOrder h) =
      (h : ℝ) * flow_cover_excess a b C := by
  have hlt_weight :
      flow_cover_excess a b C < weight C a coverOrder (h + 1) :=
    coverWeight_gt_excess_before_cutIndex
      (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r) hordered hr hh
  have hzpiece :
      partialSum C a coverOrder h ∈
        Set.Ico
          (partialSum C a coverOrder h)
          (partialSum C a coverOrder (h + 1) - flow_cover_excess a b C) := by
    constructor
    · -- The breakpoint is the left endpoint of the next constant interval.
      exact le_rfl
    · -- The next ordered cover weight still exceeds `λ`, so the interval is nontrivial.
      rw [partialSum_succ]
      linarith
  -- Apply the constant-piece formula exactly at the left endpoint `μ_h`.
  simpa using
    flow_cover_lifting_function_eq_constant_on_cover_intervals
      a
      b
      C
      coverOrder
      r
      (partialSum C a coverOrder h)
      ha_nonneg
      hC
      hcoverOrder
      hordered
      hr
      hz
      hh
      hzpiece

/-- At the left endpoint `μ_h - λ` of a gap interval, the common lifting function takes the value
`(h - 1) λ`. -/
private theorem liftingFunction_at_gap_left'
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hlam_pos : 0 < flow_cover_excess a b C)
    {h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : h < r)
    (hz : partialSum C a coverOrder h - flow_cover_excess a b C ∈ Set.Icc (0 : ℝ) b) :
    flow_cover_lifting_function
        b
        (flow_cover_excess a b C)
        (a ∘ coverOrder)
        (partialSum C a coverOrder h - flow_cover_excess a b C) =
      ((h : ℝ) - 1) * flow_cover_excess a b C := by
  have hzpiece :
      partialSum C a coverOrder h - flow_cover_excess a b C ∈
        Set.Ico
          (partialSum C a coverOrder h - flow_cover_excess a b C)
          (partialSum C a coverOrder h) := by
    constructor
    · -- The left breakpoint belongs to the corresponding gap interval.
      exact le_rfl
    · -- Positive excess makes the gap interval nontrivial.
      linarith
  have hEval :=
    flow_cover_lifting_function_eq_affine_on_gap_intervals
      a
      b
      C
      coverOrder
      r
      (partialSum C a coverOrder h - flow_cover_excess a b C)
      ha_nonneg
      hC
      hcoverOrder
      hordered
      hr
      hz
      hh₁
      hh₂
      hzpiece
  -- Evaluate the affine formula at the left endpoint of the gap.
  calc
    flow_cover_lifting_function
        b
        (flow_cover_excess a b C)
        (a ∘ coverOrder)
        (partialSum C a coverOrder h - flow_cover_excess a b C)
      = (partialSum C a coverOrder h - flow_cover_excess a b C) -
          partialSum C a coverOrder h +
          (h : ℝ) * flow_cover_excess a b C := by
            exact hEval
    _ = ((h : ℝ) - 1) * flow_cover_excess a b C := by
          ring

/-- At the final breakpoint `μ_r - λ`, the common lifting function takes the value `(r - 1) λ`. -/
private theorem liftingFunction_at_final_left
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hz : partialSum C a coverOrder r - flow_cover_excess a b C ∈ Set.Icc (0 : ℝ) b) :
    flow_cover_lifting_function
        b
        (flow_cover_excess a b C)
        (a ∘ coverOrder)
        (partialSum C a coverOrder r - flow_cover_excess a b C) =
      ((r : ℝ) - 1) * flow_cover_excess a b C := by
  have hzpiece :
      partialSum C a coverOrder r - flow_cover_excess a b C ∈
        Set.Icc
          (partialSum C a coverOrder r - flow_cover_excess a b C)
          b := by
    -- The final breakpoint is the left endpoint of the terminal affine interval.
    exact ⟨le_rfl, hz.2⟩
  have hEval :=
    flow_cover_lifting_function_eq_affine_on_final_interval
      a
      b
      C
      coverOrder
      r
      (partialSum C a coverOrder r - flow_cover_excess a b C)
      ha_nonneg
      hC
      hcoverOrder
      hordered
      hr
      hz
      hzpiece
  -- Evaluate the final affine formula at its left endpoint.
  calc
    flow_cover_lifting_function
        b
        (flow_cover_excess a b C)
        (a ∘ coverOrder)
        (partialSum C a coverOrder r - flow_cover_excess a b C)
      = (partialSum C a coverOrder r - flow_cover_excess a b C) -
          partialSum C a coverOrder r +
          (r : ℝ) * flow_cover_excess a b C := by
            exact hEval
    _ = ((r : ℝ) - 1) * flow_cover_excess a b C := by
          ring

/-- Every feasible residual lies in a pre-cut affine gap, the following constant interval, or the
final affine interval. -/
theorem profile_interval_cases
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) b) :
    z ∈ Set.Icc
        (partialSum C a coverOrder r - flow_cover_excess a b C)
        b ∨
      ∃ h, h < r ∧
        (z ∈ Set.Ico
            (partialSum C a coverOrder h - flow_cover_excess a b C)
            (partialSum C a coverOrder h) ∨
          z ∈ Set.Ico
            (partialSum C a coverOrder h)
            (partialSum C a coverOrder (h + 1) - flow_cover_excess a b C)) := by
  have hprofile :=
    flowCoverLiftingFunction_stageProfile
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hz
  rcases hprofile with hfinal | ⟨h, hh, hlower, hupper, -⟩
  · -- The terminal profile branch already records both endpoints of the final interval.
    exact Or.inl ⟨hfinal.1, hz.2⟩
  · refine Or.inr ⟨h, hh, ?_⟩
    by_cases hz_mu : z < partialSum C a coverOrder h
    · -- Before `μ h` the point lies in the affine gap.
      exact Or.inl ⟨hlower, hz_mu⟩
    · -- At or after `μ h` it lies in the following constant interval.
      exact Or.inr ⟨le_of_not_gt hz_mu, hupper⟩

/-- The cover part of every feasible single-node point is a feasible value in the residual lifting
optimization problem. -/
theorem coverValue_mem_objectiveValues
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (hcoverOrder : enumerates C coverOrder)
    {p : (Fin n → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ single_node_flow_set a b) :
    flow_cover_value a b C p ∈
      flow_cover_lifting_objective_values
        b
        (flow_cover_excess a b C)
        (a ∘ coverOrder)
        ((Finset.univ \ C).sum p.2) := by
  classical
  rcases (mem_single_node_flow_set_iff a b p).mp hp with
    ⟨hx_binary, hy_nonneg, hy_sum, hy_capacity⟩
  let x : Fin C.card → Bool := fun i ↦ decide (p.1 (coverOrder i) = 1)
  let y : Fin C.card → ℝ := fun i ↦ p.2 (coverOrder i)
  have hx_real (i : Fin C.card) :
      (if x i then (1 : ℝ) else 0) = p.1 (coverOrder i) := by
    rcases hx_binary (coverOrder i) with hzero | hone
    · simp [x, hzero]
    · simp [x, hone]
  have hcover_sum :
      ∑ i : Fin C.card, y i = ∑ j ∈ C, p.2 j := by
    simpa [y] using sum_comp_order C coverOrder hcoverOrder p.2
  have hsum_split :
      (Finset.univ \ C).sum p.2 + C.sum p.2 = Finset.univ.sum p.2 := by
    exact Finset.sum_sdiff (Finset.subset_univ C) (f := p.2)
  refine (mem_flow_cover_lifting_objective_values_iff
    b (flow_cover_excess a b C) (a ∘ coverOrder)
    ((Finset.univ \ C).sum p.2) (flow_cover_value a b C p)).2 ?_
  refine ⟨x, y, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hy_nonneg (coverOrder i)
  · rw [hcover_sum]
    have hall_sum : Finset.univ.sum p.2 = ∑ j : Fin n, p.2 j := by rfl
    rw [hall_sum] at hsum_split
    linarith
  · intro i
    rw [hx_real]
    exact hy_capacity (coverOrder i)
  · rw [flow_cover_value_eq, ← hcover_sum]
    rw [Finset.sum_add_distrib]
    apply congrArg₂ (· + ·)
    · rfl
    · rw [← sum_comp_order C coverOrder hcoverOrder]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hx_real]
      rfl

/-- Every feasible residual has an ordered-cover optimizer attaining the complementary value of
the lifting profile. -/
theorem complement_mem_objectiveValues
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) b) :
    b - flow_cover_lifting_function
          b (flow_cover_excess a b C) (a ∘ coverOrder) z ∈
      flow_cover_lifting_objective_values
        b (flow_cover_excess a b C) (a ∘ coverOrder) z := by
  have hdemand_nonneg : 0 ≤ b - z := by
    linarith [hz.2]
  rcases profile_interval_cases
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hz with
    hfinal | ⟨h, hh, hgap | hconstant⟩
  · have hvalue :=
      flow_cover_lifting_function_eq_affine_on_final_interval
        a b C coverOrder r z ha_nonneg hC hcoverOrder hordered hr hz hfinal
    have hcard :
        partialSum C a coverOrder C.card = b + flow_cover_excess a b C := by
      simpa using
        partialSum_card_eq_rhs_add_excess
          (a := a) (b := b) (C := C) (coverOrder := coverOrder) hcoverOrder
    have htail :
        b - z ≤ partialSum C a coverOrder C.card - partialSum C a coverOrder r := by
      rw [hcard]
      linarith [hfinal.1]
    have hobjective :=
      thresholdSelector_objective_eq
        (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r) (z := z)
        hordered hr le_rfl
    rw [min_eq_left htail] at hobjective
    have hmem :=
      selectorObjective_mem
        (lam := flow_cover_excess a b C)
        (fun i ↦ ha_nonneg (coverOrder i)) hdemand_nonneg
        (thresholdSelector (t := C.card) r)
    -- The terminal optimizer and the terminal profile formula are complementary around `b`.
    change
      selectorObjective b (flow_cover_excess a b C) (a ∘ coverOrder) z
          (thresholdSelector r) ∈
        flow_cover_lifting_objective_values
          b (flow_cover_excess a b C) (a ∘ coverOrder) z at hmem
    rw [hobjective] at hmem
    convert hmem using 1
    rw [hvalue]
    ring
  · have hh_pos : 1 ≤ h := by
      by_contra hnot
      have hzero : h = 0 := by omega
      subst h
      simp [partialSum] at hgap
      linarith [hz.1]
    have hvalue :=
      flow_cover_lifting_function_eq_affine_on_gap_intervals
        a b C coverOrder r z ha_nonneg hC hcoverOrder hordered hr hz
        hh_pos hh hgap
    have hobjective :=
      gapInterval_thresholdSelector_objective_eq
        (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r) (z := z)
        hcoverOrder hordered hr hh hgap
    have hmem :=
      selectorObjective_mem
        (lam := flow_cover_excess a b C)
        (fun i ↦ ha_nonneg (coverOrder i)) hdemand_nonneg
        (thresholdSelector (t := C.card) h)
    -- The gap optimizer realizes `b` minus the affine-piece value.
    change
      selectorObjective b (flow_cover_excess a b C) (a ∘ coverOrder) z
          (thresholdSelector h) ∈
        flow_cover_lifting_objective_values
          b (flow_cover_excess a b C) (a ∘ coverOrder) z at hmem
    rw [hobjective] at hmem
    convert hmem using 1
    rw [hvalue]
    ring
  · have hvalue :=
      flow_cover_lifting_function_eq_constant_on_cover_intervals
        a b C coverOrder r z ha_nonneg hC hcoverOrder hordered hr hz hh hconstant
    have hobjective :=
      constantInterval_thresholdSelector_objective_eq
        (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r) (z := z)
        hcoverOrder hordered hr hh hconstant
    have hmem :=
      selectorObjective_mem
        (lam := flow_cover_excess a b C)
        (fun i ↦ ha_nonneg (coverOrder i)) hdemand_nonneg
        (thresholdSelector (t := C.card) (h + 1))
    -- The constant-piece optimizer realizes `b` minus the plateau value.
    change
      selectorObjective b (flow_cover_excess a b C) (a ∘ coverOrder) z
          (thresholdSelector (h + 1)) ∈
        flow_cover_lifting_objective_values
          b (flow_cover_excess a b C) (a ∘ coverOrder) z at hmem
    rw [hobjective] at hmem
    simpa [hvalue] using hmem

/-- An attained ordered-cover objective extends by one outside flow coordinate to a feasible
single-node point. -/
theorem exists_extension_of_objective
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (hcoverOrder : enumerates C coverOrder)
    (hCnonempty : C.Nonempty)
    (i : Fin n)
    (hiC : i ∉ C)
    {z v : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) (min (a i) b))
    (hv : v ∈
      flow_cover_lifting_objective_values
        b (flow_cover_excess a b C) (a ∘ coverOrder) z) :
    ∃ p : (Fin n → ℝ) × (Fin n → ℝ),
      p ∈ single_node_flow_set a b ∧
        p.1 i = 1 ∧
          p.2 i = z ∧
            flow_cover_value a b C p = v ∧
              ∀ j, j ∉ C → j ≠ i → p.1 j = 0 ∧ p.2 j = 0 := by
  classical
  rcases (mem_flow_cover_lifting_objective_values_iff
    b (flow_cover_excess a b C) (a ∘ coverOrder) z v).mp hv with
    ⟨xCover, yCover, hy_nonneg, hy_sum, hy_capacity, hv_eq⟩
  have hIndexNonempty : Nonempty (Fin C.card) :=
    Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hCnonempty)
  let coverIndex : Fin n → Fin C.card := @Function.invFun _ _ hIndexNonempty coverOrder
  let x : Fin n → ℝ := fun j ↦
    if hj : j ∈ C then
      if xCover (coverIndex j) then 1 else 0
    else if j = i then 1 else 0
  let y : Fin n → ℝ := fun j ↦
    if hj : j ∈ C then yCover (coverIndex j)
    else if j = i then z else 0
  let p : (Fin n → ℝ) × (Fin n → ℝ) := (x, y)
  have hinv (k : Fin C.card) : coverIndex (coverOrder k) = k :=
    @Function.leftInverse_invFun _ _ hIndexNonempty coverOrder coverOrder.injective k
  have hcoverY : C.sum y = ∑ k : Fin C.card, yCover k := by
    rw [← sum_comp_order C coverOrder hcoverOrder y]
    apply Finset.sum_congr rfl
    intro k hk
    simp [y, enumerates_mem C coverOrder hcoverOrder k, hinv]
  have houtsideY : (Finset.univ \ C).sum y = z := by
    have hiOutside : i ∈ Finset.univ \ C := by simp [hiC]
    rw [Finset.sum_eq_single_of_mem i hiOutside]
    · simp [hiC]
    · intro j hj hji
      have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
      simp only [dite_eq_right hjC, ite_eq_right hji]
  have htotalY : (∑ j : Fin n, y j) = C.sum y + (Finset.univ \ C).sum y := by
    have hsplit := Finset.sum_sdiff (Finset.subset_univ C) (f := y)
    linarith
  have hpenalty :
      C.sum (fun j ↦
          max (a j - flow_cover_excess a b C) 0 * (1 - x j)) =
        ∑ k : Fin C.card,
          max (a (coverOrder k) - flow_cover_excess a b C) 0 *
            (1 - if xCover k then (1 : ℝ) else 0) := by
    rw [← sum_comp_order C coverOrder hcoverOrder]
    apply Finset.sum_congr rfl
    intro k hk
    simp [x, enumerates_mem C coverOrder hcoverOrder k, hinv]
  have hp_mem : p ∈ single_node_flow_set a b := by
    rw [mem_single_node_flow_set_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hjC : j ∈ C
      · cases hxc : xCover (coverIndex j)
        · left
          simp [p, x, hjC, hxc]
        · right
          simp [p, x, hjC, hxc]
      · by_cases hji : j = i
        · subst j
          right
          simp [p, x, hiC]
        · left
          simp [p, x, hjC, hji]
    · intro j
      by_cases hjC : j ∈ C
      · have hjRange : j ∈ Set.range coverOrder := by
          rw [hcoverOrder]
          exact hjC
        rcases hjRange with ⟨k, rfl⟩
        simpa [p, y, enumerates_mem C coverOrder hcoverOrder k, hinv] using hy_nonneg k
      · by_cases hji : j = i
        · subst j
          simpa [p, y, hiC] using hz.1
        · simp [p, y, hjC, hji]
    · change ∑ j : Fin n, y j ≤ b
      rw [htotalY, hcoverY, houtsideY]
      linarith
    · intro j
      by_cases hjC : j ∈ C
      · have hjRange : j ∈ Set.range coverOrder := by
          rw [hcoverOrder]
          exact hjC
        rcases hjRange with ⟨k, rfl⟩
        simpa [p, x, y, enumerates_mem C coverOrder hcoverOrder k, hinv,
          Function.comp_apply] using hy_capacity k
      · by_cases hji : j = i
        · subst j
          simpa [p, x, y, hiC] using hz.2.trans (min_le_left _ _)
        · simp [p, x, y, hjC, hji]
  refine ⟨p, hp_mem, ?_, ?_, ?_, ?_⟩
  · simp [p, x, hiC]
  · simp [p, y, hiC]
  · rw [flow_cover_value_eq]
    change C.sum y +
        C.sum (fun j ↦ max (a j - flow_cover_excess a b C) 0 * (1 - x j)) = v
    rw [hcoverY, hpenalty, ← Finset.sum_add_distrib]
    exact hv_eq.symm
  · intro j hjC hji
    simp [p, x, y, hjC, hji]

/-- Ordered cover weights are antitone at positive positions. -/
lemma weight_antitone_between
    (a : Fin n → ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    {h k : ℕ} (hh_pos : 1 ≤ h) (hhk : h ≤ k) (hk_card : k ≤ C.card) :
    weight C a coverOrder k ≤ weight C a coverOrder h := by
  have hh_pred : h - 1 < C.card := by omega
  have hk_pred : k - 1 < C.card := by omega
  have hindices :
      (⟨h - 1, hh_pred⟩ : Fin C.card) ≤ ⟨k - 1, hk_pred⟩ := by
    exact_mod_cast Nat.sub_le_sub_right hhk 1
  have hmono := hordered hindices
  have hh_succ : h - 1 + 1 = h := Nat.sub_add_cancel hh_pos
  have hk_succ : k - 1 + 1 = k := Nat.sub_add_cancel (hh_pos.trans hhk)
  rw [← hh_succ, ← hk_succ]
  simpa only [weight_succ C a coverOrder hh_pred,
    weight_succ C a coverOrder hk_pred] using hmono

/-- An ordered prefix difference dominates its length times the last weight. -/
lemma mul_weight_le_prefix_sub
    (a : Fin n → ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    {k h : ℕ} (hk_pos : 1 ≤ k) (hkh : k ≤ h) (hh_card : h ≤ C.card) :
    ((h - k : ℕ) : ℝ) * weight C a coverOrder h ≤
      partialSum C a coverOrder h - partialSum C a coverOrder k := by
  induction h, hkh using Nat.le_induction with
  | base => simp
  | @succ h hkh ih =>
      have hh_pos : 1 ≤ h := hk_pos.trans hkh
      have hh_card' : h ≤ C.card := by omega
      have hsucc_card : h + 1 ≤ C.card := hh_card
      have hweight_le :
          weight C a coverOrder (h + 1) ≤ weight C a coverOrder h :=
        weight_antitone_between a C coverOrder hordered hh_pos
          (Nat.le_succ h) hsucc_card
      have hcast : (((h + 1 - k : ℕ) : ℝ)) = (h - k : ℕ) + 1 := by
        norm_cast
        omega
      rw [partialSum_succ, hcast]
      have hcount_nonneg : 0 ≤ ((h - k : ℕ) : ℝ) := Nat.cast_nonneg _
      have ih' := ih hh_card'
      nlinarith

/-- An ordered suffix difference is bounded by its length times the first weight. -/
lemma prefix_sub_le_mul_weight
    (a : Fin n → ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    {h k : ℕ} (hh_pos : 1 ≤ h) (hhk : h ≤ k) (hk_card : k ≤ C.card) :
    partialSum C a coverOrder k - partialSum C a coverOrder h ≤
      ((k - h : ℕ) : ℝ) * weight C a coverOrder h := by
  induction k, hhk using Nat.le_induction with
  | base => simp
  | @succ k hhk ih =>
      have hk_pos : 1 ≤ k := hh_pos.trans hhk
      have hk_card' : k ≤ C.card := by omega
      have hsucc_card : k + 1 ≤ C.card := hk_card
      have hweight_le :
          weight C a coverOrder (k + 1) ≤ weight C a coverOrder h :=
        weight_antitone_between a C coverOrder hordered hh_pos
          (hhk.trans (Nat.le_succ k)) hsucc_card
      have hcast : (((k + 1 - h : ℕ) : ℝ)) = (k - h : ℕ) + 1 := by
        norm_cast
        omega
      rw [partialSum_succ, hcast]
      have ih' := ih hk_card'
      nlinarith

/-- The adjusted prefix values `μ_h - h λ` are monotone through the cut index. -/
lemma adjustedPrefix_mono_through_cut
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {k h : ℕ} (hkh : k ≤ h) (hh : h ≤ r) :
    partialSum C a coverOrder k - (k : ℝ) * flow_cover_excess a b C ≤
      partialSum C a coverOrder h - (h : ℝ) * flow_cover_excess a b C := by
  induction h, hkh using Nat.le_induction with
  | base => exact le_rfl
  | @succ h hkh ih =>
      have hh_cut : h < r := by omega
      have hweight_gt :
          flow_cover_excess a b C < weight C a coverOrder (h + 1) :=
        coverWeight_gt_excess_before_cutIndex
          (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r)
          hordered hr hh_cut
      have ih' := ih (Nat.le_of_succ_le hh)
      rw [partialSum_succ]
      push_cast
      nlinarith

/-- Every positive gap-left breakpoint through the cut index lies in the feasible interval. -/
lemma gapLeft_mem_Icc
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {h : ℕ} (hh_pos : 1 ≤ h) (hh_cut : h ≤ r) :
    partialSum C a coverOrder h - flow_cover_excess a b C ∈ Set.Icc (0 : ℝ) b := by
  have hfirst_lt :
      flow_cover_excess a b C < weight C a coverOrder 1 :=
    excess_lt_first_weight a b C coverOrder r hordered hr
  have hfirst_sum :
      partialSum C a coverOrder 1 = weight C a coverOrder 1 := by
    simp [partialSum]
  have hprefix_lower :
      partialSum C a coverOrder 1 ≤ partialSum C a coverOrder h :=
    partialSum_mono_of_nonneg
      (a := a) (C := C) (coverOrder := coverOrder)
      ha_nonneg hh_pos (hh_cut.trans hr.2.1)
  have hfull :
      partialSum C a coverOrder C.card = b + flow_cover_excess a b C :=
    partialSum_card_eq_rhs_add_excess
      (a := a) (b := b) (C := C) (coverOrder := coverOrder) hcoverOrder
  have hprefix_upper :
      partialSum C a coverOrder h ≤ partialSum C a coverOrder C.card :=
    partialSum_mono_of_nonneg
      (a := a) (C := C) (coverOrder := coverOrder)
      ha_nonneg (hh_cut.trans hr.2.1) le_rfl
  rw [hfirst_sum] at hprefix_lower
  rw [hfull] at hprefix_upper
  constructor <;> linarith

/-- The lifting profile takes value `(h - 1) λ` at every positive gap-left breakpoint through the
cut index. -/
lemma liftingFunction_at_gap_left
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {h : ℕ} (hh_pos : 1 ≤ h) (hh_cut : h ≤ r) :
    flow_cover_lifting_function
        b (flow_cover_excess a b C) (a ∘ coverOrder)
        (partialSum C a coverOrder h - flow_cover_excess a b C) =
      ((h : ℝ) - 1) * flow_cover_excess a b C := by
  have hmem :=
    gapLeft_mem_Icc a b C coverOrder r ha_nonneg hcoverOrder hordered hr
      hh_pos hh_cut
  rcases Nat.lt_or_eq_of_le hh_cut with hh_lt | rfl
  · -- Before the cut, use the ordinary affine-gap breakpoint formula.
    exact liftingFunction_at_gap_left'
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
      (flow_cover_excess_pos a b C hC) hh_pos hh_lt hmem
  · -- At the cut, use the terminal affine-piece breakpoint formula.
    exact liftingFunction_at_final_left
      a b C coverOrder h ha_nonneg hC hcoverOrder hordered hr hmem

/-- The affine gap formula remains valid at the closed right endpoint. -/
lemma liftingFunction_on_closed_gap
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r h : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun j : Fin C.card ↦ a (coverOrder j))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hh_pos : 1 ≤ h) (hh : h < r)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) b)
    (hz_gap : z ∈ Set.Icc
      (partialSum C a coverOrder h - flow_cover_excess a b C)
      (partialSum C a coverOrder h)) :
    flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) z =
      z - partialSum C a coverOrder h + (h : ℝ) * flow_cover_excess a b C := by
  by_cases hz_lt : z < partialSum C a coverOrder h
  · exact flow_cover_lifting_function_eq_affine_on_gap_intervals
      a b C coverOrder r z ha_nonneg hC hcoverOrder hordered hr hz hh_pos hh
        ⟨hz_gap.1, hz_lt⟩
  · have hz_eq : z = partialSum C a coverOrder h :=
      le_antisymm hz_gap.2 (le_of_not_gt hz_lt)
    have hweight_gt := coverWeight_gt_excess_before_cutIndex
      (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r)
      hordered hr hh
    have hz_piece : z ∈ Set.Ico
        (partialSum C a coverOrder h)
        (partialSum C a coverOrder (h + 1) - flow_cover_excess a b C) := by
      rw [hz_eq, partialSum_succ]
      exact ⟨le_rfl, by linarith⟩
    have hvalue := flow_cover_lifting_function_eq_constant_on_cover_intervals
      a b C coverOrder r z ha_nonneg hC hcoverOrder hordered hr hz hh hz_piece
    rw [hz_eq] at hvalue ⊢
    simpa using hvalue

/-- The constant-piece formula remains valid at its gap-left right endpoint. -/
lemma liftingFunction_on_closed_plateau
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r h : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun j : Fin C.card ↦ a (coverOrder j))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hh : h < r)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) b)
    (hz_constant : z ∈ Set.Icc
      (partialSum C a coverOrder h)
      (partialSum C a coverOrder (h + 1) - flow_cover_excess a b C)) :
    flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) z =
      (h : ℝ) * flow_cover_excess a b C := by
  by_cases hz_lt : z < partialSum C a coverOrder (h + 1) - flow_cover_excess a b C
  · exact flow_cover_lifting_function_eq_constant_on_cover_intervals
      a b C coverOrder r z ha_nonneg hC hcoverOrder hordered hr hz hh
        ⟨hz_constant.1, hz_lt⟩
  · have hz_eq : z = partialSum C a coverOrder (h + 1) - flow_cover_excess a b C :=
      le_antisymm hz_constant.2 (le_of_not_gt hz_lt)
    have hnext_value := liftingFunction_at_gap_left
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
        (Nat.succ_le_succ (Nat.zero_le h)) (Nat.succ_le_of_lt hh)
    rw [hz_eq]
    simpa using hnext_value

end OrderedFlowCover
