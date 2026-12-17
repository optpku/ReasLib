/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.Subgradient.Barrier
public import ReasLib.Optimization.Algorithms.Subgradient.BarrierRate
public import ReasLib.Analysis.Convex.SelfConcordantAuxiliary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unit-step barrier subgradient schedule

A local dual norm bound controls the sum of ω* remainders. The coefficient
in the averaged objective is the next smoothing parameter divided by the
total weight. We also normalize the logarithmic bound on the maximal gap.
-/

public section

namespace BarrierSubgradientSchedule

variable {M : NNReal} {ν : {x : ℝ // 0 < x}}

/-- Unit local norm bound, with a time average of the supporting planes. -/
theorem penalty_weight_eq_beta_div (v : NNRealˣ) (k : ℕ) :
    barrierSubgradientPenaltyWeight v k =
      barrierSubgradientBeta 1 ⟨(v : ℝ), NNReal.coe_pos.mpr
        (pos_iff_ne_zero.mpr v.ne_zero)⟩ (k + 1) / ((k : ℝ) + 1) := by
  have hv : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr v.ne_zero)
  rw [barrierSubgradientPenaltyWeight, barrierSubgradientBeta_of_one_le _ _ (by omega)]
  simp only [Nat.cast_add, Nat.cast_one, NNReal.coe_one, one_mul, Real.sqrt_div (by positivity :
    (0 : ℝ) ≤ (k : ℝ) + 1)]
  field_simp

theorem beta_gt (hM : 0 < (M : ℝ)) (ν : {x : ℝ // 0 < x}) (i : ℕ) :
    (M : ℝ) < barrierSubgradientBeta M ν i := by
  have hi : (0 : ℝ) < (max i 1 : ℕ) := by exact_mod_cast (show 0 < max i 1 by omega)
  have hv := ν.property
  rw [barrierSubgradientBeta, mul_add, mul_one]
  exact lt_add_of_pos_right _ (by positivity)

theorem beta_mono (M : NNReal) (ν : {x : ℝ // 0 < x}) :
    Monotone (barrierSubgradientBeta M ν) := by
  intro i j hij
  unfold barrierSubgradientBeta
  apply mul_le_mul_of_nonneg_left _ M.2
  gcongr
  · exact ν.2.le

/-- Single-stage contribution to the accumulated error (7.3.21). -/
theorem omegaStar_step_le {r b m δ : ℝ} (hr : 0 < r) (hm : 0 < m)
    (hb : b = m * (1 + r)) (hδ : 0 ≤ δ) (hδm : δ ≤ m)
    (hlt : δ / b < 1) :
    b * selfConcordantOmegaStar ⟨δ / b, hlt⟩ ≤ m / (2 * r) := by
  have hbm : m < b := by rw [hb, mul_add, mul_one]; exact lt_add_of_pos_right _ (mul_pos hm hr)
  have hb0 := hm.trans hbm
  have hupper : selfConcordantOmegaStar ⟨δ / b, hlt⟩ ≤
      (δ / b) ^ 2 / (2 * (1 - δ / b)) := by
    simpa only [selfConcordantOmegaStarArg, NNReal.coe_one, one_mul] using
      (selfConcordantOmegaStar_bounds (div_nonneg hδ hb0.le) hlt).2
  calc
    _ ≤ b * ((δ / b) ^ 2 / (2 * (1 - δ / b))) :=
      mul_le_mul_of_nonneg_left hupper hb0.le
    _ = δ ^ 2 / (2 * (b - δ)) := by
      rw [one_sub_div hb0.ne']
      field_simp
    _ ≤ m ^ 2 / (2 * (b - m)) := by
      have := sub_pos.mpr hbm
      gcongr
    _ = m / (2 * r) := by
      rw [hb, mul_add, mul_one, add_sub_cancel_left]
      field_simp

/-- Sum the majorants, counting the repeated first parameter at index zero. -/
theorem sum_le_sqrt (e : ℕ → ℝ)
    (he : ∀ i, e i ≤ (M : ℝ) /
      (2 * Real.sqrt (((max i 1 : ℕ) : ℝ) / (ν : ℝ)))) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), e i ≤
      (M : ℝ) * Real.sqrt (ν : ℝ) * (1 / 2 + Real.sqrt (k : ℝ)) := by
  have hv := ν.2
  have hs := Real.sqrt_pos_of_pos hv
  induction k with
  | zero =>
    simpa [Real.sqrt_div, div_div_eq_mul_div, div_eq_mul_inv,
      mul_assoc, mul_left_comm, mul_comm] using he 0
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsk := Real.sqrt_pos_of_pos hk
    have hdiff : 1 / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
        Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hsq := Real.sq_sqrt hk.le
      have hsq' := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
      have ht := sq_nonneg (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ))
      push_cast at *
      nlinarith only [hsq, hsq', ht]
    have hstep := he (k + 1)
    rw [max_eq_left (Nat.succ_pos k), Real.sqrt_div hk.le] at hstep
    have hh : e (k + 1) ≤ (M : ℝ) * Real.sqrt (ν : ℝ) *
        (1 / (2 * Real.sqrt ((k + 1 : ℕ) : ℝ))) := by
      refine hstep.trans_eq ?_
      field_simp
    have hlast := hh.trans (mul_le_mul_of_nonneg_left hdiff
      (mul_nonneg M.2 hs.le))
    linarith only [ih, hlast]

theorem beta_mul_param (M : NNReal) (ν : {x : ℝ // 0 < x}) (k : ℕ) :
    barrierSubgradientBeta M ν (k + 1) * (ν : ℝ) =
      (M : ℝ) * ((ν : ℝ) + Real.sqrt (ν : ℝ) * Real.sqrt ((k : ℝ) + 1)) := by
  have hv := ν.2
  have hs := Real.sqrt_pos_of_pos hv
  rw [barrierSubgradientBeta_of_one_le _ _ (by omega), Nat.cast_add, Nat.cast_one,
    Real.sqrt_div (by positivity)]
  field_simp
  nlinarith only [congrArg (fun z => (M : ℝ) * Real.sqrt ((k : ℝ) + 1) * z)
    (Real.sq_sqrt hv.le)]

theorem sum_le_beta_mul_param (hν : 1 ≤ (ν : ℝ)) (e : ℕ → ℝ)
    (he : ∀ i, e i ≤ (M : ℝ) /
      (2 * Real.sqrt (((max i 1 : ℕ) : ℝ) / (ν : ℝ)))) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), e i ≤
      barrierSubgradientBeta M ν (k + 1) * (ν : ℝ) := by
  rw [beta_mul_param]
  refine (sum_le_sqrt e he k).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ M.2
  rw [mul_add]
  have hs := Real.sqrt_le_iff.mpr
    (show 0 ≤ (ν : ℝ) ∧ (ν : ℝ) ≤ (ν : ℝ)^2 from
      ⟨ν.2.le, by nlinarith only [mul_le_mul_of_nonneg_left hν ν.2.le]⟩)
  apply add_le_add
  · linarith only [hs, ν.2]
  · have := ν.2
    gcongr
    linarith

/-- Normalization of the maximal gap by the weight sum for unit steps. -/
theorem normalized_gap_le (hM : 0 < (M : ℝ)) (ν : {x : ℝ // 0 < x})
    (k : ℕ) {A δ : ℝ} (hA : A ≤ barrierSubgradientBeta M ν (k + 1) * (ν : ℝ))
    (hδ : δ ≤ (M : ℝ)) :
    let b := barrierSubgradientBeta M ν (k + 1)
    let n := (k : ℝ) + 1
    (A + b * (ν : ℝ) * (1 + 2 * Real.log
        (1 + Real.sqrt (A / (b * (ν : ℝ)) + 3 * (n / b * δ))))) / n ≤
      (M : ℝ) * barrierSubgradientRelativeAccuracyDelta (ν : ℝ) k := by
  intro b n
  have hv := ν.2
  have hn : 0 < n := by dsimp [n]; positivity
  have hb : 0 < b := hM.trans (beta_gt hM ν _)
  have hc := mul_pos hb hv
  let t := Real.sqrt ((ν : ℝ) * n)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hnt : n / b * δ ≤ t := by
    refine (mul_le_mul_of_nonneg_left hδ (div_nonneg hn.le hb.le)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hb]
    have he : b = (M : ℝ) * (1 + Real.sqrt n / Real.sqrt (ν : ℝ)) := by
      dsimp only [b]
      rw [barrierSubgradientBeta_of_one_le _ _ (by omega), Nat.cast_add, Nat.cast_one,
        Real.sqrt_div (by positivity)]
    dsimp only [t]
    rw [he, Real.sqrt_mul hv.le]
    have hs := Real.sqrt_pos_of_pos hv
    have hh : Real.sqrt (ν : ℝ) * Real.sqrt n *
        ((M : ℝ) * (1 + Real.sqrt n / Real.sqrt (ν : ℝ))) =
        (M : ℝ) * (Real.sqrt (ν : ℝ) * Real.sqrt n + n) := by
      field_simp
      nlinarith only [congrArg (fun z => (M : ℝ) * z) (Real.sq_sqrt hn.le),
        Real.sq_sqrt hn.le]
    rw [hh, mul_comm n]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hM.le
  have hq : A / (b * (ν : ℝ)) + 3 * (n / b * δ) ≤ 1 + 3 * t :=
    add_le_add ((div_le_one hc).2 hA) (mul_le_mul_of_nonneg_left hnt (by norm_num))
  have hs : 1 + Real.sqrt (A / (b * (ν : ℝ)) + 3 * (n / b * δ)) ≤ 2 + 3 / 2 * t := by
    have ha := Real.sqrt_le_sqrt hq
    have hz : Real.sqrt (1 + 3 * t) ≤ 1 + 3 * t / 2 :=
      Real.sqrt_one_add_le (by linarith)
    linarith only [ha, hz]
  have hl := Real.log_le_log (by positivity) hs
  have he : b * (ν : ℝ) / n =
      (M : ℝ) * (Real.sqrt ((ν : ℝ) / n) + (ν : ℝ) / n) := by
    dsimp only [b]
    rw [beta_mul_param, Real.sqrt_div hv.le]
    have hn' := Real.sqrt_pos_of_pos hn
    change (M : ℝ) * ((ν : ℝ) + Real.sqrt (ν : ℝ) * Real.sqrt n) / n = _
    field_simp
    nlinarith only [Real.sq_sqrt hn.le,
      congrArg (fun z => Real.sqrt (ν : ℝ) * z) (Real.sq_sqrt hn.le)]
  calc
    _ ≤ (b * (ν : ℝ) * (2 * (1 + Real.log (2 + 3 / 2 * t)))) / n := by
      apply div_le_div_of_nonneg_right _ hn.le
      change A ≤ b * (ν : ℝ) at hA
      linarith only [hA, mul_le_mul_of_nonneg_left hl hc.le]
    _ = _ := by
      rw [mul_div_right_comm, he]
      change _ = (M : ℝ) * (2 * (Real.sqrt ((ν : ℝ) / n) + (ν : ℝ) / n) *
        (1 + Real.log (2 + 3 / 2 * t)))
      ring

end BarrierSubgradientSchedule
