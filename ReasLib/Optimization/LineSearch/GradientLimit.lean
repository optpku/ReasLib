/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A gradient limit from sufficient decrease and a divergent sum

Only one-sided control of the change in the gradient norm is needed.
Summing the loss of its square links an excursion away from stationarity
to a definite loss of objective value.
-/

public section

open Filter

namespace LineSearch

/-- Suppose a nonnegative stationarity measure `g` and step lengths `α`
eventually satisfy sufficient decrease and the gradient cannot fall by
more than `L * α k * g k` in one step. If the objective tends to a finite
lower bound and the sum of `α k / g k` diverges, then `g` tends to zero.
No uniform positive lower bound on the normalized steps is required. -/
theorem tendsto_zero_of_normalized_step_sum
    (F g α : ℕ → ℝ) {L f : ℝ} (hL : 0 ≤ L)
    (hg : ∀ k, 0 ≤ g k) (hf : ∀ k, f ≤ F k) (hF : Tendsto F atTop (nhds f))
    (hstep : ∀ᶠ k in atTop, 0 ≤ α k ∧
      α k * g k ^ 2 ≤ 2 * (F k - F (k + 1)) ∧ g k - g (k + 1) ≤ L * (α k * g k))
    (hsum : Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), α k / g k) atTop atTop) :
    Tendsto g atTop (nhds 0) := by
  have hsmall (δ : ℝ) (hδ : 0 < δ) : ∃ᶠ k in atTop, g k < δ := by
    by_contra h
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hstep.and (not_frequently.mp h))
    let s (j : ℕ) := ∑ k ∈ Finset.range j, α k / g k
    have hpot (j) (hj : N ≤ j) :
        s j * δ ^ 3 + 2 * F j ≤ s N * δ ^ 3 + 2 * F N := by
      induction j, hj using Nat.le_induction with
      | base => exact le_rfl
      | succ j hj ih =>
        obtain ⟨⟨ha, hd, _⟩, hn⟩ := hN j hj
        have hgj := le_of_not_gt hn
        have hp := hδ.trans_le hgj
        have hb : α j / g j * δ ^ 3 ≤ α j * g j ^ 2 := by
          calc
            _ ≤ α j / g j * g j ^ 3 := by gcongr
            _ = _ := by field_simp
        have hs : s (j + 1) = s j + α j / g j := Finset.sum_range_succ _ _
        rw [hs]
        linarith only [ih, hb, hd]
    obtain ⟨j, hj, hs⟩ := ((eventually_ge_atTop N).and (hsum.eventually
      (eventually_gt_atTop ((s N * δ ^ 3 + 2 * F N - 2 * f) / δ ^ 3)))).exists
    have hgt : s N * δ ^ 3 + 2 * F N - 2 * f < s (j + 1) * δ ^ 3 :=
      (div_lt_iff₀ (by positivity : 0 < δ ^ 3)).mp hs
    linarith only [hgt, hf (j + 1), hpot (j + 1) (by omega)]
  have hprop : ∀ᶠ k in atTop, g k ^ 2 - g (k + 1) ^ 2 ≤
      4 * L * (F k - F (k + 1)) := by
    filter_upwards [hstep] with k hk
    nlinarith only [sq_nonneg (g k - g (k + 1)),
      mul_le_mul_of_nonneg_right hk.2.2 (hg k), mul_le_mul_of_nonneg_left hk.2.1 hL]
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun k => ha.trans_le (hg k)), ?_⟩
  intro ε hε
  have hlim : Tendsto (fun k => 4 * L * (F k - f)) atTop (nhds 0) := by
    simpa using (hF.sub_const f).const_mul (4 * L)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hprop
  filter_upwards [eventually_ge_atTop N, hlim.eventually
    (gt_mem_nhds (by positivity : 0 < ε ^ 2 / 2))] with k hk htail
  obtain ⟨j, hj, hjg⟩ := frequently_atTop.mp (hsmall (ε / 2) (by positivity)) k
  have hwin : g k ^ 2 - g j ^ 2 ≤ 4 * L * (F k - F j) := by
    clear hjg
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih => linarith only [ih, hN j (hk.trans hj)]
  have hsq := pow_lt_pow_left₀ hjg (hg j) (by decide : 2 ≠ 0)
  have hlt : 4 * L * (F k - f) < ε ^ 2 / 2 := htail
  by_contra! he
  nlinarith only [hsq, hwin, hlt, mul_le_mul_of_nonneg_left (hf j) hL,
    pow_le_pow_left₀ hε.le he 2, sq_nonneg ε]

end LineSearch
