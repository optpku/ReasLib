/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: W. Sun and Y.-X. Yuan, Optimization Theory and Methods,
Nonlinear Programming, §5.4.7.
-/

module

public import ReasLib.Optimization.QuasiNewton.BroydenPotential
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the restricted Broyden potential argument

The first phase needs a fixed contraction only when the potential
does not drop by one. For the local phase use a single decreasing
quantity: the scaled potential plus a multiple of the square root
of the objective gap. Its increments dominate the secant loss.
-/

public section

open Filter Topology

namespace QuasiNewton.Broyden

private theorem increments_zero {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k)
    (h : ∀ᶠ k in atTop, v (k + 1) ≤ v k) :
    Tendsto (fun k => v k - v (k + 1)) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  have ha : Antitone (fun k => v (k + N)) := by
    apply antitone_nat_of_succ_le
    intro k
    simpa only [Nat.add_right_comm k 1 N] using hN (k + N) (Nat.le_add_left _ _)
  have hb : BddBelow (Set.range (fun k => v (k + N))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact hv _
  have ht := (tendsto_add_atTop_iff_nat (f := v) N).mp (tendsto_atTop_ciInf ha hb)
  simpa only [Function.comp_def, sub_self] using ht.sub (ht.comp (tendsto_add_atTop_nat 1))

/-- Good steps occur frequently for a nonnegative potential. -/
theorem gap_zero {gap Φ : ℕ → ℝ} {C : ℝ} (hΦ : ∀ k, 0 ≤ Φ k)
    (hg : ∀ k, 0 ≤ gap k) (hd : ∀ k, gap (k + 1) ≤ gap k)
    (h : ∀ k, -1 ≤ Φ (k + 1) - Φ k → gap k ≤ C * (gap k - gap (k + 1))) :
    Tendsto gap atTop (𝓝 0) := by
  have ha := antitone_nat_of_succ_le hd
  have hb : BddBelow (Set.range gap) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact hg _
  have ht := tendsto_atTop_ciInf ha hb
  have hi := increments_zero hg (.of_forall hd)
  have hm : Tendsto (fun k => C * (gap k - gap (k + 1))) atTop (𝓝 0) := by
    simpa using hi.const_mul C
  have hf : ∃ᶠ k in atTop, -1 ≤ Φ (k + 1) - Φ k := by
    by_contra hn
    have ho : ∀ᶠ k in atTop, Φ (k + 1) - Φ k < -1 := by
      simpa only [not_frequently, not_le] using hn
    have hh := increments_zero hΦ (ho.mono fun k hk => by linarith only [hk])
    obtain ⟨k,hk,hk'⟩ := (ho.and (hh.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))).exists
    change Φ k - Φ (k + 1) < 1 at hk'
    linarith only [hk,hk']
  have hl := le_of_tendsto_of_tendsto_of_frequently ht hm (hf.mono h)
  have hz : (⨅ i, gap i) = 0 := le_antisymm hl (le_ciInf hg)
  rwa [hz] at ht

/-- Passing from an objective decrease to the corresponding decrease of
the square root of the gap. -/
theorem sqrt_drop {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hle : y ≤ x)
    (hc : 0 ≤ C) (h : x ≤ C * (x - y)) :
    Real.sqrt x ≤ 2 * C * (Real.sqrt x - Real.sqrt y) := by
  have hxy := Real.sqrt_le_sqrt hle
  by_cases hz : 0 < Real.sqrt x
  · have hb : x - y ≤ 2 * Real.sqrt x * (Real.sqrt x - Real.sqrt y) := by
      nlinarith only [Real.sq_sqrt hx, Real.sq_sqrt hy, sq_nonneg (Real.sqrt x - Real.sqrt y)]
    apply le_of_mul_le_mul_left _ hz
    nlinarith only [Real.sq_sqrt hx, h, mul_le_mul_of_nonneg_left hb hc]
  · have hs := Real.sqrt_nonneg y
    have hz' := Real.sqrt_nonneg x
    rw [show Real.sqrt x = 0 by linarith, show Real.sqrt y = 0 by linarith]
    simp

/-- If small loss implies a proportional decrease, a perturbation
controlled by the decreasing sequence can be absorbed without assuming
summability or a convergence rate. -/
theorem loss_zero {η Φ L : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ k, 0 ≤ Φ k) (hL : ∀ k, 0 ≤ L k)
    (hη : ∀ k, 0 ≤ η k) (hmono : ∀ k, η (k + 1) ≤ η k)
    (ht : Tendsto η atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, Φ (k + 1) - Φ k ≤ 5 * η k - L k ∧
      (L k ≤ 1 / 8 → η k ≤ C * (η k - η (k + 1)))) :
    Tendsto L atTop (𝓝 0) := by
  let v := fun k => Φ k + 5 * C * η k
  have hv : ∀ k, 0 ≤ v k := fun k =>
    add_nonneg (hΦ k) (mul_nonneg (by positivity) (hη k))
  have hi : ∀ᶠ k in atTop, L k ≤ 2 * (v k - v (k + 1)) := by
    filter_upwards [h, ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 80 by norm_num))]
      with k hk hsmall
    change η k < 1 / 80 at hsmall
    dsimp only [v]
    by_cases hl : L k ≤ 1 / 8
    · linarith only [hk.1, hk.2 hl, hL k]
    · linarith only [hk.1, hl, hsmall, mul_le_mul_of_nonneg_left (hmono k) hC]
  have he := increments_zero hv (hi.mono fun k hk => by linarith only [hk, hL k])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using he.const_mul 2) (.of_forall hL) hi

theorem ratios {θ : ℝ} (hθ : θ < 1) {r w : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hw : ∀ k, 0 ≤ w k)
    (h : Tendsto (fun k => loss θ (r k) (w k)) atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 1) ∧ Tendsto w atTop (𝓝 0) := by
  have hδ : 0 < (1 - θ) / 2 := by linarith
  have hsq : Tendsto (fun k => (Real.sqrt (r k) - 1) ^ 2) atTop (𝓝 0) := by
    have ht := h.const_mul 2
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => sq_nonneg _) (fun k => ?_)
    unfold loss
    linarith only [sqrt_sub_one_sq_le (hr k), mul_nonneg hδ.le (hw k)]
  constructor
  · have hb : Tendsto (fun k => Real.sqrt (r k) - 1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using hsq.sqrt
    have ht : Tendsto (fun k => Real.sqrt (r k)) atTop (𝓝 1) := by
      simpa using hb.add_const 1
    simpa only [Real.sq_sqrt (hr _).le, one_pow] using ht.pow 2
  · have ht := h.div_const ((1 - θ) / 2)
    rw [zero_div] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht hw (fun k => ?_)
    rw [le_div_iff₀ hδ]
    unfold loss
    linarith only [defect_nonneg (hr k)]

end QuasiNewton.Broyden
