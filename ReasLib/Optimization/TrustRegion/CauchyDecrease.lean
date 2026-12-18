/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Sun and Yuan, Optimization Theory and Methods, §§6.1, 7.3.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Cauchy decrease and a positive lower bound on trust-region radii -/

public section

open Filter Topology

namespace TrustRegion

/-- A coefficient for the squared step norm in a lower bound on predicted decrease. -/
noncomputable def decreaseFactor (β μ B : ℝ) : ℝ := 1 / 2 * β * (μ / 2) * min 1 (μ / 2 / B)

theorem decreaseFactor_pos {β μ B : ℝ} (hβ : 0 < β) (hm : 0 < μ) (hB : 0 < B) :
    0 < decreaseFactor β μ B := by
  unfold decreaseFactor
  positivity

private theorem cauchy_decrease_of_norm_le {β B g H r p : ℝ}
    (hβ : 0 < β) (hg : 0 < g) (hH : 0 ≤ H) (hHB : H ≤ B)
    (hcauchy : (if H = 0 then 1 / 2 * β * g * r
      else 1 / 2 * β * g * min r (g / H)) ≤ p) :
    1 / 2 * β * g * min r (g / B) ≤ p := by
  apply le_trans _ hcauchy
  split
  · exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  · rename_i hn
    have hpos := hH.lt_of_ne (Ne.symm hn)
    exact mul_le_mul_of_nonneg_left
      (min_le_min_left _ (div_le_div_of_nonneg_left hg.le hpos hHB)) (by positivity)

/-- A step achieving a fixed fraction of Cauchy decrease cannot be small
relative to both the gradient and the radius when the quadratic term is
nonnegative and its operator norm is bounded. -/
theorem gradient_bound_of_small_step {β B g H r p s : ℝ}
    (hβ : 0 < β) (hg : 0 < g) (hB : 0 < B) (hH : 0 ≤ H) (hHB : H ≤ B)
    (hupper : p ≤ g * s)
    (hcauchy : (if H = 0 then 1 / 2 * β * g * r
      else 1 / 2 * β * g * min r (g / H)) ≤ p)
    (hsmall : s < 1 / 2 * β * r) :
    1 / 2 * β * g ≤ B * s := by
  have h := (cauchy_decrease_of_norm_le hβ hg hH hHB hcauchy).trans hupper
  have hm : 1 / 2 * β * min r (g / B) ≤ s := by
    apply le_of_mul_le_mul_left _ hg
    linarith only [h]
  rw [mul_min_of_nonneg _ _ (show 0 ≤ 1 / 2 * β by positivity)] at hm
  have hdiv := (min_le_iff.mp hm).resolve_left (not_le.mpr hsmall)
  rwa [← mul_div_assoc, div_le_iff₀ hB, mul_comm s] at hdiv

/-- In a uniformly positive quadratic model, even an approximate step with
fractional Cauchy decrease has model decrease bounded below by a constant
times the squared step length. Here g is the gradient norm, H the matrix
norm, s the step norm, and p the predicted reduction. -/
theorem predicted_decrease_bound {β μ B g H s r p : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hB : 0 < B) (hg : 0 < g)
    (hH : 0 ≤ H) (hHB : H ≤ B) (hr : 0 < r) (hs : 0 ≤ s) (hsr : s ≤ r)
    (hupper : p ≤ g * s - 1 / 2 * (μ * s ^ 2))
    (hcauchy : (if H = 0 then 1 / 2 * β * g * r
      else 1 / 2 * β * g * min r (g / H)) ≤ p) :
    0 < p ∧ decreaseFactor β μ B * s ^ 2 ≤ p := by
  have hl := cauchy_decrease_of_norm_le hβ hg hH hHB hcauchy
  have hp : 0 < p := lt_of_lt_of_le (by positivity) hl
  have hspos : 0 < s := hs.lt_of_ne (fun he => by rw [← he] at hupper; linarith)
  have hgrad : μ / 2 * s ≤ g := by
    apply le_of_mul_le_mul_right _ hspos
    linarith
  have hmin : min 1 (μ / 2 / B) * s ≤ min r (g / B) := by
    refine le_min ?_ ?_
    · exact le_trans (mul_le_of_le_one_left hs (min_le_left _ _)) hsr
    · calc
        _ ≤ μ / 2 / B * s := mul_le_mul_of_nonneg_right (min_le_right _ _) hs
        _ = μ / 2 * s / B := div_mul_eq_mul_div _ _ _
        _ ≤ _ := div_le_div_of_nonneg_right hgrad hB.le
  refine ⟨hp, le_trans ?_ hl⟩
  calc
    _ = 1 / 2 * β * (μ / 2 * s) * (min 1 (μ / 2 / B) * s) := by
      unfold decreaseFactor
      ring
    _ ≤ _ := by gcongr

/-- If every rejected radius is at least δ, the radius at acceptance stays
bounded away from zero. Only the final rejection of each iteration matters. -/
theorem eventually_radius_ge {Δ : ℕ → ℝ} {r : ℕ → ℕ → ℝ} {j : ℕ → ℕ}
    {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hΔ : ∀ k, 0 < Δ k)
    (hinit : ∀ k, r k 0 = Δ k)
    (hnext : ∀ k, r k (j k) ≤ Δ (k + 1))
    (hupdate : ∀ k i, i < j k → r k (i + 1) = γ * r k i)
    (hreject : ∀ᶠ k in atTop, ∀ i, i < j k → δ ≤ r k i) :
    ∃ b > 0, ∀ᶠ k in atTop, b ≤ r k (j k) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hreject
  let b := min (Δ N) (γ * δ)
  have hb : 0 < b := lt_min (hΔ N) (mul_pos hγ hδ)
  have hstep (k) (hk : N ≤ k) (ha : b ≤ Δ k) : b ≤ r k (j k) := by
    cases he : j k with
    | zero => rwa [hinit]
    | succ i =>
      have hi : i < j k := he.symm ▸ Nat.lt_succ_self i
      rw [hupdate _ _ hi]
      exact le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left (hN k hk i hi) hγ.le)
  refine ⟨b,hb,eventually_atTop.mpr ⟨N,fun k hk => hstep k hk ?_⟩⟩
  induction k, hk using Nat.le_induction with
  | base => exact min_le_left _ _
  | succ k hk ih => exact (hstep k hk ih).trans (hnext k)

end TrustRegion
