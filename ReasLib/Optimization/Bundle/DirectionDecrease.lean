/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Decrease of a bundle direction under a curvature test -/

public section

open Filter Topology

namespace BundleDirections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Choose a *fixed* convex weight for every update. When the new subgradient
satisfies the curvature test and its norm is bounded, the same weight works
as long as the direction stays above the stopping tolerance. -/
theorem exists_uniform_decrease {η m : ℝ} (hη : 0 < η) (hm : m ≤ 1 / 2) (C : ℝ) :
    ∃ t D : ℝ, 0 < t ∧ t < 1 ∧ 0 < D ∧ ∀ d g z : E,
      η ≤ ‖d‖ → ‖g‖ ≤ C → -(m * ‖d‖ ^ 2) ≤ inner ℝ g d →
      ‖z‖ ≤ ‖(1 - t) • (-d) + t • g‖ → ‖z‖ ^ 2 + D ≤ ‖d‖ ^ 2 := by
  let t := η ^ 2 / (2 * (η ^ 2 + C ^ 2))
  have hd : 0 < 2 * (η ^ 2 + C ^ 2) := by positivity
  have ht : 0 < t := div_pos (by positivity) hd
  have ht1 : t < 1 := (div_lt_one hd).2 (by nlinarith [sq_nonneg C])
  have htC : t * C ^ 2 ≤ η ^ 2 / 2 := by
    unfold t
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg (η ^ 2)]
  refine ⟨t, t * (η ^ 2 / 2), ht, ht1, by positivity, ?_⟩
  intro d g z he hg hcurv hz
  have h1 : inner ℝ (-d) g ≤ (1 / 2) * ‖d‖ ^ 2 := by
    rw [inner_neg_left, real_inner_comm]
    linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg ‖d‖)]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (1 - t) * t from
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht1.le)) ht.le)
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg 2) (sq_nonneg t)
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le he 2) ht.le
  have h5 := mul_le_mul_of_nonneg_left htC ht.le
  have h6 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at h6
  linarith

/-- A bounded-below sequence which eventually never increases cannot have
a fixed positive decrease arbitrarily late. -/
theorem no_frequent_drop {v : ℕ → ℝ} {D : ℝ} (hd : 0 < D)
    (hv : ∀ k, 0 ≤ v k) (hn : ∀ᶠ k in atTop, v (k + 1) ≤ v k)
    (hf : ∃ᶠ k in atTop, v (k + 1) + D ≤ v k) : False := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hn
  let w (k : ℕ) := v (k + N)
  have hw : Antitone w := antitone_nat_of_succ_le fun k => by
    simpa [w, Nat.add_right_comm k 1 N] using hN (k + N) (Nat.le_add_left N k)
  have hb : BddBelow (Set.range w) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hv _
  have ht : Tendsto v atTop (𝓝 (iInf w)) :=
    (tendsto_add_atTop_iff_nat N).1 (tendsto_atTop_ciInf hw hb)
  have hs := ht.sub (ht.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hs
  obtain ⟨k, hk, hk'⟩ := (hf.and_eventually (hs.eventually (gt_mem_nhds hd))).exists
  exact (not_lt_of_ge (le_sub_iff_add_le'.2 hk)) hk'

end BundleDirections
