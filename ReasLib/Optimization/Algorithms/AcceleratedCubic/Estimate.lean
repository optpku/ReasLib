/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.CubicGrowth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balancing the cubic penalty against a gradient pairing

The sufficient weight condition after squaring is `2 a³ ≤ 9 β A²`,
where `β L` is the coefficient of the cubed displacement. We keep the
degenerate case `L = 0` separate because the pairing then vanishes.
-/

public section

namespace AcceleratedCubic

private theorem weighted_am_gm {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (h : r ^ 3 ≤ p ^ 2 * q) : r ≤ (2 * p + q) / 3 := by
  apply (pow_le_pow_iff_left₀ hr (by positivity) (show 3 ≠ 0 by decide)).mp
  linarith only [h, show 0 ≤ (p - q) ^ 2 * (8 * p + q) by positivity]

/-- Young's inequality in the normalization of the cubic estimating sequence. -/
theorem young {a A β L G z : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hβ : 0 ≤ β) (hL : 0 ≤ L) (hG : 0 ≤ G) (hz : 0 ≤ z)
    (hzero : L = 0 → G = 0) (hw : 2 * a ^ 3 ≤ 9 * β * A ^ 2) :
    a * (G * z) ≤ A * (Real.sqrt (2 / (L + 2 * L)) * G ^ (3 / 2 : ℝ)) +
      β * L * z ^ 3 := by
  rcases hL.eq_or_lt with h | h
  · rw [hzero h.symm]
    exact le_trans (by simp) (show (0 : ℝ) ≤ _ by positivity)
  let p := 3 / 2 * A * Real.sqrt (2 / (L + 2 * L)) * G ^ (3 / 2 : ℝ)
  let q := 3 * β * L * z ^ 3
  have hpow : (G ^ (3 / 2 : ℝ)) ^ 2 = G ^ 3 := by
    rw [← Real.rpow_mul_natCast hG]
    norm_num
  have he : p ^ 2 * q = 9 / 2 * β * A ^ 2 * (G * z) ^ 3 := by
    dsimp [p, q]
    rw [mul_pow, hpow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hh : (a * (G * z)) ^ 3 ≤ p ^ 2 * q := by
    rw [he, mul_pow]
    exact mul_le_mul_of_nonneg_right (by linarith only [hw]) (by positivity)
  apply (weighted_am_gm (by unfold p; positivity) (by unfold q; positivity)
    (by positivity) hh).trans_eq
  dsimp [p, q]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any local growth estimate may be used to balance the gradient term. -/
theorem compensation_of_growth {l : E →ᵃ[ℝ] ℝ} {o v w g : E} {a A L σ β P : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (hmin : IsMinOn (fun x => l x + σ * L * ‖x - o‖ ^ 3) Set.univ v)
    (hzero : L = 0 → ‖g‖ = 0)
    (hP : Real.sqrt (2 / (L + 2 * L)) * ‖g‖ ^ (3 / 2 : ℝ) ≤ P)
    (hw : 2 * a ^ 3 ≤ 9 * β * A ^ 2)
    (hg : β * ‖w - v‖^3 ≤ σ *
      (‖v - o + (w - v)‖^3 - ‖v - o‖^3 - 3 * ‖v - o‖ * inner ℝ (v - o) (w - v))) :
    0 ≤ l w + σ * L * ‖w - o‖ ^ 3 - (l v + σ * L * ‖v - o‖ ^ 3) +
      A * P + a * inner ℝ g (w - v) := by
  have hcs := mul_le_mul_of_nonneg_left (neg_le_of_abs_le
    (abs_real_inner_le_norm g (w - v))) ha
  have hp := mul_le_mul_of_nonneg_left hP hA
  rw [CubicGrowth.difference hmin w]
  have hy := young ha hA hβ hL (norm_nonneg g) (norm_nonneg (w - v)) hzero hw
  linarith only [hy, hcs, hp, mul_le_mul_of_nonneg_left hg hL]

/-- A nonnegative estimate increment. The first branch checks the weights only.
The second and third branches can use the tighter growth bound. -/
theorem compensation_sharp {l : E →ᵃ[ℝ] ℝ} {o v w g : E} {a A L σ P : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hL : 0 ≤ L) (hσ : 0 ≤ σ)
    (hmin : IsMinOn (fun x => l x + σ * L * ‖x - o‖ ^ 3) Set.univ v)
    (hzero : L = 0 → ‖g‖ = 0)
    (hP : Real.sqrt (2 / (L + 2 * L)) * ‖g‖ ^ (3 / 2 : ℝ) ≤ P)
    (hw : 2 * a ^ 3 ≤ 9 * σ * A ^ 2)
    (h : 2 * a ^ 3 ≤ 9 * (σ * CubicGrowth.modulus) * A ^ 2 ∨
      2 * ‖w - v‖ ≤ 3 * ‖v - o‖ ∨ ‖w - v‖ ≤ ‖w - o‖) :
    0 ≤ l w + σ * L * ‖w - o‖ ^ 3 - (l v + σ * L * ‖v - o‖ ^ 3) +
      A * P + a * inner ℝ g (w - v) := by
  rcases h with h | h
  · apply compensation_of_growth ha hA hL (mul_nonneg hσ CubicGrowth.modulus_pos.le)
      hmin hzero hP h
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (CubicGrowth.sharp _ _) hσ
  · apply compensation_of_growth ha hA hL hσ hmin hzero hP hw
    apply mul_le_mul_of_nonneg_left _ hσ
    apply CubicGrowth.full_of_radius
    rw [add_comm (v-o), sub_add_sub_cancel]
    exact h

/-- A convenient weakening using only rational weights and the radial sign. -/
theorem compensation {l : E →ᵃ[ℝ] ℝ} {o v w g : E} {a A L σ P : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hL : 0 ≤ L) (hσ : 0 ≤ σ)
    (hmin : IsMinOn (fun x => l x + σ * L * ‖x - o‖ ^ 3) Set.univ v)
    (hzero : L = 0 → ‖g‖ = 0)
    (hP : Real.sqrt (2 / (L + 2 * L)) * ‖g‖ ^ (3 / 2 : ℝ) ≤ P)
    (hw : 2 * a ^ 3 ≤ 9 * σ * A ^ 2)
    (h : 2 * a ^ 3 ≤ 9 * (σ / 2) * A ^ 2 ∨
      2 * ‖w - v‖ ≤ 3 * ‖v - o‖ ∨ 0 ≤ inner ℝ (v - o) (w - v)) :
    0 ≤ l w + σ * L * ‖w - o‖ ^ 3 - (l v + σ * L * ‖v - o‖ ^ 3) +
      A * P + a * inner ℝ g (w - v) := by
  apply compensation_sharp ha hA hL hσ hmin hzero hP hw
  rcases h with h | h | h
  · left
    linarith only [h, mul_le_mul_of_nonneg_right CubicGrowth.half_le_modulus
      (show 0 ≤ σ * A^2 by positivity)]
  · exact Or.inr (Or.inl h)
  · right
    right
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have hn := norm_add_sq_real (v - o) (w - v)
    rw [add_comm (v-o), sub_add_sub_cancel] at hn
    linarith only [hn,h,sq_nonneg ‖v-o‖]

end AcceleratedCubic
