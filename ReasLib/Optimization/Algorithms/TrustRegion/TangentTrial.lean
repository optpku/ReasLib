/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: W. Sun and Y.-X. Yuan, Optimization Theory and Methods:
Nonlinear Programming, Section 13.6.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tangential trials in a trust region

An interior feasible step of norm at most `b * Δ` allows a comparison with a
tangential step even when the normal component nearly fills the trust region.
Mix the normal and interior steps with weights `1 - s²` and `s²`, then take
a tangential step of length `(1 - b) * s * Δ`. The loss in the linear part
caused by mixing is quadratic in `s`.
-/

public section

namespace TrustRegion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem tangential_trial_norm {n u z : E} {b s Δ : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hs : 0 < s) (hs' : s ≤ 1)
    (hn : ‖n‖ ≤ Δ) (hu : ‖u‖ ≤ 1) (hz : ‖z‖ ≤ b * Δ)
    (hperp : inner ℝ n u = 0) :
    ‖((1 - s ^ 2) • n + ((1 - b) * s * Δ) • u) + (s ^ 2) • z‖ ≤ Δ := by
  have hd := (norm_nonneg _).trans hn
  have hsq : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hv : 0 ≤ (1 - b) * s * Δ := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hb') hs.le) hd
  have ht : 0 ≤ 1 - b * s ^ 2 := by nlinarith [mul_nonneg hb hsq]
  have hinner : ‖(1 - s ^ 2) • n + ((1 - b) * s * Δ) • u‖ ≤ (1 - b * s ^ 2) * Δ := by
    apply le_of_sq_le_sq _ (mul_nonneg ht hd)
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hperp,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hsq, abs_of_nonneg hv]
    have h1 := pow_le_pow_left₀ (mul_nonneg hsq (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hn hsq) 2
    have h2 := pow_le_pow_left₀ (mul_nonneg hv (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hu hv) 2
    have h3 : 0 ≤ (1 - b ^ 2) * s ^ 2 * (1 - s ^ 2) * Δ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) hsq) (sq_nonneg _)
    linarith only [h1, h2, h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
  linarith only [hinner, mul_le_mul_of_nonneg_left hz (sq_nonneg s)]

private theorem tangential_trial_sq {n u z : E} {b s Δ : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hs : 0 < s) (hs' : s ≤ 1)
    (hn : ‖n‖ ≤ Δ) (hu : ‖u‖ ≤ 1) (hz : ‖z‖ ≤ b * Δ) :
    ‖((1 - s ^ 2) • n + ((1 - b) * s * Δ) • u) + (s ^ 2) • z‖ ^ 2 ≤
      2 * Δ * ‖n‖ + 8 * (s * Δ) ^ 2 := by
  have hd := (norm_nonneg _).trans hn
  have hz' := hz.trans (mul_le_of_le_one_left hd hb')
  have hsq : 0 ≤ 1 - s ^ 2 := by nlinarith
  have hv : 0 ≤ (1 - b) * s * Δ := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hb') hs.le) hd
  have htrial : ‖((1 - s ^ 2) • n + ((1 - b) * s * Δ) • u) + (s ^ 2) • z‖ ≤
      ‖n‖ + 2 * (s * Δ) := by
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsq, abs_of_nonneg hv,
      abs_of_nonneg (sq_nonneg s)]
    have h1 : (1 - s ^ 2) * ‖n‖ ≤ ‖n‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (by nlinarith)
    have h2 := mul_le_mul_of_nonneg_left hu hv
    have h3 := mul_le_mul_of_nonneg_left hz' (sq_nonneg s)
    linarith only [h1, h2, h3, mul_nonneg (mul_nonneg hb hs.le) hd,
      mul_le_mul_of_nonneg_right (show s ^ 2 ≤ s by nlinarith) hd]
  refine (pow_le_pow_left₀ (norm_nonneg _) htrial 2).trans ?_
  nlinarith [sq_nonneg (‖n‖ - 2 * (s * Δ)), mul_le_mul_of_nonneg_right hn (norm_nonneg n)]

/-- Uniform decrease relative to the normal linear term. Here `n` is a feasible
normal step, `u` a direction tangent to the linearized constraints, and `z` an
interior step. The comparison assumption follows from optimality over a convex
linearized feasible set invariant under translations along `u`. -/
theorem exists_tangential_decrease {b G M D ε : ℝ}
    (hb : 0 ≤ b) (hb' : b < 1) (hG : 0 ≤ G) (hM : 0 ≤ M)
    (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧
      ∀ (Δ : ℝ) (n z u g : E) (Q : E → ℝ) (value : ℝ),
        Δ ≤ D → ‖n‖ ≤ Δ → ‖z‖ ≤ b * Δ → ‖u‖ ≤ 1 → inner ℝ n u = 0 →
        ‖g‖ ≤ G → inner ℝ g u ≤ -ε →
        (∀ w, Q w ≤ M * ‖w‖ ^ 2) →
        (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ r : ℝ, ∀ w : E,
          w = ((1 - t) • n + r • u) + t • z → ‖w‖ ≤ Δ →
          value ≤ inner ℝ g w + (1 / 2 : ℝ) * Q w) →
        a * Δ ≤ inner ℝ g n - value + M * Δ * ‖n‖ := by
  let C := 2 * G + 4 * M * D + 1
  let p := (1 - b) * ε
  have hp : 0 < p := mul_pos (sub_pos.mpr hb') hε
  have hC : 0 < C := by unfold C; positivity
  let s := min 1 (p / (2 * C))
  have hs : 0 < s := lt_min zero_lt_one (by positivity)
  have hs' : s ≤ 1 := min_le_left _ _
  have hsc : s * (2 * C) ≤ p :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨p * s / 2, by positivity, ?_⟩
  intro Δ n z u g Q value hΔ hn hz hu hperp hg hgu hQ hopt
  have hd := (norm_nonneg _).trans hn
  let r := (1 - b) * s * Δ
  let w := ((1 - s ^ 2) • n + r • u) + (s ^ 2) • z
  have hr : 0 ≤ r := mul_nonneg (mul_nonneg (sub_nonneg.mpr hb'.le) hs.le) hd
  have hopt' := hopt (s ^ 2) (sq_nonneg _) (by nlinarith) r w rfl
    (tangential_trial_norm hb hb'.le hs hs' hn hu hz hperp)
  have hsq : ‖w‖ ^ 2 ≤ 2 * Δ * ‖n‖ + 8 * (s * Δ) ^ 2 :=
    tangential_trial_sq hb hb'.le hs hs' hn hu hz
  have hbound (x : E) (hx : ‖x‖ ≤ Δ) : |inner ℝ g x| ≤ G * Δ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hg hx (norm_nonneg _) hG)
  have hlin : inner ℝ g w ≤ inner ℝ g n + 2 * G * s ^ 2 * Δ - p * s * Δ := by
    have hz' := (abs_le.mp (hbound z (hz.trans (mul_le_of_le_one_left hd hb'.le)))).2
    have hn' := (abs_le.mp (hbound n hn)).1
    have hsub : inner ℝ g z - inner ℝ g n ≤ 2 * G * Δ := by linarith
    have hneg := mul_le_mul_of_nonneg_left hgu hr
    dsimp [w]
    rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right]
    dsimp [r, p] at hneg ⊢
    linarith only [hneg, mul_le_mul_of_nonneg_right hsub (sq_nonneg s)]
  have hquad := (hQ w).trans (mul_le_mul_of_nonneg_left hsq hM)
  have hrem : (2 * G + 4 * M * D) * s ^ 2 * Δ ≤ p * s * Δ / 2 := by
    have hh := mul_le_mul_of_nonneg_right hsc (mul_nonneg hs.le hd)
    dsimp [C] at hh
    linarith only [hh, mul_nonneg (sq_nonneg s) hd]
  linarith only [hopt', hlin, hquad, hrem,
    mul_le_mul_of_nonneg_left hΔ (show 0 ≤ M * s ^ 2 * Δ by positivity)]

end TrustRegion
