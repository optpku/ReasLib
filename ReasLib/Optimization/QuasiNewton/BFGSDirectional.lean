/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.QuasiNewton.BroydenSecants
public import ReasLib.Optimization.QuasiNewton.BroydenConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directional accuracy from the BFGS potential

In coordinates where the limiting Hessian is the identity, let s be the
step, y the secant and p the old model applied to s. The trace minus log
determinant estimate implies directional accuracy when the relative secant
errors are square summable. The two curvature pairings may differ.
-/

public section

namespace QuasiNewton.BFGS

open Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The logarithm absorbs the linear part of the secant error. -/
theorem secant_cost (s y : E) (hy : 0 < ⟪s,y⟫) :
    ‖y‖^2 / ⟪s,y⟫ - 1 - Real.log (⟪s,y⟫ / ‖s‖^2) ≤
      ‖y - s‖^2 / ⟪s,y⟫ := by
  have hs : s ≠ 0 := by rintro rfl; simp at hy
  have h := Real.log_le_sub_one_of_pos (show 0 < (⟪s,y⟫ / ‖s‖^2)⁻¹ by positivity)
  rw [Real.log_inv, inv_div] at h
  rw [norm_sub_sq_real, real_inner_comm s y]
  field_simp at h ⊢
  linarith

/-- It suffices to check the relative Euclidean secant errors on a tail. -/
theorem summable_secant_error {s y : ℕ → E} (hy : ∀ k, 0 < ⟪s k, y k⟫)
    {e : ℕ → ℝ} (he : Summable (fun k => e k ^ 2))
    (hrel : ∀ᶠ k in atTop, ‖y k - s k‖ ≤ e k * ‖s k‖) :
    Summable (fun k => ‖y k - s k‖ ^ 2 / ⟪s k, y k⟫) := by
  have hsmall := he.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hrel.and hsmall)
  apply (summable_nat_add_iff N).mp
  refine ((summable_nat_add_iff N).mpr (he.mul_left 2)).of_nonneg_of_le
    (fun k => div_nonneg (sq_nonneg _) (hy _).le) ?_
  intro k
  generalize hm : k + N = m
  obtain ⟨h,h'⟩ := hN m (by omega)
  have ht : e m ≤ 1 / 2 := by
    change e m ^ 2 < 1 / 4 at h'
    nlinarith
  have h₁ := (real_inner_le_norm (s m - y m) (s m)).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_rev _ _).le.trans h) (norm_nonneg _))
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (s m)] at h₁
  have h₂ : ‖s m‖^2 ≤ 2 * ⟪s m,y m⟫ := by
    nlinarith only [h₁, mul_le_mul_of_nonneg_right ht (sq_nonneg ‖s m‖)]
  rw [div_le_iff₀ (hy m)]
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (e m))]

theorem directional_error {s y p : ℕ → E} {Φ : ℕ → ℝ}
    (hp : ∀ k, 0 < ⟪s k,p k⟫) (hy : ∀ k, 0 < ⟪s k,y k⟫)
    (hΦ : ∀ k, 0 ≤ Φ k)
    (hstep : ∀ k, Φ (k+1) - Φ k ≤
      ‖y k‖^2 / ⟪s k,y k⟫ - ‖p k‖^2 / ⟪s k,p k⟫ -
        Real.log (⟪s k,y k⟫ / ⟪s k,p k⟫))
    (hsum : Summable (fun k => ‖y k - s k‖^2 / ⟪s k,y k⟫)) :
    Tendsto (fun k => ‖p k - s k‖ / ‖s k‖) atTop (𝓝 0) := by
  let r (k : ℕ) := ⟪s k,p k⟫ / ‖s k‖^2
  let w (k : ℕ) := ‖p k‖^2 / ⟪s k,p k⟫ - r k
  have hs (k : ℕ) : 0 < ‖s k‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    simpa [h] using hp k
  have hr (k : ℕ) : 0 < r k := div_pos (hp k) (pow_pos (hs k) _)
  have hw (k : ℕ) : 0 ≤ w k := by
    unfold w
    rw [sub_nonneg]
    unfold r
    rw [div_le_div_iff₀ (pow_pos (hs k) _) (hp k)]
    nlinarith only [Broyden.cauchy_sq (s k) (p k)]
  let loss (k : ℕ) := Broyden.loss 0 (r k) (w k)
  have hL (k : ℕ) : 0 ≤ loss k := Broyden.loss_nonneg zero_lt_one (hr k) (hw k)
  have hbound (k : ℕ) : loss k ≤
      ‖y k - s k‖^2 / ⟪s k,y k⟫ + (Φ k - Φ (k+1)) := by
    have hl : Real.log (⟪s k,y k⟫ / ⟪s k,p k⟫) =
        Real.log (⟪s k,y k⟫ / ‖s k‖^2) - Real.log (r k) := by
      unfold r
      rw [Real.log_div (hy k).ne' (hp k).ne',
        Real.log_div (hy k).ne' (pow_pos (hs k) 2).ne',
        Real.log_div (hp k).ne' (pow_pos (hs k) 2).ne']
      ring
    have h := hstep k
    rw [hl] at h
    have eq : 2 * loss k = ‖p k‖^2 / ⟪s k,p k⟫ - 1 - Real.log (r k) := by
      unfold loss Broyden.loss Broyden.defect w
      ring
    linarith only [eq,h,hL k,secant_cost (s k) (y k) (hy k)]
  have hloss : Summable loss := by
    let e := fun k => ‖y k - s k‖^2 / ⟪s k,y k⟫
    refine summable_of_sum_range_le hL (c := (∑' k, e k) + Φ 0) fun n => ?_
    have h := Finset.sum_le_sum (s := Finset.range n) (fun k _ => hbound k)
    rw [Finset.sum_add_distrib, Finset.sum_range_sub'] at h
    exact h.trans (add_le_add
      (hsum.sum_le_tsum _ (fun k _ => div_nonneg (sq_nonneg _) (hy k).le))
      (sub_le_self _ (hΦ n)))
  obtain ⟨hR,hW⟩ := Broyden.ratios zero_lt_one hr hw hloss.tendsto_atTop_zero
  have ht : Tendsto (fun k => (‖p k - s k‖ / ‖s k‖)^2) atTop (𝓝 0) := by
    have he := (hR.mul hW).add ((hR.sub_const 1).pow 2)
    norm_num at he
    apply he.congr' (Eventually.of_forall fun k => ?_)
    have h₁ := hs k
    have h₂ := hp k
    unfold w r
    rw [div_pow, norm_sub_sq_real, real_inner_comm (s k)]
    field_simp
    ring
  have h := ht.sqrt
  simpa [Real.sqrt_sq, div_nonneg (norm_nonneg _) (norm_nonneg _)] using h

end QuasiNewton.BFGS
