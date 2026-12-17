/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import ReasLib.Optimization.QuasiNewton.ScaledSecant

/-! # Local comparison of distance, residual and linearisation error at a coercive root -/

open Filter Topology Metric

public section

noncomputable section

open scoped RealInnerProductSpace

namespace NonlinearCG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A second-order estimate with a local derivative bound on a shrinking ball. -/
theorem exists_quadratic_error {F : E → E} {z : E} (hF : ContDiffAt ℝ 2 F z) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in 𝓝 z,
      ‖F x - F z - fderiv ℝ F z (x - z)‖ ≤ K * ‖x - z‖ ^ 2 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨K, hk, hb⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((hF.eventually (by decide)).and hb.bound)
  refine ⟨K, hk, ?_⟩
  filter_upwards [closedBall_mem_nhds z hr] with x hx
  have hs : closedBall z ‖x - z‖ ⊆ closedBall z r :=
    closedBall_subset_closedBall (by simpa [mem_closedBall, dist_eq_norm] using hx)
  rw [pow_two, ← mul_assoc]
  apply (convex_closedBall z ‖x - z‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun t ht => (h (hs ht)).1.differentiableAt (by norm_num)) _
    (mem_closedBall_self (norm_nonneg _)) (by simp [mem_closedBall, dist_eq_norm])
  intro t ht
  exact (h (hs ht)).2.trans (mul_le_mul_of_nonneg_left
    (by simpa only [mem_closedBall, dist_eq_norm] using ht) hk.le)

/-- Three simultaneous estimates for a residual near a regular solution. -/
structure LocalBounds (F : E → E) (z : E) (K : ℝ) (x : E) : Prop where
  upper : ‖F x‖ ≤ K * ‖x - z‖
  lower : ‖x - z‖ ≤ K * ‖F x‖
  error : ‖F x - fderiv ℝ F z (x - z)‖ ≤ K * ‖x - z‖ ^ 2

theorem exists_localBounds {F : E → E} {z : E} {m : ℝ} (hF : ContDiffAt ℝ 2 F z)
    (hz : F z = 0) (hm : 0 < m)
    (hp : ∀ v, m * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ F z v, v⟫) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in 𝓝 z, LocalBounds F z K x := by
  obtain ⟨R, hr, hrem⟩ := exists_quadratic_error hF
  obtain ⟨S, hs, hu⟩ := (hF.differentiableAt (by norm_num)).isBigO_sub.exists_pos
  let K := max R (max S (2 / m))
  have hR : R ≤ K := le_max_left _ _
  have hS : S ≤ K := le_max_of_le_right (le_max_left _ _)
  have hM : 2 / m ≤ K := le_max_of_le_right (le_max_right _ _)
  refine ⟨K, hr.le.trans hR, ?_⟩
  filter_upwards [hrem, hu.bound, ball_mem_nhds z
    (show 0 < (m / 2) / R by positivity)] with x he hx hb
  rw [hz, sub_zero] at he
  change ‖F x - F z‖ ≤ S * ‖x - z‖ at hx
  rw [hz, sub_zero] at hx
  refine ⟨hx.trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _)), ?_,
    he.trans (mul_le_mul_of_nonneg_right hR (sq_nonneg _))⟩
  have h1 : R * ‖x - z‖ ≤ m / 2 := by
    rw [mem_ball, dist_eq_norm, lt_div_iff₀ hr, mul_comm] at hb
    exact hb.le
  have h2 : ‖F x - fderiv ℝ F z (x - z)‖ ≤ m / 2 * ‖x - z‖ := by
    rw [pow_two, ← mul_assoc] at he
    exact he.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have h3 := QuasiNewton.lower_bound_of_quadratic (A := fderiv ℝ F z)
    (c := m) (fun v => by rw [real_inner_comm]; exact hp v) (x - z)
  have h4 := norm_sub_norm_le (fderiv ℝ F z (x - z)) (F x)
  rw [norm_sub_rev] at h4
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith

end NonlinearCG

end
