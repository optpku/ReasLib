/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Normed.CompactFiber
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Uniform first-order estimates along a compact parameter set -/

public section

open Set Filter Metric
open scoped Topology

/-- A first-order remainder estimate, uniform in a compact parameter `s`.
The auxiliary argument `p` may vary independently of the displacement `h`.
It needs no derivative. Only continuity of the partial derivative along the
base slice is needed, so the normed spaces need not be locally compact. -/
theorem IsCompact.exists_pos_forall_norm_sub_sub_le
    {S P E F : Type*} [TopologicalSpace S] [NormedAddCommGroup P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set S} (hK : IsCompact K) {U : Set E} {x : E} (hx : U ∈ 𝓝 x)
    {p : P} {f : S → P → E → F} {D : S → P → E → E →L[ℝ] F}
    (hd : ∀ s ∈ K, ∀ q, ∀ z ∈ U, HasFDerivAt (f s q) (D s q z) z)
    (hc : ∀ s ∈ K, ContinuousAt (fun z : S × P × E => D z.1 z.2.1 z.2.2) (s, p, x))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ K, ∀ u : P, ‖u‖ < δ → ∀ h : E, ‖h‖ < δ →
      ‖f s (p + u) (x + h) - f s (p + u) x - D s p x h‖ ≤ ε * ‖h‖ := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hx
  obtain ⟨d, hdpos, hosc⟩ := hK.exists_pos_forall_norm_sub_lt hc hε
  refine ⟨min r d, lt_min hr hdpos, ?_⟩
  intro s hs u hu h hh
  have hsub := (ball_subset_ball (x := x) (min_le_left r d)).trans hb
  have hbound (z : E) (hz : z ∈ ball x (min r d)) :
      ‖D s (p + u) z - D s p x‖ ≤ ε := by
    rw [mem_ball, dist_eq_norm] at hz
    have hn : ‖(u, z - x)‖ < d := by
      rw [Prod.norm_def]
      exact max_lt (lt_of_lt_of_le hu (min_le_right _ _)) (lt_of_lt_of_le hz (min_le_right _ _))
    simpa only [Prod.fst_add, Prod.snd_add, add_sub_cancel] using (hosc s hs _ hn).le
  have hmem : x + h ∈ ball x (min r d) := by simpa using hh
  simpa only [add_sub_cancel_left] using
    (convex_ball x (min r d)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun z hz => (hd s hs (p + u) z (hsub hz)).hasFDerivWithinAt) hbound
      (mem_ball_self (lt_min hr hdpos)) hmem
