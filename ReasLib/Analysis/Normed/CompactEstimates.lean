/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Linarith

/-!
# Uniform estimates on compact sets

Continuity and pointwise injectivity give a uniform lower bound for a family
of linear maps on a compact parameter set. Twice continuous differentiability
on a compact convex set gives a quadratic first-order remainder bound.
-/

public section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A uniform inverse bound on each range, valid also for a trivial domain. -/
theorem IsCompact.exists_uniform_left_bound {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsCompact s) [ProperSpace E] {A : X → E →L[ℝ] F}
    (hc : ContinuousOn A s) (hi : ∀ x ∈ s, Function.Injective (A x)) :
    ∃ U : ℝ, 0 < U ∧ ∀ x ∈ s, ∀ v : E, ‖v‖ ≤ U * ‖A x v‖ := by
  let T := s ×ˢ Metric.sphere (0 : E) 1
  let f : X × E → ℝ := fun p => ‖A p.1 p.2‖
  have ht : IsCompact T := hs.prod (isCompact_sphere _ _)
  have hf : ContinuousOn f T := by
    have ha : ContinuousOn (fun p : X × E => A p.1) T :=
      hc.comp continuous_fst.continuousOn (fun _ hp => hp.1)
    exact (ha.clm_apply continuous_snd.continuousOn).norm
  obtain ⟨a, ha, hmin⟩ : ∃ a : ℝ, 0 < a ∧ ∀ p ∈ T, a ≤ f p := by
    by_cases h : T.Nonempty
    · obtain ⟨p, hp, hm⟩ := ht.exists_isMinOn h hf
      refine ⟨f p, norm_pos_iff.mpr ?_, fun q hq => hm hq⟩
      intro h0
      have hz : p.2 = 0 := hi p.1 hp.1 (by rw [h0, map_zero])
      have hv : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere] using hp.2
      simp [hz] at hv
    · exact ⟨1, zero_lt_one, fun p hp => (h ⟨p, hp⟩).elim⟩
  refine ⟨a⁻¹, inv_pos.mpr ha, ?_⟩
  intro x hx v
  by_cases h : v = 0
  · simp [h]
  have hv := norm_pos_iff.mpr h
  have hv' : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, hv.ne']
  have hb := hmin (x, ‖v‖⁻¹ • v) ⟨hx, hv'⟩
  change a ≤ ‖A x (‖v‖⁻¹ • v)‖ at hb
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv),
    le_inv_mul_iff₀ hv] at hb
  rw [le_inv_mul_iff₀ ha, mul_comm]
  exact hb

/-- A common Lipschitz constant for the function and its derivative, and a
bound on the first-order remainder using the segment between the arguments. -/
theorem IsCompact.exists_quadratic_first_order_bound {s : Set E}
    (hs : IsCompact s) (hv : Convex ℝ s) {f : E → F}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 2 f x) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ s, ∀ y ∈ s,
      ‖f y - f x‖ ≤ K * ‖y - x‖ ∧
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ K * ‖y - x‖ ∧
      ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ K * ‖y - x‖ ^ 2 := by
  have h0 : ContDiffOn ℝ 2 f s := fun x hx => (hf x hx).contDiffWithinAt
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) s := fun x hx =>
    ((hf x hx).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).contDiffWithinAt
  obtain ⟨C, hC⟩ := h0.exists_lipschitzOnWith (by norm_num) hv hs
  obtain ⟨D, hD⟩ := h1.exists_lipschitzOnWith one_ne_zero hv hs
  let K := max 1 (max (C : ℝ) (D : ℝ))
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨K, hK, ?_⟩
  intro x hx y hy
  have hD' (z : E) (hz : z ∈ s) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ K * ‖z - x‖ :=
    (lipschitzOnWith_iff_norm_sub_le.mp hD hz hx).trans
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (norm_nonneg _))
  refine ⟨(lipschitzOnWith_iff_norm_sub_le.mp hC hy hx).trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) (norm_nonneg _)),
    hD' y hy, ?_⟩
  rw [sq, ← mul_assoc]
  have hseg := hv.segment_subset hx hy
  exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hf z (hseg hz)).differentiableAt (by norm_num))
    (fun z hz => (hD' z (hseg hz)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hK.le))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
