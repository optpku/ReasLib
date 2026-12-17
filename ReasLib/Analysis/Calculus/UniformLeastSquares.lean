/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Uniform continuity of the least-squares gradient

Control on a set of trial points need not extend to its convex hull. Uniform
continuity of the derivative supplies a uniform bound on a tube around those
points, which suffices for estimates between close pairs.
-/

public section

open ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
  {f : E → F} {s : Set E} {B R : ℝ}

/-- The normal gradient is uniformly continuous on any set where both
the residual and its derivative are bounded, provided the derivative is
uniformly continuous on the ambient space. The set may be unbounded. -/
theorem uniformContinuousOn_adjoint_fderiv_apply_self
    (hf : Differentiable ℝ f) (hu : UniformContinuous (fderiv ℝ f))
    (hB : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ B) (hR : ∀ x ∈ s, ‖f x‖ ≤ R) :
    UniformContinuousOn (fun x => (fderiv ℝ f x).adjoint (f x)) s := by
  refine Metric.uniformContinuousOn_iff.mpr ?_
  intro ε hε
  let L := |B| + 1
  let M := |R| + 1
  have hL : 0 < L := by unfold L; positivity
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hu
    (min 1 (ε / 2 / M)) (by positivity)
  refine ⟨min δ (ε / 2 / (L * L)), by positivity, ?_⟩
  intro x hx y hy hxy
  obtain ⟨hxy₁, hxy₂⟩ := lt_min_iff.mp hxy
  have hball : ∀ z ∈ Metric.ball y δ, ‖fderiv ℝ f z‖ ≤ L := by
    intro z hz
    have hzy := (lt_min_iff.mp (hd (Metric.mem_ball.mp hz))).1
    rw [dist_eq_norm] at hzy
    exact (norm_le_norm_sub_add _ (fderiv ℝ f y)).trans
      ((add_le_add hzy.le ((hB y hy).trans (le_abs_self _))).trans (add_comm _ _).le)
  have hdiff := (convex_ball y δ).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf z) hball (Metric.mem_ball_self hδ) (Metric.mem_ball.mpr hxy₁)
  rw [dist_eq_norm] at hxy₂ ⊢
  let A := fderiv ℝ f x
  let D := fderiv ℝ f y
  have hfirst : ‖(A - D).adjoint (f x)‖ < ε / 2 := by
    have hAD : ‖A - D‖ < ε / 2 / M := by
      rw [← dist_eq_norm]
      exact (lt_min_iff.mp (hd hxy₁)).2
    apply ((A - D).adjoint.le_opNorm (f x)).trans_lt
    rw [adjoint.norm_map]
    have hRx : ‖f x‖ ≤ M := (hR x hx).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one))
    exact (mul_le_mul_of_nonneg_left hRx (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ hM).mp hAD)
  have hsecond : ‖D.adjoint (f x - f y)‖ < ε / 2 := by
    apply (D.adjoint.le_opNorm (f x - f y)).trans_lt
    rw [adjoint.norm_map]
    have hD : ‖D‖ ≤ L := hball y (Metric.mem_ball_self hδ)
    apply (mul_le_mul hD hdiff (norm_nonneg _) hL.le).trans_lt
    rw [← mul_assoc, mul_comm]
    exact (lt_div_iff₀ (mul_pos hL hL)).mp hxy₂
  have hsum := (norm_add_le _ _).trans_lt (add_lt_add hfirst hsecond)
  rw [map_sub, sub_apply, map_sub, sub_add_sub_cancel, add_halves] at hsum
  exact hsum

end
