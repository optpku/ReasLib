import ReasLib
import Mathlib.Analysis.Normed.Lp.ProdLp

noncomputable section
open Set Topology InnerProductSpace
open scoped Gradient

-- Test the boundary of the closed ball, not merely a point in its interior.
example {f : ℝ → ℝ} (hf : ContinuousAt f 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), |f δ - f 0| ≤ ε := by
  obtain ⟨δ, hδ, hbound⟩ := Metric.continuousAt_iff_forall_closedBall.mp hf ε hε
  exact ⟨δ, hδ, by simpa [Real.dist_eq, abs_of_pos hδ] using hbound δ (by simp [abs_of_pos hδ])⟩

-- The derivative remainder interface supports a vector-valued codomain.
example {f : ℝ → ℝ × ℝ} {f' : ℝ →L[ℝ] ℝ × ℝ} {x : ℝ}
    (hf : HasFDerivAt f f' x) : ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ y : ℝ, |x - y| ≤ δ → ‖f y - f x - f' (y - x)‖ ≤ ε * |x - y| := by
  simpa only [Real.norm_eq_abs] using hasFDerivAt_iff_forall_norm_sub_le.mp hf

-- The gradient remainder is valid over the complex scalar field as well.
example {f : ℂ → ℂ} {f' x : ℂ} (hf : HasGradientAt f f' x) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y : ℂ, ‖x - y‖ ≤ δ →
      ‖f y - f x - inner ℂ f' (y - x)‖ ≤ ε * ‖x - y‖ :=
  hasGradientAt_iff_forall_norm_sub_le.mp hf

section Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- Negative coefficients and arbitrary centers require no positivity assumptions.
example (a x : E) : ∇ (fun y ↦ (-3 : ℝ) * ‖y - a‖ ^ 2) x = (-6 : ℝ) • (x - a) := by
  convert (hasGradientAt_const_mul_norm_sub_sq (-3 : ℝ) a x).gradient using 1 <;> norm_num

example (a x : E) : HasGradientAt (fun y : E ↦ (0 : ℝ) * ‖y - a‖ ^ 2) (0 : E) x := by
  simpa using hasGradientAt_const_mul_norm_sub_sq (0 : ℝ) a x

-- A degenerate geometric segment still has an interior parameter witness.
example {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) :
    ∃ t ∈ Ioo (0 : ℝ) 1, inner ℝ f' (0 : E) = f x - f x := by
  simpa using exists_hasGradientAt_eq_sub_on_segment (f' := fun _ ↦ f') x (0 : E)
    (fun t _ ↦ by simpa using hf)

-- A segment-local estimate yields an objective difference bound for future algorithms.
example {f : E → ℝ} {f' : E → E} {x p : E} {B : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasGradientAt f (f' (x + t • p)) (x + t • p))
    (hB : ∀ t ∈ Ioo (0 : ℝ) 1, inner ℝ (f' (x + t • p)) p ≤ B) :
    f (x + p) - f x ≤ B := by
  obtain ⟨t, ht, heq⟩ := exists_hasGradientAt_eq_sub_on_segment x p hf
  exact heq ▸ hB t ht
end Real

-- Continuous gradients are also obtained for non-real fields and higher local order.
example {f : ℂ → ℂ} {x : ℂ} (hf : ContDiffAt ℂ 2 f x) :
    ContinuousAt (gradient f) x :=
  hf.continuousAt_gradient (by norm_num)

-- Canonical L2 structure needs normed spaces, without copied inner-product instances.
example {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] : NormedSpace ℝ (WithLp 2 (E × F)) :=
  inferInstance

-- The concrete toLp coordinate transport preserves the zero-coordinate inclusion norm.
example {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (x : E) :
    ‖WithLp.toLp 2 (x, (0 : F))‖ = ‖x‖ :=
  WithLp.norm_toLp_fst 2 E F x

-- BCD's old diff_from_l2 consumer, transported through canonical toLp.
example {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {H : WithLp 2 (E × F) → ℝ}
    (h : Differentiable ℝ H) : Differentiable ℝ (fun z : E × F ↦ H (WithLp.toLp 2 z)) := by
  exact h.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.differentiable
