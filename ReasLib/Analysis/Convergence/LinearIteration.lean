module

public import ReasLib.Analysis.Convergence.GeometricRate
public import Mathlib.Analysis.Normed.Operator.Basic

public section

namespace HasGeometricRateOfConvergence

universe u v

variable {𝕜 : Type u} {E : Type v} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- If a trajectory satisfies the linear recurrence `a (k + 1) = A k (a k)` and the
operator norms satisfy `‖A k‖ ≤ 1 - q` at every step, then
`‖a k‖ ≤ ‖a 0‖ * (1 - q)^k` at every natural index. -/
theorem of_linear_iteration
    (q : ℝ) (A : ℕ → E →L[𝕜] E) (a : ℕ → E)
    (ha : ∀ k : ℕ, a (k + 1) = A k (a k))
    (hA : ∀ k : ℕ, ‖A k‖ ≤ 1 - q) :
    HasGeometricRateOfConvergence (fun k : ℕ ↦ ‖a k‖) q ‖a 0‖ := by
  have hq₁ : q ≤ 1 := sub_nonneg.mp ((norm_nonneg (A 0)).trans (hA 0))
  refine of_step_bound hq₁ le_rfl ?_
  intro k
  calc
    ‖a (k + 1)‖ = ‖A k (a k)‖ := by rw [ha k]
    _ ≤ ‖A k‖ * ‖a k‖ := (A k).le_opNorm (a k)
    _ ≤ (1 - q) * ‖a k‖ := mul_le_mul_of_nonneg_right (hA k) (norm_nonneg _)

end HasGeometricRateOfConvergence
