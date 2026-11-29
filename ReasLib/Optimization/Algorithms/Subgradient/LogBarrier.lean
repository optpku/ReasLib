module

public import ReasLib.Analysis.Convex.LogarithmicTransform
public import ReasLib.Optimization.Algorithms.Subgradient.Barrier
import ReasLib.Analysis.Convex.FirstOrder.Gradient

public section

open scoped Gradient

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The logarithmic transform of a positive concave function lies below its gradient
tangent plane at each interior point where the function has a gradient. -/
private theorem logarithmicTransform_upperSupport
    {Q : Set E} {ψ : E → ℝ}
    (hψ_grad : ∀ x : interior Q, HasGradientAt ψ (∇ ψ x) x)
    (hψ_concave : ConcaveOn ℝ (interior Q) ψ)
    (hψ_pos : ∀ x : interior Q, 0 < ψ x)
    (x : interior Q) {y : E} (hy : y ∈ interior Q) :
    logarithmicTransform ψ y ≤
      logarithmicTransform ψ x + inner ℝ (∇ (logarithmicTransform ψ) x) (y - x) := by
  have hconcave := hψ_concave.logarithmicTransform (fun z hz ↦ hψ_pos ⟨z, hz⟩)
  have hgrad := ((hψ_grad x).logarithmicTransform (hψ_pos x).ne').differentiableAt.hasGradientAt
  have hneg : HasGradientWithinAt (-logarithmicTransform ψ)
      (-∇ (logarithmicTransform ψ) x) (interior Q) x := by
    rw [hasGradientWithinAt_iff_hasFDerivWithinAt, map_neg]
    exact hgrad.hasFDerivAt.neg.hasFDerivWithinAt
  have hlower := hconcave.neg.lower_tangent_plane_of_hasGradientWithinAt
    x x.2 (-∇ (logarithmicTransform ψ) x) hneg y hy
  simpa only [Pi.neg_apply, inner_neg_left, ← neg_add, neg_le_neg_iff] using hlower

variable [FiniteDimensional ℝ E]

/-- If the gradient of a positive function at each interior point has dual norm at most the
function value there, its negated logarithmic gradient has dual norm at most one. -/
private theorem dualNorm_neg_gradient_logarithmicTransform_le_one
    {Q : Set E} {ψ : E → ℝ} {pointNorm : interior Q → Seminorm ℝ E}
    (hpointNorm : ∀ x : interior Q, Seminorm.IsNorm (pointNorm x))
    (hψ_grad : ∀ x : interior Q, HasGradientAt ψ (∇ ψ x) x)
    (hψ_pos : ∀ x : interior Q, 0 < ψ x)
    (hψ_dual_bound : ∀ x : interior Q,
      @Seminorm.dualNorm E _ _ (pointNorm x) _ (hpointNorm x) (∇ ψ x) ≤ ψ x)
    (x : interior Q) :
    @Seminorm.dualNorm E _ _ (pointNorm x) _ (hpointNorm x)
      (-∇ (logarithmicTransform ψ) x) ≤ 1 := by
  rw [@Seminorm.dualNorm_neg_eq E _ _ (pointNorm x) _ (hpointNorm x)]
  refine @Seminorm.dualNorm_le_of_unit_ball_pairing_bound E _ _ _ _
    (pointNorm x) (hpointNorm x) _ _ ?_
  intro u hu
  have hpos := hψ_pos x
  have hgrad := ((hψ_grad x).logarithmicTransform hpos.ne').gradient
  -- The closed unit ball bounds the pairings with the positively rescaled gradient.
  have hpair := @Seminorm.inner_le_dualNorm_mul E _ _ (pointNorm x) _ (hpointNorm x) u (∇ ψ x)
  have hscaled : inner ℝ (∇ ψ x) u ≤ ψ x :=
    calc
      inner ℝ (∇ ψ x) u ≤
          @Seminorm.dualNorm E _ _ (pointNorm x) _ (hpointNorm x) (∇ ψ x) * pointNorm x u := hpair
      _ ≤ ψ x * pointNorm x u := mul_le_mul_of_nonneg_right (hψ_dual_bound x) (apply_nonneg (pointNorm x) u)
      _ ≤ ψ x * 1 := mul_le_mul_of_nonneg_left hu hpos.le
      _ = ψ x := mul_one _
  rw [hgrad, real_inner_smul_left]
  calc
    (ψ x)⁻¹ * inner ℝ (∇ ψ x) u ≤ (ψ x)⁻¹ * ψ x :=
      mul_le_mul_of_nonneg_left hscaled (inv_pos.mpr hpos).le
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- Suppose `ψ` is positive and concave on `interior Q` and has an ambient gradient
there of pointwise dual norm at most `ψ x`. Its logarithmic transform is concave, and its
negative gradient at each interior point is a constrained subgradient of the negative
transform with dual norm at most one. The same witnesses put the negative transform in
the barrier subgradient class with bound one. -/
theorem logarithmicTransform_barrierSubgradient
    {Q : Set E} {ψ : E → ℝ} {pointNorm : interior Q → Seminorm ℝ E}
    (hpointNorm : ∀ x : interior Q, Seminorm.IsNorm (pointNorm x))
    (hψ_grad : ∀ x : interior Q, HasGradientAt ψ (∇ ψ x) x)
    (hψ_concave : ConcaveOn ℝ (interior Q) ψ)
    (hψ_pos : ∀ x : interior Q, 0 < ψ x)
    (hψ_dual_bound : ∀ x : interior Q,
      @Seminorm.dualNorm E _ _ (pointNorm x) _ (hpointNorm x) (∇ ψ x) ≤ ψ x) :
    (∀ x : interior Q,
        -∇ (logarithmicTransform ψ) x ∈
          subdifferentialWithin (interior Q) (-logarithmicTransform ψ) x ∧
          @Seminorm.dualNorm E _ _ (pointNorm x) _ (hpointNorm x)
            (-∇ (logarithmicTransform ψ) x) ≤ 1) ∧
      (fun y ↦ -logarithmicTransform ψ y) ∈
        barrierSubgradientClass (interior Q) (interior Q) pointNorm hpointNorm 1 ∧
      ConcaveOn ℝ (interior Q) (logarithmicTransform ψ) := by
  have hconcave := hψ_concave.logarithmicTransform (fun z hz ↦ hψ_pos ⟨z, hz⟩)
  have hpointwise : ∀ x : interior Q,
      -∇ (logarithmicTransform ψ) x ∈
        subdifferentialWithin (interior Q) (-logarithmicTransform ψ) x ∧
      @Seminorm.dualNorm E _ _ (pointNorm x) _ (hpointNorm x)
        (-∇ (logarithmicTransform ψ) x) ≤ 1 := by
    intro x
    constructor
    · refine mem_subdifferentialWithin_iff.mpr ⟨x.2, ?_⟩
      intro y hy
      have hup := logarithmicTransform_upperSupport hψ_grad hψ_concave hψ_pos x hy
      simpa only [Pi.neg_apply, inner_neg_left, neg_add] using neg_le_neg hup
    · exact dualNorm_neg_gradient_logarithmicTransform_le_one
        hpointNorm hψ_grad hψ_pos hψ_dual_bound x
  refine ⟨hpointwise, ?_, hconcave⟩
  rw [mem_barrierSubgradientClass_iff]
  intro x
  exact ⟨-∇ (logarithmicTransform ψ) x, hpointwise x⟩
