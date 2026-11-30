module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Geometry.Convex.Cone.Hull
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace PointedCone

open scoped Pointwise in
/-- In a real inner-product space, the pointed cone hull of the closed ball with center
`c` and radius `‖c‖` consists of the vectors with strictly positive inner product
with `c`, together with the origin. -/
theorem hull_closedBall_eq_halfspace_or_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : E) :
    (PointedCone.hull ℝ (Metric.closedBall c ‖c‖) : Set E) =
      {x : E | 0 < inner ℝ c x} ∪ ({0} : Set E) := by
  have mem_ball {x : E} : x ∈ Metric.closedBall c ‖c‖ ↔
      ‖x‖ ^ 2 ≤ 2 * inner ℝ c x := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sub_sq_real, real_inner_comm c x]
    constructor <;> intro h <;> linarith
  ext y
  rw [mem_hull_of_convex_iff (convex_closedBall c ‖c‖)]
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨r, hr, hy⟩)
    · exact Or.inr rfl
    · obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.mp hy
      by_cases hx₀ : x = 0
      · exact Or.inr (by simp [hx₀])
      · have hxpos : 0 < inner ℝ c x := by
          have hbound := mem_ball.mp hx
          have hsq := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
          linarith
        exact Or.inl (by rw [real_inner_smul_right]; exact mul_pos hr hxpos)
  · rintro (hy | rfl)
    · have hy₀ : y ≠ 0 := by
        rintro rfl
        simp at hy
      have hnorm : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy₀)
      let a : ℝ := inner ℝ c y / ‖y‖ ^ 2
      have ha : 0 < a := div_pos hy hnorm
      have ha_mul : a * ‖y‖ ^ 2 = inner ℝ c y := div_mul_cancel₀ _ hnorm.ne'
      have hmem : a • y ∈ Metric.closedBall c ‖c‖ := by
        apply mem_ball.mpr
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, real_inner_smul_right]
        calc
          (a * ‖y‖) ^ 2 = a * (a * ‖y‖ ^ 2) := by ring
          _ = a * inner ℝ c y := by rw [ha_mul]
          _ ≤ 2 * (a * inner ℝ c y) := by linarith [mul_nonneg ha.le hy.le]
      refine Or.inr ⟨a⁻¹, inv_pos.mpr ha, Set.mem_smul_set.mpr ⟨a • y, hmem, ?_⟩⟩
      rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    · exact Or.inl rfl

/-- The pointed cone hull of the closed Euclidean unit disk centered at `(1, 0)`
consists of the points with strictly positive first coordinate, together with the origin. -/
theorem hull_closedBall_single_eq :
    (PointedCone.hull ℝ
      (Metric.closedBall (PiLp.single 2 (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 1) :
        Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0} ∪ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
  simpa [PiLp.norm_single, EuclideanSpace.inner_single_left] using
    hull_closedBall_eq_halfspace_or_zero
      (PiLp.single 2 (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2))

end PointedCone
