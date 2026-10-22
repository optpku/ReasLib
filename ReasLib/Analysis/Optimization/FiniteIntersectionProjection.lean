module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import ReasLib.Analysis.InnerProductSpace.MetricProjection

@[expose] public section

open scoped BigOperators

noncomputable section

universe u

section

variable {E : Type u} [AddCommMonoid E] {p : ℕ}

/-- The affine primal reconstruction of a finite family `y` with offset `d` is
`(∑ i, y i) + d`. -/
def finite_intersection_projection_primal_point
    (d : E) (y : Fin p → E) : E :=
  (∑ i, y i) + d

/-- The affine primal reconstruction equals the sum of its components plus the offset. -/
@[simp] theorem finite_intersection_projection_primal_point_eq
    (d : E) (y : Fin p → E) :
    finite_intersection_projection_primal_point d y = (∑ i, y i) + d :=
  rfl

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ}

/-- For a finite family of nonempty closed convex sets and a positive parameter `L`, the dual
projection-gradient update has coordinates
`y i - (1 / L) • x + (1 / L) • projectionPoint (C i) (x - L • y i)`. -/
def finite_intersection_projection_dual_update
    (C : Fin p → Set E) (hC_nonempty : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
    (hC_convex : ∀ i, Convex ℝ (C i)) (L : Set.Ioi (0 : ℝ)) (x : E) (y : Fin p → E) :
    Fin p → E :=
  fun i ↦
    y i - (1 / L : ℝ) • x +
      (1 / L : ℝ) •
        projectionPoint (C i) (hC_nonempty i) (hC_closed i) (hC_convex i)
          (x - (L : ℝ) • y i)

/-- Each coordinate of the dual projection-gradient update is the current coordinate minus the
scaled primal point plus the scaled projection of `x - L • y i` onto its component set. -/
@[simp] theorem finite_intersection_projection_dual_update_apply
    (C : Fin p → Set E) (hC_nonempty : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
    (hC_convex : ∀ i, Convex ℝ (C i)) (L : Set.Ioi (0 : ℝ)) (x : E) (y : Fin p → E) (i : Fin p) :
    finite_intersection_projection_dual_update C hC_nonempty hC_closed hC_convex L x y i =
      y i - (1 / L : ℝ) • x +
        (1 / L : ℝ) •
          projectionPoint (C i) (hC_nonempty i) (hC_closed i) (hC_convex i)
            (x - (L : ℝ) • y i) :=
  rfl

end
