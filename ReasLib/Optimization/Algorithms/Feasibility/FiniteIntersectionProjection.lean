module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import ReasLib.Optimization.Algorithms.ProximalGradient.Dual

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

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {p : ℕ}

/-- In a nontrivial real normed space, every admissible stepsize parameter for the diagonal
duplication map at unit strong-convexity parameter satisfies `p ≤ L`. -/
theorem finite_intersection_projection_stepsize_lower_bound
    (L : DualBasedProximalGradientDualStepsizeParameter (dual_block_duplication E p) 1) :
    (p : ℝ) ≤ (L : ℝ) := by
  simpa using DualBasedProximalGradientDualStepsizeParameter.lower_bound L

end

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ}

/-- For a finite family of nonempty closed convex sets `C₁, …, C_p`, a point `d`, an
admissible positive constant parameter `L`, and an initialization `y⁰ ∈ E^p`, the dual
projection-gradient method generates dual iterates by
`y_i^(k+1) = y_i^k - (1 / L) x^k + (1 / L) P_{C_i}(x^k - L y_i^k)`,
where `x^k = ∑ i, y_i^k + d`. -/
def finite_intersection_dual_projection_gradient_method
    (C : Fin p → Set E) (hC_nonempty : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
    (hC_convex : ∀ i, Convex ℝ (C i))
    (L : DualBasedProximalGradientDualStepsizeParameter (dual_block_duplication E p) 1)
    (d : E) (y0 : Fin p → E) :
    ℕ → Fin p → E
  | 0 => y0
  | k + 1 =>
      let yk :=
        finite_intersection_dual_projection_gradient_method
          C hC_nonempty hC_closed hC_convex L d y0 k
      finite_intersection_projection_dual_update C hC_nonempty hC_closed hC_convex L
        (finite_intersection_projection_primal_point d yk) yk

/-- The primal iterate `x^k` attached to the dual projection-gradient method is the affine sum
`x^k = ∑ i, y_i^k + d` of the current dual block vector and the data point `d`. -/
def finite_intersection_dual_projection_gradient_primal_iterates
    (C : Fin p → Set E) (hC_nonempty : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
    (hC_convex : ∀ i, Convex ℝ (C i))
    (L : DualBasedProximalGradientDualStepsizeParameter (dual_block_duplication E p) 1)
    (d : E) (y0 : Fin p → E) :
    ℕ → E :=
  fun k ↦
    finite_intersection_projection_primal_point d
      (finite_intersection_dual_projection_gradient_method
        C hC_nonempty hC_closed hC_convex L d y0 k)

section

variable (C : Fin p → Set E) (hC_nonempty : ∀ i, (C i).Nonempty) (hC_closed : ∀ i, IsClosed (C i))
variable (hC_convex : ∀ i, Convex ℝ (C i))
variable (L : DualBasedProximalGradientDualStepsizeParameter (dual_block_duplication E p) 1)
variable (d : E) (y0 : Fin p → E)

/-- The dual projection-gradient sequence starts at the prescribed initialization `y⁰`. -/
@[simp] theorem finite_intersection_dual_projection_gradient_method_zero :
    finite_intersection_dual_projection_gradient_method
      C hC_nonempty hC_closed hC_convex L d y0 0 = y0 :=
  rfl

/-- The primal iterates are the affine reconstruction of the current dual iterate. -/
theorem finite_intersection_dual_projection_gradient_primal_iterates_eq (k : ℕ) :
    finite_intersection_dual_projection_gradient_primal_iterates
      C hC_nonempty hC_closed hC_convex L d y0 k =
      finite_intersection_projection_primal_point d
        (finite_intersection_dual_projection_gradient_method
          C hC_nonempty hC_closed hC_convex L d y0 k) :=
  rfl

/-- Each successor dual iterate is the projection-gradient update of the current primal
and dual iterates. -/
theorem finite_intersection_dual_projection_gradient_method_succ (k : ℕ) :
    finite_intersection_dual_projection_gradient_method
      C hC_nonempty hC_closed hC_convex L d y0 (k + 1) =
      finite_intersection_projection_dual_update C hC_nonempty hC_closed hC_convex L
        (finite_intersection_dual_projection_gradient_primal_iterates
          C hC_nonempty hC_closed hC_convex L d y0 k)
        (finite_intersection_dual_projection_gradient_method
          C hC_nonempty hC_closed hC_convex L d y0 k) := by
  rfl

end

end
