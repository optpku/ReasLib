/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import ReasLib.Analysis.InnerProductSpace.MetricProjection
public import ReasLib.Optimization.Algorithms.ProximalGradient.Dual
public import ReasLib.Optimization.Algorithms.ProximalGradient.FISTA

/-!
# Dual methods for projection onto a finite intersection

The primal point is reconstructed by adding the target point to the sum of the dual
blocks. Each dual update uses the metric projection of a shifted primal point onto
its own closed convex set. The basic method reconstructs from the current dual
blocks, and the fast method uses extrapolated blocks with the FISTA recurrence.
In a nontrivial space, the admissible parameter `L` is at least the number of sets.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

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

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : ℕ}

private abbrev FiniteIntersectionFDPGIterationState (E : Type u) (p : ℕ) :=
  (Fin p → E) × (Fin p → E) × ℝ

private def finite_intersection_fdpg_initial_state
    (y0 : Fin p → E) : FiniteIntersectionFDPGIterationState E p :=
  ⟨y0, y0, 1⟩

section

variable (C : Fin p → Set E) (hC_nonempty : ∀ i, (C i).Nonempty)
variable (hC_closed : ∀ i, IsClosed (C i)) (hC_convex : ∀ i, Convex ℝ (C i))
variable (L : DualBasedProximalGradientDualStepsizeParameter (dual_block_duplication E p) 1)
variable (d : E) (y0 : Fin p → E)

private def finite_intersection_fdpg_state_update
    (C : Fin p → Set E) (hC_nonempty : ∀ i, (C i).Nonempty)
    (hC_closed : ∀ i, IsClosed (C i)) (hC_convex : ∀ i, Convex ℝ (C i))
    (L : DualBasedProximalGradientDualStepsizeParameter (dual_block_duplication E p) 1)
    (d : E)
    (state : FiniteIntersectionFDPGIterationState E p) : FiniteIntersectionFDPGIterationState E p :=
  let yNext :=
    finite_intersection_projection_dual_update
      C hC_nonempty hC_closed hC_convex L
      (finite_intersection_projection_primal_point d state.2.1) state.2.1
  let tNext := fista_momentum_update state.2.2
  ⟨yNext, fista_extrapolated_point ⟨state.1, yNext, state.2.2⟩, tNext⟩

private def finite_intersection_fdpg_state
    (C : Fin p → Set E) (hC_nonempty : ∀ i, (C i).Nonempty)
    (hC_closed : ∀ i, IsClosed (C i)) (hC_convex : ∀ i, Convex ℝ (C i))
    (L : DualBasedProximalGradientDualStepsizeParameter (dual_block_duplication E p) 1)
    (d : E) (y0 : Fin p → E) : ℕ → FiniteIntersectionFDPGIterationState E p
  | 0 => finite_intersection_fdpg_initial_state y0
  | k + 1 =>
      finite_intersection_fdpg_state_update C hC_nonempty hC_closed hC_convex L d
        (finite_intersection_fdpg_state C hC_nonempty hC_closed hC_convex L d y0 k)

private theorem finite_intersection_fdpg_state_tCur_eq
    (C : Fin p → Set E) (hC_nonempty : ∀ i, (C i).Nonempty)
    (hC_closed : ∀ i, IsClosed (C i)) (hC_convex : ∀ i, Convex ℝ (C i))
    (L : DualBasedProximalGradientDualStepsizeParameter (dual_block_duplication E p) 1)
    (d : E) (y0 : Fin p → E)
    (k : ℕ) :
    (finite_intersection_fdpg_state C hC_nonempty hC_closed hC_convex L d y0 k).2.2 =
      fista_momentum_sequence k := by
  induction k with
  | zero =>
      rfl
  | succ k ih =>
      simp [finite_intersection_fdpg_state, finite_intersection_fdpg_state_update,
        fista_momentum_sequence_succ, ih]

/-- The fast dual proximal-gradient sequence for projection onto the intersection of nonempty
closed convex sets `C₁, …, C_p` starts at `w⁰ = y⁰ = y0`. The stepsize `L` is positive and
satisfies `‖dual_block_duplication E p‖² ≤ L`, which gives `p ≤ L` when `E` is nontrivial.
For the offset `d`, the primal reconstruction is `u^k = ∑ᵢ wᵢ^k + d` and the dual step is
`yᵢ^(k+1) = wᵢ^k - (1 / L) u^k + (1 / L) P_{Cᵢ}(u^k - L wᵢ^k)`.
The extrapolation satisfies `w¹ = y¹` and
`w^(k+2) = y^(k+2) + (((t_(k+1) - 1) / t_(k+2)) • (y^(k+2) - y^(k+1)))`,
where `t₀ = 1` and `t_(k+1) = (1 + √(1 + 4 t_k^2)) / 2`. -/
@[no_expose]
def finite_intersection_fdpg_y
    : ℕ → Fin p → E :=
  fun k ↦ (finite_intersection_fdpg_state C hC_nonempty hC_closed hC_convex L d y0 k).1

/-- The finite-intersection FDPG extrapolated sequence `w^k ∈ E^p`. -/
@[no_expose]
def finite_intersection_fdpg_w
    : ℕ → Fin p → E :=
  fun k ↦ (finite_intersection_fdpg_state C hC_nonempty hC_closed hC_convex L d y0 k).2.1

/-- The finite-intersection FDPG primal sequence `u^k = ∑ᵢ wᵢ^k + d`. -/
def finite_intersection_fdpg_u
    : ℕ → E :=
  fun k ↦ finite_intersection_projection_primal_point d
    (finite_intersection_fdpg_w C hC_nonempty hC_closed hC_convex L d y0 k)

end

section

variable (C : Fin p → Set E) (hC_nonempty : ∀ i, (C i).Nonempty)
variable (hC_closed : ∀ i, IsClosed (C i)) (hC_convex : ∀ i, Convex ℝ (C i))
variable (L : DualBasedProximalGradientDualStepsizeParameter (dual_block_duplication E p) 1)
variable (d : E) (y0 : Fin p → E)

/-- The finite-intersection FDPG sequence starts from `y⁰ = y0`. -/
@[simp] theorem finite_intersection_fdpg_y_zero :
    finite_intersection_fdpg_y C hC_nonempty hC_closed hC_convex L d y0 0 = y0 := by
  rfl

/-- The finite-intersection FDPG extrapolated sequence starts from `w⁰ = y⁰ = y0`. -/
@[simp] theorem finite_intersection_fdpg_w_zero :
    finite_intersection_fdpg_w C hC_nonempty hC_closed hC_convex L d y0 0 = y0 := by
  rfl

/-- Each finite-intersection FDPG primal iterate satisfies `u^k = ∑ᵢ wᵢ^k + d`. -/
theorem finite_intersection_fdpg_u_eq (k : ℕ) :
    finite_intersection_fdpg_u C hC_nonempty hC_closed hC_convex L d y0 k =
      (∑ i, finite_intersection_fdpg_w C hC_nonempty hC_closed hC_convex L d y0 k i) + d :=
  rfl

/-- Each successor iterate is obtained by applying the finite-intersection dual projection
step to `u^k` and `w^k`. -/
theorem finite_intersection_fdpg_y_succ (k : ℕ) :
    finite_intersection_fdpg_y C hC_nonempty hC_closed hC_convex L d y0 (k + 1) =
      finite_intersection_projection_dual_update
        C hC_nonempty hC_closed hC_convex L
        (finite_intersection_fdpg_u C hC_nonempty hC_closed hC_convex L d y0 k)
        (finite_intersection_fdpg_w C hC_nonempty hC_closed hC_convex L d y0 k) := by
  rfl

/-- For each coordinate `i`, the successor iterate `yᵢ^(k+1)` is given by the FDPG
projection formula based on `u^k` and `wᵢ^k`. -/
theorem finite_intersection_fdpg_y_succ_apply (k : ℕ) (i : Fin p) :
    finite_intersection_fdpg_y C hC_nonempty hC_closed hC_convex L d y0 (k + 1) i =
      finite_intersection_fdpg_w C hC_nonempty hC_closed hC_convex L d y0 k i -
        (1 / L : ℝ) • finite_intersection_fdpg_u C hC_nonempty hC_closed hC_convex L d y0 k +
        (1 / L : ℝ) •
          projectionPoint (C i) (hC_nonempty i) (hC_closed i) (hC_convex i)
            (finite_intersection_fdpg_u C hC_nonempty hC_closed hC_convex L d y0 k -
              (L : ℝ) • finite_intersection_fdpg_w C hC_nonempty hC_closed hC_convex L d y0 k i) := by
  rw [finite_intersection_fdpg_y_succ, finite_intersection_projection_dual_update_apply]

/-- The first extrapolated iterate satisfies `w¹ = y¹`. -/
theorem finite_intersection_fdpg_w_one :
    finite_intersection_fdpg_w C hC_nonempty hC_closed hC_convex L d y0 1 =
      finite_intersection_fdpg_y C hC_nonempty hC_closed hC_convex L d y0 1 := by
  simp [finite_intersection_fdpg_w, finite_intersection_fdpg_y, finite_intersection_fdpg_state,
    finite_intersection_fdpg_state_update, finite_intersection_fdpg_initial_state,
    fista_extrapolated_point]

/-- For every `k`, the later extrapolated iterates satisfy the FISTA extrapolation recurrence
`w^(k+2) = y^(k+2) + (((t_(k+1) - 1) / t_(k+2)) • (y^(k+2) - y^(k+1)))`, where `t_k` is the
FISTA momentum sequence. -/
theorem finite_intersection_fdpg_w_succ_succ (k : ℕ) :
    finite_intersection_fdpg_w C hC_nonempty hC_closed hC_convex L d y0 (k + 2) =
      finite_intersection_fdpg_y C hC_nonempty hC_closed hC_convex L d y0 (k + 2) +
        ((fista_momentum_sequence (k + 1) - 1) / fista_momentum_sequence (k + 2)) •
          (finite_intersection_fdpg_y C hC_nonempty hC_closed hC_convex L d y0 (k + 2) -
            finite_intersection_fdpg_y C hC_nonempty hC_closed hC_convex L d y0 (k + 1)) := by
  simp [finite_intersection_fdpg_w, finite_intersection_fdpg_y, finite_intersection_fdpg_state,
    finite_intersection_fdpg_state_update, finite_intersection_fdpg_state_tCur_eq,
    fista_extrapolated_point, fista_momentum_sequence_succ]

end

end
