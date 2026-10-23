module

public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

universe u

section

open InnerProductSpace (toDualMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The vector subdifferential in a real inner product space is the inverse image of the
continuous-dual subdifferential along the Riesz map. -/
abbrev euclideanSubdifferential (f : E → EReal) (x : E) : Set E :=
  (toDualMap ℝ E) ⁻¹' strongDualSubdifferential f x

/-- A vector belongs to the vector subdifferential exactly when its Riesz functional belongs
to the continuous-dual subdifferential. -/
@[simp] theorem mem_euclideanSubdifferential_iff
    {f : E → EReal} {x z : E} :
    z ∈ euclideanSubdifferential f x ↔
      toDualMap ℝ E z ∈ strongDualSubdifferential f x :=
  Iff.rfl

/-- The vector subdifferential of a real-valued function is the vector subdifferential of
its pointwise coercion to the extended reals. -/
abbrev euclideanSubdifferentialAt (f : E → ℝ) (x : E) : Set E :=
  euclideanSubdifferential (fun y ↦ (f y : EReal)) x

/-- A vector belongs to the subdifferential of a real-valued function exactly when its
Riesz functional belongs to the continuous-dual subdifferential of that function. -/
@[simp] theorem mem_euclideanSubdifferentialAt_iff
    {f : E → ℝ} {x z : E} :
    z ∈ euclideanSubdifferentialAt f x ↔
      toDualMap ℝ E z ∈ subdifferentialAt f x :=
  mem_euclideanSubdifferential_iff

/-- If two residual Riesz functionals are subgradients at points with values different from
bottom, the points satisfy the firm nonexpansive inner-product inequality. -/
theorem toDualMap_sub_mem_strongDualSubdifferential_firmly_nonexpansive
    (f : E → EReal)
    (x y u v : E)
    (hx : toDualMap ℝ E (x - u) ∈ strongDualSubdifferential f u)
    (hy : toDualMap ℝ E (y - v) ∈ strongDualSubdifferential f v)
    (hfu_bot : f u ≠ ⊥) (hfv_bot : f v ≠ ⊥) :
    inner ℝ (x - y) (u - v) ≥ ‖u - v‖ ^ (2 : ℕ) := by
  -- First apply the owner-level monotonicity theorem to the two Riesz representatives.
  have hmono :=
    strongDualSubdifferential_mono (f := f) u v hx hy hfu_bot hfv_bot
  -- Then rewrite the dual pairing as the desired inner-product expression.
  have hrewrite :
      (toDualMap ℝ E (x - u) - toDualMap ℝ E (y - v)) (u - v) =
        inner ℝ (x - y) (u - v) - ‖u - v‖ ^ (2 : ℕ) := by
    change inner ℝ (x - u) (u - v) - inner ℝ (y - v) (u - v) =
      inner ℝ (x - y) (u - v) - ‖u - v‖ ^ (2 : ℕ)
    rw [inner_sub_left, inner_sub_left, inner_sub_left]
    have huv :
        inner ℝ u (u - v) - inner ℝ v (u - v) = ‖u - v‖ ^ (2 : ℕ) := by
      calc
        inner ℝ u (u - v) - inner ℝ v (u - v) = inner ℝ (u - v) (u - v) := by
          rw [← inner_sub_left]
        _ = ‖u - v‖ ^ (2 : ℕ) := by
          rw [real_inner_self_eq_norm_sq]
    linarith
  have hgoal : 0 ≤ inner ℝ (x - y) (u - v) - ‖u - v‖ ^ (2 : ℕ) := by
    rw [← hrewrite]
    exact hmono
  linarith

namespace Euclidean

section StrongMonotonicity

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Euclidean subdifferential is strongly monotone with modulus `σ` when its
values satisfy the corresponding quadratic pairing inequality. -/
public def euclidean_subdifferential_strong_monotonicity (f : E → EReal) (σ : ℝ) : Prop :=
  ∀ x y : E, ∀ gₓ ∈ euclideanSubdifferential f x, ∀ gᵧ ∈ euclideanSubdifferential f y,
    σ * ‖x - y‖ ^ (2 : ℕ) ≤ inner ℝ (gₓ - gᵧ) (x - y)

/-- Unfolding Euclidean strong monotonicity gives the defining pairing inequality. -/
@[simp] public theorem euclidean_subdifferential_strong_monotonicity_iff
    {f : E → EReal} {σ : ℝ} :
    euclidean_subdifferential_strong_monotonicity f σ ↔
      ∀ x y : E, ∀ gₓ ∈ euclideanSubdifferential f x, ∀ gᵧ ∈ euclideanSubdifferential f y,
        σ * ‖x - y‖ ^ (2 : ℕ) ≤ inner ℝ (gₓ - gᵧ) (x - y) :=
  Iff.rfl

end StrongMonotonicity

end Euclidean

end
