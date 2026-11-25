module

public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith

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

/-- Every Euclidean subgradient gives a quadratic lower support bound with modulus σ at each
point of the effective domain. -/
def quadraticLowerBound (f : E → EReal) (σ : ℝ) : Prop :=
  ∀ x : E, ∀ g ∈ euclideanSubdifferential f x, ∀ y ∈ effective_domain f,
    f y ≥ f x + ((inner ℝ g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal)

/-- Euclidean quadratic lower support is equivalent to its pointwise inner-product inequality. -/
theorem quadraticLowerBound_iff
    {f : E → EReal} {σ : ℝ} :
    quadraticLowerBound f σ ↔
      ∀ x : E, ∀ g ∈ euclideanSubdifferential f x, ∀ y ∈ effective_domain f,
        f y ≥ f x + ((inner ℝ g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  -- This clause is definitionally the displayed Euclidean quadratic support inequality.
  rfl

/-- In finite dimension, each algebraic subgradient is represented by a Euclidean subgradient
whose inner product agrees with the functional on every vector. -/
lemma exists_subgradient_of_mem_dual
    [FiniteDimensional ℝ E] {f : E → EReal} {x : E} {g : Module.Dual ℝ E}
    (hg : g ∈ ∂f(x)) :
    ∃ w ∈ euclideanSubdifferential f x, ∀ u : E, g u = inner ℝ w u := by
  -- Choose the Riesz vector representing the owner dual witness in the continuous-dual model.
  let gcont : StrongDual ℝ E := LinearMap.toContinuousLinearMap g
  rcases (InnerProductSpace.toDual ℝ E).surjective gcont with
    ⟨w, hw⟩
  refine ⟨w, ?_, ?_⟩
  · -- Rewrite Euclidean membership to the owner subdifferential and recover the original witness.
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential]
    have hw_dual : (((InnerProductSpace.toDualMap ℝ E w : StrongDual ℝ E) : Module.Dual ℝ E)) = g := by
      ext u
      have hu := congrArg (fun h : StrongDual ℝ E ↦ h u) hw
      simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using! hu
    simpa [hw_dual] using hg
  · -- The chosen Riesz vector reproduces the same pairing as the owner functional at each test
    -- vector.
    intro u
    have hu := congrArg (fun h : StrongDual ℝ E ↦ h u) hw
    simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply,
      InnerProductSpace.toDualMap_apply_apply] using! hu.symm

/-- Quadratic lower support implies strong monotonicity of the Euclidean subdifferential
for a function that never takes the value ⊥. -/
lemma strongMonotone_of_quadraticLowerBound
    {f : E → EReal} {σ : ℝ} (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hquad : quadraticLowerBound f σ) :
    euclidean_subdifferential_strong_monotonicity f σ := by
  intro x y gₓ hgₓ gᵧ hgᵧ
  -- Recover the owner-domain memberships of the two base points from the Euclidean witnesses.
  have hgₓ_owner :
      (((InnerProductSpace.toDualMap ℝ E gₓ : StrongDual ℝ E) : Module.Dual ℝ E)) ∈ ∂ f(x) := by
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential] at hgₓ
    exact hgₓ
  have hgᵧ_owner :
      (((InnerProductSpace.toDualMap ℝ E gᵧ : StrongDual ℝ E) : Module.Dual ℝ E)) ∈ ∂ f(y) := by
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential] at hgᵧ
    exact hgᵧ
  have hx : x ∈ effective_domain f := (mem_subdifferential.mp hgₓ_owner).1
  have hy : y ∈ effective_domain f := (mem_subdifferential.mp hgᵧ_owner).1
  have hxy :
      f y ≥
        f x + ((inner ℝ gₓ (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal) :=
    hquad x gₓ hgₓ y hy
  have hyx :
      f x ≥
        f y + ((inner ℝ gᵧ (x - y) + (σ / 2) * ‖x - y‖ ^ (2 : ℕ) : EReal) : EReal) :=
    hquad y gᵧ hgᵧ x hx
  have hfx :
      f x = ((((f x).toReal : ℝ)) : EReal) := by
    exact (EReal.coe_toReal (ne_of_lt hx) (h_ne_bot x)).symm
  have hfy :
      f y = ((((f y).toReal : ℝ)) : EReal) := by
    exact (EReal.coe_toReal (ne_of_lt hy) (h_ne_bot y)).symm
  have hxy_real :
      inner ℝ gₓ (y - x) + (σ / 2) * ‖x - y‖ ^ (2 : ℕ) ≤ (f y).toReal - (f x).toReal := by
    rw [ge_iff_le, hfx, hfy] at hxy
    have hxy_real' :
        (f x).toReal + (inner ℝ gₓ (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ)) ≤ (f y).toReal := by
      exact_mod_cast hxy
    have hxy_real'' :
        inner ℝ gₓ (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) ≤ (f y).toReal - (f x).toReal := by
      linarith
    simpa [norm_sub_rev] using hxy_real''
  have hyx_real :
      inner ℝ gᵧ (x - y) + (σ / 2) * ‖x - y‖ ^ (2 : ℕ) ≤ (f x).toReal - (f y).toReal := by
    rw [ge_iff_le, hfx, hfy] at hyx
    have hyx_realE :
        (((f y).toReal + (inner ℝ gᵧ (x - y) + (σ / 2) * ‖x - y‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤
          (((f x).toReal : ℝ) : EReal) := by
      simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using! hyx
    have hyx_real' :
        (f y).toReal + (inner ℝ gᵧ (x - y) + (σ / 2) * ‖x - y‖ ^ (2 : ℕ)) ≤ (f x).toReal := by
      exact_mod_cast hyx_realE
    linarith
  -- Rewrite the directional pairing so both inequalities use the same vector `x - y`.
  have hxy_shift :
      (σ / 2) * ‖x - y‖ ^ (2 : ℕ) ≤
        (f y).toReal - (f x).toReal + inner ℝ gₓ (x - y) := by
    have hgₓ_neg : inner ℝ gₓ (y - x) = -inner ℝ gₓ (x - y) := by
      rw [show y - x = -(x - y) by abel, inner_neg_right]
    rw [hgₓ_neg] at hxy_real
    linarith
  have hyx_shift :
      (σ / 2) * ‖x - y‖ ^ (2 : ℕ) ≤
        (f x).toReal - (f y).toReal - inner ℝ gᵧ (x - y) := by
    linarith
  -- After the function-value terms cancel, the remaining inequality is exactly strong
  -- monotonicity of the Euclidean subdifferential.
  have hpairing :
      σ * ‖x - y‖ ^ (2 : ℕ) ≤ inner ℝ gₓ (x - y) - inner ℝ gᵧ (x - y) := by
    linarith
  have hpairing' :
      σ * ‖x - y‖ ^ (2 : ℕ) ≤ inner ℝ (gₓ - gᵧ) (x - y) := by
    rw [inner_sub_left]
    linarith
  exact hpairing'

end StrongMonotonicity

end Euclidean

end
