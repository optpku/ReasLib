/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StrongDualSubdifferential
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith
public import ReasLib.Analysis.InnerProductSpace.AlgebraicDual
public import ReasLib.Analysis.Convex.SubdifferentialAffine
public import ReasLib.Analysis.Convex.SubdifferentialSum

/-!
# Euclidean subdifferentials

The Euclidean subdifferential represents continuous linear subgradients by vectors through
the inner product. In finite dimension, this also represents every algebraic subgradient.
The module derives firm nonexpansiveness from subgradient inequalities and strong monotonicity
from quadratic lower support bounds. At interior points of the finite domains, it gives
rules for sums and for precomposition by a negative adjoint.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 5 and 15.
-/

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

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At an effective-domain point of an extended-real function that avoids bottom, the Riesz
functional of a subgradient of its real restriction is an algebraic subgradient of the original
function. -/
lemma toDualMap_mem_subdifferential_of_toReal
    {f : E → EReal} (h_ne_bot : ∀ y, f y ≠ ⊥)
    {x v : E} (hx : x ∈ effective_domain f)
    (hv : v ∈ euclideanSubdifferentialAt (fun y ↦ (f y).toReal) x) :
    (toDualMap ℝ E v : Module.Dual ℝ E) ∈ subdifferential f x := by
  -- Rewrite the Euclidean membership into the real-valued subgradient inequality.
  rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
    mem_subdifferential, is_subgradient_at_coe_iff] at hv
  rw [mem_subdifferential, is_subgradient_at_iff_forall_mem_effective_domain]
  refine ⟨hx, ?_⟩
  intro y hy
  -- Finite values on the effective domain let the real inequality lift back to `EReal`.
  have hx_top : f x ≠ ⊤ := ne_of_lt hx
  have hy_top : f y ≠ ⊤ := ne_of_lt hy
  have hx_bot : f x ≠ ⊥ := h_ne_bot x
  have hy_bot : f y ≠ ⊥ := h_ne_bot y
  have hvy : (f y).toReal ≥ (f x).toReal + inner ℝ v (y - x) := hv y
  have hvyE :
      (((f x).toReal + inner ℝ v (y - x) : ℝ) : EReal) ≤
        (((f y).toReal : ℝ) : EReal) := by
    exact EReal.coe_le_coe (by simpa [ge_iff_le] using hvy)
  simpa [InnerProductSpace.toDualMap_apply_apply, EReal.coe_toReal hx_top hx_bot,
    EReal.coe_toReal hy_top hy_bot, EReal.coe_add, ge_iff_le] using hvyE

end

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

section

open InnerProductSpace (toDualMap)
open scoped Pointwise

universe v

/-- The Riesz representing vector of an algebraic subgradient lies in the Euclidean
subdifferential at the same point. -/
lemma dual_to_vector_mem_euclideanSubdifferential_of_mem_subdifferential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} {x : E} {g : Module.Dual ℝ E}
    (hg : g ∈ subdifferential f x) :
    dual_to_vector g ∈ euclideanSubdifferential f x := by
  -- Rewrite Euclidean membership to owner-side membership and recover the original dual witness.
  rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential]
  simpa [toDualMap_dual_to_vector] using hg

/-- Zero belongs to the Euclidean subdifferential exactly when zero belongs to the algebraic
subdifferential. -/
lemma zero_mem_euclideanSubdifferential_iff_zero_mem_subdifferential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal) (x : E) :
    0 ∈ euclideanSubdifferential f x ↔ (0 : Module.Dual ℝ E) ∈ subdifferential f x := by
  -- Rewrite Euclidean membership through the Riesz map and the strong-dual bridge.
  rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential]
  simp

/-- In a finite-dimensional real inner-product space, the Euclidean subdifferential is the
image of the algebraic subdifferential under the inverse Fréchet–Riesz identification. -/
theorem Euclidean.subdifferential_eq_image_dual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal) (x : E) :
    euclideanSubdifferential f x = dual_to_vector '' subdifferential f x := by
  ext z
  constructor
  · intro hz
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential] at hz
    refine ⟨(toDualMap ℝ E z : Module.Dual ℝ E), hz, ?_⟩
    apply (toDualMap ℝ E).injective
    ext w
    exact LinearMap.congr_fun (toDualMap_dual_to_vector (toDualMap ℝ E z)) w
  · rintro ⟨g, hg, rfl⟩
    exact dual_to_vector_mem_euclideanSubdifferential_of_mem_subdifferential hg

variable {X : Type u} {Y : Type v}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- At an interior finite-domain point of a convex function, precomposition by the negative
adjoint of `L` maps the Euclidean subdifferential by `-L`. -/
lemma euclideanSubdifferential_precompose_neg_adjoint_eq_image
    (f : X → EReal) (L : X →ₗ[ℝ] Y) (y : Y)
    (hconvex : is_convex_function f)
    (hy : -L.adjoint y ∈ interior (finite_domain f)) :
    euclideanSubdifferential (fun y' : Y ↦ f (-L.adjoint y')) y =
      (-L) '' euclideanSubdifferential f (-L.adjoint y) := by
  -- Apply the owner affine rule first, then transport its witnesses through the Riesz map.
  have hprecompose :
      subdifferential (fun y' : Y ↦ f (-L.adjoint y')) y =
        (-L.adjoint).dualMap '' subdifferential f (-L.adjoint y) := by
    simpa using
      (subdifferential_precompose_affineMap_eq
        (f := f) (φ := (-L.adjoint).toAffineMap) (x := y) hconvex hy)
  ext z
  constructor
  · intro hz
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential, hprecompose] at hz
    rcases hz with ⟨g, hg, hgz⟩
    refine ⟨dual_to_vector g, ?_, ?_⟩
    · -- The owner witness becomes a Euclidean subgradient at the pulled-back point.
      exact dual_to_vector_mem_euclideanSubdifferential_of_mem_subdifferential hg
    · -- Compare both vectors after applying `toDualMap`, where the affine pullback identity is
      -- already owner-side.
      apply (toDualMap ℝ Y).injective
      ext w
      exact congrArg (fun φ : Module.Dual ℝ Y ↦ φ w) <| calc
        (toDualMap ℝ Y ((-L) (dual_to_vector g)) : Module.Dual ℝ Y) =
            (-L.adjoint).dualMap (toDualMap ℝ X (dual_to_vector g)) := by
              symm
              simpa using
                (dualMap_toDualMap_eq_toDualMap_adjoint
                  (L := -L.adjoint) (y := dual_to_vector g))
        _ = (-L.adjoint).dualMap g := by rw [toDualMap_dual_to_vector]
        _ = (toDualMap ℝ Y z : Module.Dual ℝ Y) := hgz
  · rintro ⟨x, hx, rfl⟩
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential, hprecompose]
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential] at hx
    refine ⟨(toDualMap ℝ X x : Module.Dual ℝ X), hx, ?_⟩
    simpa using
      (dualMap_toDualMap_eq_toDualMap_adjoint (L := -L.adjoint) (y := x))

/-- The Euclidean subdifferential of the sum of two convex functions is the Minkowski sum of
their Euclidean subdifferentials at a point in both finite-domain interiors. -/
lemma euclideanSubdifferential_add_eq_sum_of_mem_interiors
    (f₁ f₂ : Y → EReal) (x : Y)
    (hconvex₁ : is_convex_function f₁)
    (hconvex₂ : is_convex_function f₂)
    (hx₁ : x ∈ interior (finite_domain f₁))
    (hx₂ : x ∈ interior (finite_domain f₂)) :
    euclideanSubdifferential (f₁ + f₂) x =
      euclideanSubdifferential f₁ x + euclideanSubdifferential f₂ x := by
  -- Transport the owner two-term sum rule through the Riesz representation on each witness.
  have hsum :
      subdifferential (f₁ + f₂) x =
        subdifferential f₁ x + subdifferential f₂ x := by
    simpa using
      (subdifferential_add_eq_sum_subdifferential_of_mem_interiors
        f₁ f₂ x hconvex₁ hconvex₂ hx₁ hx₂)
  ext z
  constructor
  · intro hz
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential, hsum, Set.mem_add] at hz
    rcases hz with ⟨g₁, hg₁, g₂, hg₂, hgz⟩
    refine ⟨dual_to_vector g₁, ?_, dual_to_vector g₂, ?_, ?_⟩
    · -- Each owner witness becomes a Euclidean witness for the corresponding summand.
      exact dual_to_vector_mem_euclideanSubdifferential_of_mem_subdifferential hg₁
    · exact dual_to_vector_mem_euclideanSubdifferential_of_mem_subdifferential hg₂
    · -- Compare sums after applying `toDualMap`, where addition is linear.
      apply (toDualMap ℝ Y).injective
      ext w
      exact congrArg (fun φ : Module.Dual ℝ Y ↦ φ w) <| calc
        ((toDualMap ℝ Y (dual_to_vector g₁ + dual_to_vector g₂) : StrongDual ℝ Y) :
            Module.Dual ℝ Y) =
            (toDualMap ℝ Y (dual_to_vector g₁) : Module.Dual ℝ Y) +
              (toDualMap ℝ Y (dual_to_vector g₂) : Module.Dual ℝ Y) := by
                simp
        _ = g₁ + g₂ := by rw [toDualMap_dual_to_vector, toDualMap_dual_to_vector]
        _ = (toDualMap ℝ Y z : Module.Dual ℝ Y) := hgz
  · rw [Set.mem_add]
    rintro ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential, hsum, Set.mem_add]
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential] at hz₁ hz₂
    refine ⟨(toDualMap ℝ Y z₁ : Module.Dual ℝ Y), hz₁,
      (toDualMap ℝ Y z₂ : Module.Dual ℝ Y), hz₂, ?_⟩
    ext w
    simp

end

end
