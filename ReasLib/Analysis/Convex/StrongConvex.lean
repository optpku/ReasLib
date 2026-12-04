/-
Copyright (c) 2023 Chenyi Li, Ziyu Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang
-/
module

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.TFAE
import Mathlib.Analysis.Calculus.TangentCone.Real
import ReasLib.Analysis.Convex.GradientMonotonicity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Data.List.TFAE
public import ReasLib.Analysis.Convex.FirstOrder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Strong convexity through quadratic shifts and derivatives

The parameter is any real number. The derivative interfaces do not require
completeness, a gradient representative, or convexity of the unshifted function.
-/
public section
noncomputable section
open Set InnerProductSpace

section AddConvexOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Q : Set E} {f g : E → ℝ} {μ : ℝ}

/-- Adding a convex function to a strongly convex function preserves the latter's strong-convexity
modulus on the common domain. -/
lemma StrongConvexOn.add_convexOn
    (hg : StrongConvexOn Q μ g) (hf : ConvexOn ℝ Q f) :
    StrongConvexOn Q μ (f + g) := by
  simpa [StrongConvexOn] using hf.uniformConvexOn_zero.add hg

end AddConvexOn

section FixedModulus

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Q : Set E} {μ : ℝ} {f : E → ℝ}

/-- The set of real-valued functions on a real normed space that are strongly convex on `Q`
with the fixed modulus `μ`, which must be strictly positive for membership. -/
@[expose] def S0On (μ : ℝ) (Q : Set E) : Set (E → ℝ) :=
  setOf (fun f ↦ 0 < μ ∧ StrongConvexOn Q μ f)

scoped[StrongConvex] notation "𝒮^0_" μ "(" Q ")" => S0On μ Q

open scoped StrongConvex

/-- Membership in `𝒮^0_μ(Q)` is equivalent to positivity of `μ` and strong convexity on `Q`
with modulus `μ`. -/
@[simp] theorem mem_S0On_iff :
    f ∈ 𝒮^0_μ(Q) ↔ 0 < μ ∧ StrongConvexOn Q μ f :=
  Iff.rfl

namespace StrongConvexOnClass

/-- Membership in `𝒮^0_μ(Q)` forces positivity of the fixed strong-convexity modulus. -/
theorem mu_pos (hf : f ∈ 𝒮^0_μ(Q)) :
    0 < μ :=
  hf.1

/-- A member of `𝒮^0_μ(Q)` is strongly convex on `Q` with modulus `μ`. -/
theorem strongConvexOn (hf : f ∈ 𝒮^0_μ(Q)) :
    StrongConvexOn Q μ f :=
  hf.2

end StrongConvexOnClass

namespace StrongConvexOn

/-- Strong convexity on `Q` with positive modulus `μ` gives membership in `𝒮^0_μ(Q)`. -/
theorem mem_S0On (hμ : 0 < μ) (hf : StrongConvexOn Q μ f) :
    f ∈ 𝒮^0_μ(Q) :=
  ⟨hμ, hf⟩

end StrongConvexOn

end FixedModulus

/-- A real objective is smoothly strongly convex when it has a positive strong-convexity
modulus, is continuously differentiable, and has a globally Lipschitz derivative. -/
@[expose] def IsSmoothStronglyConvex {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) : Prop :=
  ∃ μ : ℝ, ∃ L : NNReal, 0 < μ ∧ StrongConvexOn Set.univ μ f ∧
    ContDiff ℝ 1 f ∧ LipschitzWith L (fderiv ℝ f)

/-- Smooth strong convexity exposes its modulus and derivative Lipschitz constant. -/
theorem isSmoothStronglyConvex_iff {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} :
    IsSmoothStronglyConvex f ↔
      ∃ μ : ℝ, ∃ L : NNReal, 0 < μ ∧ StrongConvexOn Set.univ μ f ∧
        ContDiff ℝ 1 f ∧ LipschitzWith L (fderiv ℝ f) := by
  rfl

section Normed

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {μ : ℝ} {Q : Set X} {f : X → ℝ}

/-- On a convex set `Q` in a real normed space, `StrongConvexOn Q μ f` is equivalent
to the single-weight quadratic Jensen inequality for weights in `[0, 1]`. -/
theorem strongConvexOn_iff_quadratic_jensen_bound
    (hQ : Convex ℝ Q) :
    StrongConvexOn Q μ f ↔
      ∀ ⦃x y : X⦄ (_ : x ∈ Q) (_ : y ∈ Q) ⦃α : ℝ⦄ (_ : α ∈ Set.Icc (0 : ℝ) 1),
        f (α • x + (1 - α) • y) + α * (1 - α) * (μ / 2) * ‖x - y‖ ^ (2 : ℕ) ≤
          α * f x + (1 - α) * f y := by
  constructor
  · intro hf x y hx hy α hα
    have hα' : 0 ≤ α := hα.1
    have hβ : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    have hab : α + (1 - α) = 1 := by ring
    simpa [le_sub_iff_add_le, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
      hf.2 hx hy hα' hβ hab
  · intro h
    refine ⟨hQ, ?_⟩
    intro x hx y hy a b ha hb hab
    have haIcc : a ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨ha, ?_⟩
      linarith
    have hb_eq : b = 1 - a := by
      linarith
    simpa [hb_eq, le_sub_iff_add_le, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
      h hx hy haIcc

/-- A real-valued function `f` on a real normed space is strongly convex on `Q` with some
strictly positive modulus if and only if `Q` is convex and `f` satisfies the quadratic
Jensen upper bound on every segment in `Q` for some strictly positive modulus. -/
theorem exists_pos_strongConvexOn_iff_quadratic_jensen_bound :
    (∃ μ > 0, StrongConvexOn Q μ f) ↔
      Convex ℝ Q ∧
        ∃ μ > 0,
          ∀ x ∈ Q, ∀ y ∈ Q, ∀ α ∈ Set.Icc (0 : ℝ) 1,
            f (α • x + (1 - α) • y) ≤
              α * f x + (1 - α) * f y -
                (μ / 2) * α * (1 - α) * ‖x - y‖ ^ (2 : ℕ) := by
  constructor
  · rintro ⟨μ, hμ, hf⟩
    refine ⟨hf.1, μ, hμ, ?_⟩
    intro x hx y hy α hα
    simpa [le_sub_iff_add_le, mul_assoc, mul_left_comm, mul_comm] using
      (strongConvexOn_iff_quadratic_jensen_bound hf.1).mp hf hx hy hα
  · rintro ⟨hQ, μ, hμ, hbound⟩
    refine ⟨μ, hμ, ?_⟩
    refine (strongConvexOn_iff_quadratic_jensen_bound hQ).mpr ?_
    intro x y hx hy α hα
    simpa [le_sub_iff_add_le, mul_assoc, mul_left_comm, mul_comm] using
      hbound x hx y hy α hα

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Strong convexity of `f` on `S` with some strictly positive modulus `c` is equivalent to
uniform convexity of `f` on `S` with quadratic modulus `r ↦ (c / 2) * r ^ 2` for some `c > 0`. -/
theorem exists_pos_strongConvexOn_iff_uniformConvexOn (S : Set E) (f : E → ℝ) :
    (∃ c > 0, StrongConvexOn S c f) ↔
      ∃ c > 0, UniformConvexOn S (fun r ↦ c / 2 * r ^ (2 : ℕ)) f := by
  rfl

/-- Strong concavity of `f` on `S` with some strictly positive modulus `c` is equivalent to
uniform concavity of `f` on `S` with quadratic modulus `r ↦ (c / 2) * r ^ 2` for some `c > 0`. -/
theorem exists_pos_strongConcaveOn_iff_uniformConcaveOn (S : Set E) (f : E → ℝ) :
    (∃ c > 0, StrongConcaveOn S c f) ↔
      ∃ c > 0, UniformConcaveOn S (fun r ↦ c / 2 * r ^ (2 : ℕ)) f := by
  rfl

end Normed

section InnerProduct

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {μ : ℝ} {Q : Set E} {f : E → ℝ}

/-- The quadratic term `x ↦ (μ / 2) * ‖x‖²` has gradient `μ • x`. -/
private theorem shifted_quadratic_hasFDerivAt (x : E) :
    HasFDerivAt (fun u : E ↦ μ / 2 * ‖u‖ ^ (2 : ℕ))
      (InnerProductSpace.toDual ℝ E (μ • x)) x := by
  -- Compute the Fréchet derivative of the squared norm and scale it by `μ / 2`.
  have hsmul :
      HasFDerivAt (fun u : E ↦ μ / 2 * ‖u‖ ^ (2 : ℕ))
        (((μ / 2) • (2 • innerSL ℝ x)) : E →L[ℝ] ℝ) x := by
    exact (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (μ / 2)
  have hlin :
      (((μ / 2) • (2 • innerSL ℝ x)) : E →L[ℝ] ℝ) =
        InnerProductSpace.toDual ℝ E (μ • x) := by
    ext u
    simp [InnerProductSpace.toDual_apply_apply, two_smul]
    ring
  exact hlin ▸ hsmul

/-- The shifted function `x ↦ f x - (μ / 2) * ‖x‖²` stays
within-set differentiable on `Q`. -/
private theorem shifted_function_differentiableOn
    (hf_diff : DifferentiableOn ℝ f Q) :
    DifferentiableOn ℝ (fun u : E ↦ f u - μ / 2 * ‖u‖ ^ (2 : ℕ)) Q := by
  intro x hx
  -- Subtract the explicit quadratic term from the given differentiable function.
  refine (hf_diff x hx).sub ?_
  exact (shifted_quadratic_hasFDerivAt (μ := μ) x).differentiableAt.differentiableWithinAt

/-- Along a chord of a convex set, subtracting `(μ / 2) * ‖·‖²` changes the
within-gradient pairing in direction `y - x` by `-μ * inner ℝ x (y - x)`. -/
private theorem inner_gradientWithin_shifted_sub
    (hQ : Convex ℝ Q) (hf_diff : DifferentiableOn ℝ f Q)
    {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    inner ℝ (gradientWithin (fun u : E ↦ f u - μ / 2 * ‖u‖ ^ (2 : ℕ)) Q x) (y - x)
      = inner ℝ (gradientWithin f Q x) (y - x) - μ * inner ℝ x (y - x) := by
  let seg : ℝ → E := AffineMap.lineMap x y
  let shifted : E → ℝ := fun u : E ↦ f u - μ / 2 * ‖u‖ ^ (2 : ℕ)
  have hseg_maps : Set.MapsTo seg (Set.Icc (0 : ℝ) 1) Q := hQ.mapsTo_lineMap hx hy
  have hshifted_fderiv :
      HasFDerivWithinAt shifted
        (InnerProductSpace.toDual ℝ E (gradientWithin shifted Q x)) Q x :=
    ((shifted_function_differentiableOn (μ := μ) hf_diff x hx).hasGradientWithinAt).hasFDerivWithinAt
  have hseg_grad_shifted :
      HasDerivWithinAt (fun t : ℝ ↦ shifted (seg t))
        (inner ℝ (gradientWithin shifted Q x) (y - x)) (Set.Icc (0 : ℝ) 1) 0 := by
    -- Differentiate the shifted function along the segment from `x` to `y` at `t = 0`.
    exact
      hshifted_fderiv.comp_hasDerivWithinAt_of_eq (0 : ℝ)
        AffineMap.hasDerivWithinAt_lineMap hseg_maps
        (AffineMap.lineMap_apply_zero x y).symm
  have hf_fderiv :
      HasFDerivWithinAt f (InnerProductSpace.toDual ℝ E (gradientWithin f Q x)) Q x :=
    ((hf_diff x hx).hasGradientWithinAt).hasFDerivWithinAt
  have hseg_grad_f :
      HasDerivWithinAt (fun t : ℝ ↦ f (seg t))
        (inner ℝ (gradientWithin f Q x) (y - x)) (Set.Icc (0 : ℝ) 1) 0 := by
    -- The same segment derivative for `f` is the gradient pairing with `y - x`.
    exact
      hf_fderiv.comp_hasDerivWithinAt_of_eq (0 : ℝ)
        AffineMap.hasDerivWithinAt_lineMap hseg_maps
        (AffineMap.lineMap_apply_zero x y).symm
  have hseg_grad_quad :
      HasDerivWithinAt (fun t : ℝ ↦ μ / 2 * ‖seg t‖ ^ (2 : ℕ))
        (μ * inner ℝ x (y - x)) (Set.Icc (0 : ℝ) 1) 0 := by
    -- The quadratic shift contributes exactly `μ * ⟪x, y - x⟫` along the same segment.
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply, real_inner_smul_left] using
      (shifted_quadratic_hasFDerivAt (μ := μ) x).comp_hasDerivWithinAt_of_eq (0 : ℝ)
        AffineMap.hasDerivWithinAt_lineMap
        (AffineMap.lineMap_apply_zero x y).symm
  have hseg_grad_shifted_formula :
      HasDerivWithinAt (fun t : ℝ ↦ shifted (seg t))
        (inner ℝ (gradientWithin f Q x) (y - x) - μ * inner ℝ x (y - x)) (Set.Icc (0 : ℝ) 1) 0 := by
    -- Subtract the quadratic segment derivative from the derivative of `f ∘ seg`.
    exact hseg_grad_f.sub hseg_grad_quad
  have hunique :=
    hseg_grad_shifted.derivWithin
      (uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1))
  have hformula :=
    hseg_grad_shifted_formula.derivWithin
      (uniqueDiffOn_Icc_zero_one.uniqueDiffWithinAt (by simp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1))
  rw [hformula] at hunique
  exact hunique.symm

/-- For feasible points of a convex set, the within-gradient difference of the shifted objective
pairs with `x - y` as the original difference does, with `μ * ‖x - y‖²` subtracted. -/
private theorem shifted_gradient_pairing_eq
    (hQ : Convex ℝ Q) (hf_diff : DifferentiableOn ℝ f Q)
    {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    inner ℝ
        (gradientWithin (fun u : E ↦ f u - μ / 2 * ‖u‖ ^ (2 : ℕ)) Q x -
          gradientWithin (fun u : E ↦ f u - μ / 2 * ‖u‖ ^ (2 : ℕ)) Q y)
        (x - y)
      = inner ℝ (gradientWithin f Q x - gradientWithin f Q y) (x - y) - μ * ‖x - y‖ ^ (2 : ℕ) := by
  let shifted : E → ℝ := fun u : E ↦ f u - μ / 2 * ‖u‖ ^ (2 : ℕ)
  have hx_pair := inner_gradientWithin_shifted_sub (μ := μ) (f := f) hQ hf_diff hx hy
  have hy_pair := inner_gradientWithin_shifted_sub (μ := μ) (f := f) hQ hf_diff hy hx
  have hxy_neg : x - y = -(y - x) := by
    abel
  have hneg_shifted_x :
      inner ℝ (gradientWithin shifted Q x) (x - y) =
        -inner ℝ (gradientWithin shifted Q x) (y - x) := by
    rw [hxy_neg, inner_neg_right]
  have hneg_grad_x : inner ℝ (gradientWithin f Q x) (x - y) = -inner ℝ (gradientWithin f Q x) (y - x) := by
    rw [hxy_neg, inner_neg_right]
  rw [inner_sub_left]
  have hx_pair' :
      inner ℝ (gradientWithin shifted Q x) (x - y) =
        inner ℝ (gradientWithin f Q x) (x - y) + μ * inner ℝ x (y - x) := by
    -- Flip the direction in the `x`-pairing identity and simplify the sign.
    calc
      inner ℝ (gradientWithin shifted Q x) (x - y)
          = -inner ℝ (gradientWithin shifted Q x) (y - x) := hneg_shifted_x
      _ = -(inner ℝ (gradientWithin f Q x) (y - x) - μ * inner ℝ x (y - x)) := by rw [hx_pair]
      _ = inner ℝ (gradientWithin f Q x) (x - y) + μ * inner ℝ x (y - x) := by
            rw [hneg_grad_x]
            ring
  calc
    inner ℝ (gradientWithin shifted Q x) (x - y) -
        inner ℝ (gradientWithin shifted Q y) (x - y)
        = (inner ℝ (gradientWithin f Q x) (x - y) + μ * inner ℝ x (y - x)) -
            (inner ℝ (gradientWithin f Q y) (x - y) - μ * inner ℝ y (x - y)) := by
              rw [hx_pair', hy_pair]
    _ = inner ℝ (gradientWithin f Q x - gradientWithin f Q y) (x - y) +
          μ * (inner ℝ x (y - x) + inner ℝ y (x - y)) := by
            rw [inner_sub_left]
            ring
    _ = inner ℝ (gradientWithin f Q x - gradientWithin f Q y) (x - y) - μ * ‖x - y‖ ^ (2 : ℕ) := by
          have hnorm : inner ℝ x (y - x) + inner ℝ y (x - y) = -‖x - y‖ ^ (2 : ℕ) := by
            -- Expand both pairings and collect the standard norm-square identity.
            calc
              inner ℝ x (y - x) + inner ℝ y (x - y)
                  = (inner ℝ x y - ‖x‖ ^ (2 : ℕ)) +
                      (inner ℝ y x - ‖y‖ ^ (2 : ℕ)) := by
                        rw [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
                          real_inner_self_eq_norm_sq]
              _ = -(‖x‖ ^ (2 : ℕ) - 2 * inner ℝ x y + ‖y‖ ^ (2 : ℕ)) := by
                    rw [real_inner_comm]
                    ring
              _ = -‖x - y‖ ^ (2 : ℕ) := by
                    rw [norm_sub_sq_real]
          rw [hnorm]
          ring

/-- On a convex set where `f` is differentiable, within-gradient monotonicity of the
quadratically shifted objective is equivalent to `μ`-strong monotonicity of `gradientWithin f Q`. -/
private theorem gradientMonotoneOn_shifted_iff_strong_pairing
    (hQ : Convex ℝ Q) (hf_diff : DifferentiableOn ℝ f Q) :
    GradientWithinMonotoneOn Q (fun u : E ↦ f u - μ / 2 * ‖u‖ ^ (2 : ℕ)) ↔
      ∀ ⦃x y : E⦄, x ∈ Q → y ∈ Q →
        μ * ‖x - y‖ ^ (2 : ℕ) ≤ inner ℝ (gradientWithin f Q x - gradientWithin f Q y) (x - y) := by
  constructor
  · intro hmono x y hx hy
    -- Rewrite the shifted monotonicity inequality into the original strong pairing inequality.
    have hmono_xy :
        0 ≤ inner ℝ
          (gradientWithin (fun u : E ↦ f u - μ / 2 * ‖u‖ ^ (2 : ℕ)) Q x -
            gradientWithin (fun u : E ↦ f u - μ / 2 * ‖u‖ ^ (2 : ℕ)) Q y)
          (x - y) :=
      hmono hx hy
    have hrewrite := shifted_gradient_pairing_eq (μ := μ) (f := f) hQ hf_diff hx hy
    linarith
  · intro hmono x y hx hy
    -- The same rewrite turns the strong pairing bound back into ordinary monotonicity of the
    -- shifted function.
    have hstrong_xy : μ * ‖x - y‖ ^ (2 : ℕ) ≤ inner ℝ (gradientWithin f Q x - gradientWithin f Q y) (x - y) :=
      hmono hx hy
    have hrewrite := shifted_gradient_pairing_eq (μ := μ) (f := f) hQ hf_diff hx hy
    linarith

/-- A function differentiable on a convex set `Q` in a real Hilbert space is
`μ`-strongly convex on `Q` exactly when `gradientWithin f Q` is `μ`-strongly monotone. -/
-- Proof sketch: pass from strong convexity to convexity of `x ↦ f x - (μ / 2) * ‖x‖²`,
-- apply the first-order convexity characterization to that shifted function, and expand the
-- shifted gradient pairing.
theorem strongConvexOn_iff_gradient_monotone
    (hQ : Convex ℝ Q) (hf_diff : DifferentiableOn ℝ f Q) :
    StrongConvexOn Q μ f ↔
      ∀ ⦃x y : E⦄ (_ : x ∈ Q) (_ : y ∈ Q),
        μ * ‖x - y‖ ^ (2 : ℕ) ≤
          inner ℝ (gradientWithin f Q x - gradientWithin f Q y) (x - y) := by
  -- Compare the shifted and original within-gradients through their feasible chord pairings.
  calc
    StrongConvexOn Q μ f
        ↔ ConvexOn ℝ Q (fun u : E ↦ f u - μ / 2 * ‖u‖ ^ (2 : ℕ)) := by
          rw [strongConvexOn_iff_convex]
    _ ↔ GradientWithinMonotoneOn Q (fun u : E ↦ f u - μ / 2 * ‖u‖ ^ (2 : ℕ)) := by
          exact convexOn_iff_gradientWithinMonotoneOn hQ
            (shifted_function_differentiableOn (μ := μ) hf_diff)
    _ ↔ ∀ ⦃x y : E⦄ (_ : x ∈ Q) (_ : y ∈ Q),
          μ * ‖x - y‖ ^ (2 : ℕ) ≤ inner ℝ (gradientWithin f Q x - gradientWithin f Q y) (x - y) := by
          exact gradientMonotoneOn_shifted_iff_strong_pairing (μ := μ) (f := f) hQ hf_diff

open scoped Gradient in
/-- A differentiable globally `η`-strongly convex function has an `η`-strongly monotone
gradient. -/
theorem StrongConvexOn.gradientStrongMonotone_univ {f : E → ℝ} {η : ℝ}
    (hStrong : StrongConvexOn Set.univ η f)
    (h_hasGradient : ∀ x : E, HasGradientAt f (∇ f x) x) :
    ∀ x z : E,
      inner ℝ (x - z) (∇ f x - ∇ f z) ≥ η * ‖x - z‖ ^ 2 := by
  have hf_diff : DifferentiableOn ℝ f Set.univ :=
    fun x _ ↦ (h_hasGradient x).differentiableAt.differentiableWithinAt
  intro x z
  have hmono := (strongConvexOn_iff_gradient_monotone convex_univ hf_diff).mp hStrong
    (Set.mem_univ x) (Set.mem_univ z)
  rw [gradientWithin_univ, real_inner_comm (x - z) (∇ f x - ∇ f z)] at hmono
  exact hmono

/-- For a function differentiable on a convex set in a real Hilbert space,
`μ`-strong convexity, `μ`-strong monotonicity of the within-set gradient, and the
single-weight quadratic Jensen inequality are equivalent. -/
theorem strongConvexOn_tfae
    (hQ : Convex ℝ Q) (hf_diff : DifferentiableOn ℝ f Q) :
    List.TFAE
      [ StrongConvexOn Q μ f
      , ∀ ⦃x y : E⦄ (_ : x ∈ Q) (_ : y ∈ Q),
          μ * ‖x - y‖ ^ (2 : ℕ) ≤ inner ℝ (gradientWithin f Q x - gradientWithin f Q y) (x - y)
      , ∀ ⦃x y : E⦄ (_ : x ∈ Q) (_ : y ∈ Q) ⦃α : ℝ⦄ (_ : α ∈ Set.Icc (0 : ℝ) 1),
          f (α • x + (1 - α) • y) + α * (1 - α) * (μ / 2) * ‖x - y‖ ^ (2 : ℕ) ≤
            α * f x + (1 - α) * f y ] := by
  tfae_have 1 ↔ 2 := strongConvexOn_iff_gradient_monotone hQ hf_diff
  tfae_have 1 ↔ 3 := strongConvexOn_iff_quadratic_jensen_bound hQ
  tfae_finish

end InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {s : Set E} {f : E → ℝ} {m : ℝ}

/-- A centered quadratic perturbation of a convex function is strongly convex,
with the same real parameter, on its original convex domain. -/
theorem ConvexOn.strongConvexOn_add_quadratic (hf : ConvexOn ℝ s f) (m : ℝ) (z : E) :
    StrongConvexOn s m (fun u ↦ f u + m / 2 * ‖u - z‖ ^ 2) := by
  apply strongConvexOn_iff_convex.mpr
  have h := (hf.sub (((m • innerSL ℝ z).toLinearMap).concaveOn hf.1)).add_const
    (m / 2 * ‖z‖ ^ 2)
  convert! h using 1
  ext u
  change f u + m / 2 * ‖u-z‖^2 - m / 2 * ‖u‖^2 =
    f u - (m • innerSL ℝ z) u + m / 2 * ‖z‖^2
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
    norm_sub_sq_real]
  rw [real_inner_comm u z]
  ring

private lemma hasFDerivAt_sub_quadratic {x : E} {fx' : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f fx' x) (m : ℝ) :
    HasFDerivAt (fun u ↦ f u - m / 2 * ‖u‖ ^ 2) (fx' - m • innerSL ℝ x) x := by
  convert! hf.sub ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (m / 2)) using 1
  ext v
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- Strong convexity is equivalent to strong monotonicity of a supplied derivative field. -/
theorem strongConvexOn_iff_monotone_fderiv {f' : E → E →L[ℝ] ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasFDerivAt f (f' x) x) :
    StrongConvexOn s m f ↔ ∀ x ∈ s, ∀ y ∈ s,
      m * ‖x - y‖ ^ 2 ≤ (f' x - f' y) (x - y) := by
  rw [strongConvexOn_iff_convex,
    convexOn_iff_monotone_fderiv hs (fun x hx ↦ hasFDerivAt_sub_quadratic (hf x hx) m)]
  have he (x y : E) :
      ((f' x - m • innerSL ℝ x) - (f' y - m • innerSL ℝ y)) (x - y) =
        (f' x - f' y) (x - y) - m * ‖x - y‖ ^ 2 := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      innerSL_apply_apply]
    rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    ring
  simp_rw [he, sub_nonneg]

/-- A derivative at a single point gives the strong first-order support inequality. -/
theorem StrongConvexOn.firstOrder_of_hasFDerivAt {x y : E} {fx' : E →L[ℝ] ℝ}
    (hsc : StrongConvexOn s m f) (hfx : HasFDerivAt f fx' x)
    (hx : x ∈ s) (hy : y ∈ s) :
    f x + fx' (y - x) + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have h := (strongConvexOn_iff_convex.mp hsc).firstOrder_of_hasFDerivAt
    (hasFDerivAt_sub_quadratic hfx m) hx hy
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    innerSL_apply_apply] at h
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real, real_inner_comm x y]
  nlinarith [h]

/-- For a strongly convex function of positive modulus `m`, the gap from a point `x` to
any point `y` in the domain is at most the squared operator norm of the derivative at `x`
divided by `2 * m`. -/
theorem StrongConvexOn.sub_le_norm_sq_div_of_hasFDerivAt {x y : E} {fx' : E →L[ℝ] ℝ}
    (hsc : StrongConvexOn s m f) (hm : 0 < m) (hfx : HasFDerivAt f fx' x)
    (hx : x ∈ s) (hy : y ∈ s) :
    f x - f y ≤ ‖fx'‖ ^ 2 / (2 * m) := by
  have hSupport := hsc.firstOrder_of_hasFDerivAt hfx hx hy
  have hDirection : -fx' (y - x) ≤ ‖fx'‖ * ‖y - x‖ := by
    calc
      -fx' (y - x) ≤ ‖fx' (y - x)‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
      _ ≤ ‖fx'‖ * ‖y - x‖ := fx'.le_opNorm _
  calc
    f x - f y ≤ ‖fx'‖ * ‖y - x‖ - m / 2 * ‖y - x‖ ^ 2 := by
      linarith [hSupport, hDirection]
    _ ≤ ‖fx'‖ ^ 2 / (2 * m) := by
      apply (le_div_iff₀ (show 0 < 2 * m by positivity)).2
      nlinarith [sq_nonneg (‖fx'‖ - m * ‖y - x‖)]

open scoped Gradient in
/-- On a complete real inner product space, if `f` is strongly convex with positive modulus
`m`, differentiable at `x`, and globally minimized at `xStar`, then the objective gap
`f x - f xStar` is at most `(1 / m) * ‖∇ f x‖²`. -/
theorem StrongConvexOn.sub_globalMin_le_inv_mul_norm_gradient_sq [CompleteSpace E]
    (f : E → ℝ) (m : ℝ) (x xStar : E)
    (hm : 0 < m) (hStrong : StrongConvexOn Set.univ m f)
    (hx : DifferentiableAt ℝ f x) (hMin : IsMinOn f Set.univ xStar) :
    f x - f xStar ≤ (1 / m) * ‖∇ f x‖ ^ (2 : ℕ) := by
  have hNorm : ‖fderiv ℝ f x‖ = ‖∇ f x‖ := by
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map]
  have hCoeff : 1 / (2 * m) ≤ 1 / m :=
    one_div_le_one_div_of_le hm (by linarith)
  calc
    f x - f xStar ≤ ‖fderiv ℝ f x‖ ^ 2 / (2 * m) :=
      hStrong.sub_le_norm_sq_div_of_hasFDerivAt hm hx.hasFDerivAt (mem_univ _) (mem_univ _)
    _ = (1 / (2 * m)) * ‖∇ f x‖ ^ 2 := by rw [hNorm, div_eq_mul_inv, one_div, mul_comm]
    _ ≤ (1 / m) * ‖∇ f x‖ ^ 2 := mul_le_mul_of_nonneg_right hCoeff (sq_nonneg _)

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A nonnegative weighted sum of two strongly convex functions on a common set is strongly
convex, with modulus given by the corresponding weighted sum of moduli. -/
theorem StrongConvexOn.nonneg_weighted_add
    {Q : Set F} {f₁ f₂ : F → ℝ} {μ₁ μ₂ α₁ α₂ : ℝ}
    (hf₁ : StrongConvexOn Q μ₁ f₁)
    (hf₂ : StrongConvexOn Q μ₂ f₂)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    StrongConvexOn Q (α₁ * μ₁ + α₂ * μ₂) (α₁ • f₁ + α₂ • f₂) := by
  refine ⟨hf₁.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h₁ := mul_le_mul_of_nonneg_left (hf₁.2 hx hy ha hb hab) hα₁
  have h₂ := mul_le_mul_of_nonneg_left (hf₂.2 hx hy ha hb hab) hα₂
  have h := add_le_add h₁ h₂
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  ring_nf at h ⊢
  exact h

end

namespace SmoothInterpolation

open Filter
open scoped Topology

/-- A global minimizer of a strongly convex function enjoys the full quadratic
error bound, including when the function itself is not differentiable. -/
theorem strong_minimum_bound {H : E → ℝ} {m : ℝ}
    (hH : StrongConvexOn univ m H) {s : E} (hs : ∀ t, H s ≤ H t) (t : E) :
    H s + m / 2 * ‖t - s‖ ^ 2 ≤ H t := by
  have hstep (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
      m / 2 * ‖t - s‖ ^ 2 ≤ H t - H s + a * (m / 2 * ‖t - s‖ ^ 2) := by
    have hc := hH.2 (mem_univ t) (mem_univ s) ha.le (by linarith : 0 ≤ 1-a)
      (by ring : a + (1-a) = 1)
    have hb := hs (a • t + (1-a) • s)
    simp only [smul_eq_mul] at hc
    nlinarith
  have he : ∀ᶠ a : ℝ in 𝓝[>] 0,
      m / 2 * ‖t - s‖ ^ 2 ≤ H t - H s + a * (m / 2 * ‖t - s‖ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with a ha ha1
    exact hstep a ha ha1
  have hb := ge_of_tendsto (Continuous.tendsto
    (by fun_prop : Continuous (fun a : ℝ ↦ H t - H s + a * (m / 2 * ‖t - s‖ ^ 2))) 0 |>.mono_left nhdsWithin_le_nhds :
    Tendsto (fun a : ℝ ↦ H t - H s + a * (m / 2 * ‖t - s‖ ^ 2)) (𝓝[>] 0)
      (𝓝 (H t - H s + 0 * (m / 2 * ‖t - s‖ ^ 2)))) he
  linarith

end SmoothInterpolation

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {C : Set E} {σ : ℝ}

/-- A minimizer `a` of a `σ`-strongly convex function on `C` with `0 < σ` lies at least
`(σ / 2) * ‖u - a‖ ^ 2` below every feasible point `u`. -/
lemma strongConvexOn_minimizer_quadratic_bound
    {F : E → ℝ} (hF : StrongConvexOn C σ F) (hσ : 0 < σ)
    {a u : E} (ha : a ∈ C) (hu : u ∈ C) (hmin : IsMinOn F C a) :
    F a + (σ / 2) * ‖u - a‖ ^ (2 : ℕ) ≤ F u := by
  by_cases hua : u = a
  · -- On the diagonal the quadratic term vanishes.
    subst hua
    simp
  · set q : ℝ := (σ / 2) * ‖u - a‖ ^ (2 : ℕ)
    have hq_pos : 0 < q := by
      -- Off the diagonal, the quadratic penalty is strictly positive.
      dsimp [q]
      have hnorm_pos : 0 < ‖u - a‖ := by
        refine norm_pos_iff.mpr ?_
        exact sub_ne_zero.mpr hua
      positivity
    by_contra hfail
    have hfail' : F u < F a + q := by
      linarith
    set δ : ℝ := q - (F u - F a)
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      linarith
    set α : ℝ := min (1 / 2 : ℝ) (δ / (2 * q))
    have hα_pos : 0 < α := by
      dsimp [α]
      refine lt_min ?_ ?_
      · norm_num
      · positivity
    have hα_nonneg : 0 ≤ α := hα_pos.le
    have hα_le_half : α ≤ (1 / 2 : ℝ) := by
      dsimp [α]
      exact min_le_left _ _
    have hα_le_one : α ≤ 1 := by
      linarith
    have h_one_sub_nonneg : 0 ≤ 1 - α := by
      linarith
    let z : E := (1 - α) • a + α • u
    have hz : z ∈ C := by
      -- Strong convexity carries convexity of the feasible set.
      exact hF.1 ha hu h_one_sub_nonneg hα_nonneg (by linarith)
    have hmin_le : F a ≤ F z := (isMinOn_iff.mp hmin) z hz
    have hstrong_z :
        F z ≤ (1 - α) * F a + α * F u - (1 - α) * α * q := by
      -- Evaluate strong convexity at the short segment point `z`.
      dsimp [z, q]
      simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm, norm_sub_rev] using
        hF.2 ha hu h_one_sub_nonneg hα_nonneg (by linarith)
    have hαq_le_halfδ : α * q ≤ δ / 2 := by
      -- The choice of `α` makes the residual quadratic term small.
      have hα_le_ratio : α ≤ δ / (2 * q) := by
        dsimp [α]
        exact min_le_right _ _
      have hmul :
          α * q ≤ (δ / (2 * q)) * q := by
        exact mul_le_mul_of_nonneg_right hα_le_ratio hq_pos.le
      calc
        α * q ≤ (δ / (2 * q)) * q := hmul
        _ = δ / 2 := by
          field_simp [hq_pos.ne']
    have hαsq_q_le : α ^ (2 : ℕ) * q ≤ α * (δ / 2) := by
      nlinarith [hαq_le_halfδ, hα_nonneg, hα_le_one]
    have hdrop : α ^ (2 : ℕ) * q < α * δ := by
      nlinarith [hαsq_q_le, hα_pos, hδ_pos]
    have hrewrite :
        (1 - α) * F a + α * F u - (1 - α) * α * q =
          F a - α * δ + α ^ (2 : ℕ) * q := by
      dsimp [δ, q]
      ring
    have hupper_lt :
        (1 - α) * F a + α * F u - (1 - α) * α * q < F a := by
      rw [hrewrite]
      nlinarith [hdrop]
    exact (not_lt_of_ge hmin_le) (lt_of_le_of_lt hstrong_z hupper_lt)

/-- Adding a constant to a strongly convex function preserves strong convexity. -/
lemma StrongConvexOn.const_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {m : ℝ} {f : E → ℝ} (c : ℝ) (hf : StrongConvexOn s m f) :
    StrongConvexOn s m (fun x => c + f x) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  set P : ℝ := a * b * (fun r ↦ m / (2 : ℝ) * r ^ 2) ‖x - y‖
  have hP : f (a • x + b • y) ≤ a • f x + b • f y - P := by
    simpa [P] using hf.2 hx hy ha hb hab
  have hEq :
      c + (a • f x + b • f y - P) = a • (c + f x) + b • (c + f y) - P := by
    -- rewrite `c` as `a*c + b*c` and expand the scalar multiplications
    simp only [smul_eq_mul]
    calc
      c + (a * f x + b * f y - P) = (a + b) * c + (a * f x + b * f y - P) := by
        rw [hab, one_mul]
      _ = a * (c + f x) + b * (c + f y) - P := by ring
  calc
    c + f (a • x + b • y) ≤ c + (a • f x + b • f y - P) := by
      -- `add_le_add_right` gives `f(..)+c ≤ ..+c`; commute the terms using `ac_rfl`
      have hPc : f (a • x + b • y) + c ≤ (a • f x + b • f y - P) + c :=
        add_le_add_left hP c
      convert hPc using 1 <;> ac_rfl
    _ = a • (c + f x) + b • (c + f y) - P := hEq

end
