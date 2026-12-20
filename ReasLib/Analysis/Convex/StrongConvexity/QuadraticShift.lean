/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StrongConvexity
public import ReasLib.Analysis.Convex.EuclideanSubdifferential
public import ReasLib.Analysis.Convex.Function
public import ReasLib.Analysis.Convex.EffectiveDomain
public import Mathlib.Data.EReal.Operations

/-!
# Removing the quadratic term from a strongly convex function

For a positive modulus `σ`, strong convexity is equivalent to convexity
after subtracting `x ↦ (σ / 2) * ‖x‖²`. The module states this for extended-real
functions that avoid `-∞` and for their real parts on the effective domain.
It also converts a quadratic subgradient lower bound at `x` into an affine
support of the shifted function by replacing the subgradient `u` with
`u - σ • x`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 5.
-/

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strong convexity of an extended-real-valued function is equivalent to convexity on its
effective domain after subtracting the quadratic correction with coefficient `σ / 2`. -/
theorem is_strongly_convex_function_iff_convexOn_toReal_sub_half_sigma_norm_sq
    (f : E → EReal) (σ : ℝ) (hσ : 0 < σ) (h_ne_bot : ∀ x, f x ≠ ⊥) :
    is_strongly_convex_function f σ ↔
      ConvexOn ℝ (effective_domain f)
        (fun x ↦ (f x).toReal - (σ / 2) * ‖x‖ ^ (2 : ℕ)) := by
  rw [is_strongly_convex_function_iff_strongConvexOn_toReal]
  constructor
  · rintro ⟨_, _, hf⟩
    simpa using (strongConvexOn_iff_convex.mp hf)
  · intro hf
    refine ⟨hσ, h_ne_bot, ?_⟩
    simpa using (strongConvexOn_iff_convex.mpr hf)

/-- Subtracting a finite real coercion from an `EReal` value different from `⊥` preserves
the property of being different from `⊥`. -/
lemma sub_coe_neBot_of_neBot {a : EReal} {r : ℝ} (ha : a ≠ ⊥) :
    a - (r : EReal) ≠ ⊥ := by
  cases a with
  | bot => contradiction
  | top => simp
  | coe a =>
      rw [show ((a : EReal) - (r : EReal)) = (((a - r : ℝ) : EReal)) by
        simpa using (EReal.coe_sub a r).symm]
      exact EReal.coe_ne_bot _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Subtracting a finite real-valued function from an `EReal` function that avoids `⊥` preserves
its effective domain. -/
lemma effective_domain_sub_coe_eq
    (f : E → EReal) (q : E → ℝ) (h_ne_bot : ∀ x, f x ≠ ⊥) :
    effective_domain (fun x ↦ f x - ((q x : ℝ) : EReal)) = effective_domain f := by
  ext x
  rw [mem_effective_domain, mem_effective_domain]
  constructor
  · intro hx
    rw [lt_top_iff_ne_top]
    intro htop
    simpa [htop] using hx
  · intro hx
    rw [lt_top_iff_ne_top] at hx ⊢
    have hfx : f x = (((f x).toReal : ℝ) : EReal) := by
      symm
      exact EReal.coe_toReal hx (h_ne_bot x)
    have hshift :
        f x - ((q x : ℝ) : EReal) = (((f x).toReal - q x : ℝ) : EReal) := by
      rw [hfx]
      simpa using (EReal.coe_sub (f x).toReal (q x)).symm
    rw [hshift]
    exact EReal.coe_ne_top _

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- On the effective domain, `EReal.toReal` commutes with subtraction of a finite real coercion. -/
lemma toReal_sub_coe_eq
    (f : E → EReal) (q : E → ℝ) (h_ne_bot : ∀ x, f x ≠ ⊥)
    {x : E} (hx : x ∈ effective_domain f) :
    (f x - ((q x : ℝ) : EReal)).toReal = (f x).toReal - q x := by
  have hx_ne_top : f x ≠ ⊤ := ne_of_lt (mem_effective_domain.mp hx)
  simpa using
    (EReal.toReal_sub hx_ne_top (h_ne_bot x) (EReal.coe_ne_top _) (EReal.coe_ne_bot _))

/-- An extended-real-valued function is strongly convex exactly when subtracting its quadratic
correction yields a convex extended-real-valued function. -/
theorem is_strongly_convex_function_iff_sub_half_sigma_norm_sq_is_convex
    (f : E → EReal) (σ : ℝ) (hσ : 0 < σ) (h_ne_bot : ∀ x, f x ≠ ⊥) :
    is_strongly_convex_function f σ ↔
      is_convex_function
        (fun x ↦ f x - ((((σ / 2) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal)) := by
  let q : E → ℝ := fun x ↦ (σ / 2) * ‖x‖ ^ (2 : ℕ)
  let g : E → EReal := fun x ↦ f x - ((q x : ℝ) : EReal)
  have hg_ne_bot : ∀ x ∈ effective_domain g, g x ≠ ⊥ := by
    intro x _hx
    exact sub_coe_neBot_of_neBot (a := f x) (r := q x) (h_ne_bot x)
  rw [is_strongly_convex_function_iff_convexOn_toReal_sub_half_sigma_norm_sq
    (f := f) (σ := σ) hσ h_ne_bot]
  rw [is_convex_function_iff_convexOn_toReal (f := g) hg_ne_bot]
  rw [effective_domain_sub_coe_eq (f := f) (q := q) h_ne_bot]
  constructor
  · intro hf_convex
    refine hf_convex.congr ?_
    intro x hx
    simpa [g, q] using (toReal_sub_coe_eq (f := f) (q := q) h_ne_bot (x := x) hx).symm
  · intro hg_convex
    refine hg_convex.congr ?_
    intro x hx
    simpa [g, q] using toReal_sub_coe_eq (f := f) (q := q) h_ne_bot (x := x) hx

/-- The difference of squared-norm corrections with coefficient σ / 2 splits into a linear
term at x and the quadratic correction for the displacement y − x. -/
lemma quadraticShiftCorrection_eq
    {x y : E} {σ : ℝ} :
    inner ℝ (σ • x) (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) =
      (σ / 2) * ‖y‖ ^ (2 : ℕ) - (σ / 2) * ‖x‖ ^ (2 : ℕ) := by
  -- Expand the norm square of `y - x` and collect the resulting inner-product terms.
  rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖y - x‖ ^ (2 : ℕ) = ‖y‖ ^ (2 : ℕ) - 2 * inner ℝ y x + ‖x‖ ^ (2 : ℕ) := by
    simpa using (norm_sub_sq_real y x)
  rw [hnorm, real_inner_comm x y]
  ring

/-- Subtracting the quadratic correction from real endpoint values converts quadratic
lower support by `g` at `x` into affine lower support by `g - c • x`. -/
theorem sub_half_mul_norm_sq_supporting_iff {c fx fy : ℝ} {x y g : E} :
    fy - (c / 2) * ‖y‖ ^ (2 : ℕ) ≥
        fx - (c / 2) * ‖x‖ ^ (2 : ℕ) + inner ℝ (g - c • x) (y - x) ↔
      fy ≥ fx + inner ℝ g (y - x) + (c / 2) * ‖y - x‖ ^ (2 : ℕ) := by
  have hcorrection := quadraticShiftCorrection_eq (x := x) (y := y) (σ := c)
  rw [inner_sub_left]
  constructor <;> intro h <;> linarith

/-- Subtracting (σ / 2)‖·‖² turns quadratic lower support by a Euclidean subgradient u at x
into affine lower support by u − σ • x on the effective domain. -/
lemma Euclidean.quadraticLowerBound.shiftedSupport
    {f : E → EReal} {σ : ℝ} (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hquad : Euclidean.quadraticLowerBound f σ)
    {x y u : E} (hu : u ∈ euclideanSubdifferential f x) (hy : y ∈ effective_domain f) :
    f y - ((((σ / 2) * ‖y‖ ^ (2 : ℕ) : ℝ) : EReal)) ≥
      f x - ((((σ / 2) * ‖x‖ ^ (2 : ℕ) : ℝ) : EReal)) +
        ((inner ℝ (u - σ • x) (y - x) : ℝ) : EReal) := by
  have hu_owner :
      (((InnerProductSpace.toDualMap ℝ E u : StrongDual ℝ E) : Module.Dual ℝ E)) ∈ ∂ f(x) := by
    rw [mem_euclideanSubdifferential_iff, mem_strongDualSubdifferential] at hu
    exact hu
  have hx : x ∈ effective_domain f := (mem_subdifferential.mp hu_owner).1
  have hxy :
      f y ≥
        f x + ((inner ℝ u (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal) :=
    hquad x u hu y hy
  let fx : ℝ := (f x).toReal
  let fy : ℝ := (f y).toReal
  let qx : ℝ := (σ / 2) * ‖x‖ ^ (2 : ℕ)
  let qy : ℝ := (σ / 2) * ‖y‖ ^ (2 : ℕ)
  have hfx :
      f x = ((fx : ℝ) : EReal) := by
    exact (EReal.coe_toReal (ne_of_lt hx) (h_ne_bot x)).symm
  have hfy :
      f y = ((fy : ℝ) : EReal) := by
    exact (EReal.coe_toReal (ne_of_lt hy) (h_ne_bot y)).symm
  have hquad_real :
      inner ℝ u (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) ≤ fy - fx := by
    rw [ge_iff_le, hfx, hfy] at hxy
    have hrealE :
        (((fx + (inner ℝ u (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ)) : ℝ)) : EReal) ≤
          ((fy : ℝ) : EReal) := by
      simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using hxy
    have hreal :
        fx + (inner ℝ u (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ)) ≤ fy := by
      exact_mod_cast hrealE
    linarith
  have hshift_real :
      fx - qx + inner ℝ (u - σ • x) (y - x) ≤ fy - qy := by
    have hrewrite :
        inner ℝ u (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) =
          inner ℝ (u - σ • x) (y - x) + (qy - qx) := by
      calc
        inner ℝ u (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ)
            = inner ℝ u (y - x) - inner ℝ (σ • x) (y - x) +
                (inner ℝ (σ • x) (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ)) := by
                  ring
        _ = inner ℝ (u - σ • x) (y - x) + (qy - qx) := by
          rw [inner_sub_left, quadraticShiftCorrection_eq (x := x) (y := y) (σ := σ)]
    rw [hrewrite] at hquad_real
    linarith
  have hx_shift :
      f x - ((qx : ℝ) : EReal) = (((fx - qx : ℝ)) : EReal) := by
    rw [hfx]
    simp [EReal.coe_sub]
  have hy_shift :
      f y - ((qy : ℝ) : EReal) = (((fy - qy : ℝ)) : EReal) := by
    rw [hfy]
    simp [EReal.coe_sub]
  rw [ge_iff_le, hx_shift, hy_shift]
  have hshift_ereal :
      (((fx - qx + inner ℝ (u - σ • x) (y - x) : ℝ)) : EReal) ≤
        (((fy - qy : ℝ)) : EReal) :=
    EReal.coe_le_coe hshift_real
  simpa [EReal.coe_add, add_assoc, add_left_comm, add_comm] using hshift_ereal

end
