/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Homogeneity
public import ReasLib.Analysis.Convex.Subdifferential.WithTop
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Subgradients of positively homogeneous functions

For a real-valued function positively homogeneous of degree one, the vector
subdifferential at a point consists of the subgradients at the origin whose
pairing with the point equals the function value there. For a function with values
in `WithTop ℝ` whose finite part is positively homogeneous of degree `p` on its
effective domain, every subgradient at a finite point satisfies the Euler identity.
Its pairing with that point equals `p` times the finite function value.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
-/

public section

open scoped WithTopConvexAnalysis

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a real-valued function `f` that is positively homogeneous of degree one on a real
inner-product space, the subdifferential of its pointwise `WithTop ℝ` lift at `x` is the
intersection of the subdifferential at the origin with the touching set
`{g | inner ℝ g x = f x}`. -/
-- The support inequalities at zero and twice x give the touching equality by homogeneity.
-- This equality identifies the affine supports at x and at zero, with no convexity hypothesis.
theorem subdifferential_eq_subdifferential_zero_of_posHomogeneous
    {f : E → ℝ} (hf_hom : IsPositivelyHomogeneousOn 1 Set.univ f) (x : E) :
    ∂ (fun y ↦ (f y : WithTop ℝ))(x) =
      ∂ (fun y ↦ (f y : WithTop ℝ))(0) ∩ {g | inner ℝ g x = f x} := by
  have h0 : f 0 = 0 := by
    simpa [NNReal.smul_def, Real.rpow_one] using
      hf_hom.map_smul (Set.mem_univ x) (0 : NNReal)
  ext g
  constructor
  · intro hg
    have hsub : ∀ y : E, f y ≥ f x + inner ℝ g (y - x) :=
      mem_subdifferential_coe_real_iff.mp hg
    have hfx_le : f x ≤ inner ℝ g x := by
      have hzero : 0 ≥ f x - inner ℝ g x := by
        simpa [h0, sub_eq_add_neg] using hsub 0
      linarith
    have htwo : f ((2 : ℝ) • x) = 2 * f x := by
      simpa [NNReal.smul_def, Real.rpow_one, smul_eq_mul] using
        hf_hom.map_smul (Set.mem_univ x) (2 : NNReal)
    have hinner_le : inner ℝ g x ≤ f x := by
      have hdiff : (2 : ℝ) • x - x = x := by simp [two_smul]
      have htwo_sub : f ((2 : ℝ) • x) ≥ f x + inner ℝ g x := by
        simpa only [hdiff] using hsub ((2 : ℝ) • x)
      linarith
    have htouch : inner ℝ g x = f x := le_antisymm hinner_le hfx_le
    refine ⟨?_, htouch⟩
    exact mem_subdifferential_coe_real_iff.mpr <| fun y ↦ by
      calc
        f y ≥ f x + inner ℝ g (y - x) := hsub y
        _ = inner ℝ g y := by
          rw [sub_eq_add_neg, inner_add_right, inner_neg_right]
          linarith
        _ = f 0 + inner ℝ g (y - 0) := by
          simp [h0]
  · rintro ⟨hg0, htouch⟩
    change inner ℝ g x = f x at htouch
    have hsub0 : ∀ y : E, f y ≥ f 0 + inner ℝ g (y - 0) :=
      mem_subdifferential_coe_real_iff.mp hg0
    exact mem_subdifferential_coe_real_iff.mpr <| fun y ↦ by
      calc
        f y ≥ f 0 + inner ℝ g (y - 0) := hsub0 y
        _ = inner ℝ g y := by simp [h0]
        _ = f x + inner ℝ g (y - x) := by
          rw [← htouch, sub_eq_add_neg, inner_add_right, inner_neg_right]
          linarith

namespace WithTopConvexAnalysis

open Filter

variable {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]

-- The theorem uses the standard ray argument, so the dedicated helpers below first rewrite the
-- homogeneous scaling law and then package the right- and left-slope estimates separately.
/-- For a function with homogeneous finite real part on its effective domain, rescaling a
point in that domain by a nonnegative real scalar multiplies its finite value by the scalar
raised to the homogeneous degree. -/
private lemma withTopRealPart_map_smul_of_nonneg
    {f : V → WithTop ℝ} {p : ℝ}
    (hhom : IsPositivelyHomogeneousOn p (dom f) (withTopRealPart f))
    {x : V} (hx : x ∈ dom f) {τ : ℝ} (hτ : 0 ≤ τ) :
    withTopRealPart f (τ • x) = τ ^ p * withTopRealPart f x := by
  -- Repackage the scalar as an `NNReal` so the owner homogeneity API applies verbatim.
  simpa only [NNReal.smul_def, NNReal.coe_mk, Real.rpow_eq_pow, smul_eq_mul] using
    hhom.map_smul hx (.mk τ hτ)

/-- For a function with homogeneous finite real part on its effective domain, a subgradient
`g` at `x` bounds the homogeneous profile from below along the nonnegative ray through `x`.
At scale `τ`, the bound adds `(τ - 1) * inner ℝ g x` to the finite value at `x`. -/
lemma rpow_mul_realPart_ge_of_mem_subdifferential
    {f : V → WithTop ℝ} {p : ℝ}
    (hhom : IsPositivelyHomogeneousOn p (dom f) (withTopRealPart f))
    {x g : V} (hg : g ∈ ∂ f(x)) {τ : ℝ} (hτ : 0 ≤ τ) :
    τ ^ p * withTopRealPart f x ≥ withTopRealPart f x + (τ - 1) * inner ℝ g x := by
  have hx_dom : x ∈ dom f := (mem_subdifferential_iff.mp hg).mem_dom
  have hτx_dom : τ • x ∈ dom f := by
    simpa only [NNReal.smul_def, NNReal.coe_mk] using hhom.smul_mem hx_dom (.mk τ hτ)
  have hsub :
      f (τ • x) ≥ f x + (inner ℝ g (τ • x - x) : WithTop ℝ) :=
    (mem_subdifferential_iff.mp hg).2 hτx_dom
  -- Convert the owner inequality from `WithTop ℝ` back to the finite real part on the domain.
  rw [← coe_withTopRealPart hτx_dom, ← coe_withTopRealPart hx_dom] at hsub
  have hmap : withTopRealPart f (τ • x) = τ ^ p * withTopRealPart f x :=
    withTopRealPart_map_smul_of_nonneg hhom hx_dom hτ
  have hinner : inner ℝ g (τ • x - x) = (τ - 1) * inner ℝ g x := by
    -- Along the ray, the displacement from `x` is the scalar multiple `(τ - 1) • x`.
    calc
      inner ℝ g (τ • x - x) = inner ℝ g ((τ - 1) • x) := by
        rw [sub_smul, one_smul]
      _ = (τ - 1) * inner ℝ g x := by
        simp [inner_smul_right]
  rw [hmap, hinner] at hsub
  exact_mod_cast hsub

/-- The shifted power profile `t ↦ (1 + t) ^ p * fx` has derivative
`p * fx` at zero. -/
private lemma one_add_rpow_mul_hasDerivAt_zero {p fx : ℝ} :
    HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p * fx) (p * fx) 0 := by
  have hshift : HasDerivAt (fun t : ℝ ↦ t + 1) 1 0 := by
    -- The shift `t ↦ t + 1` moves the slope limit from `τ = 1` to `t = 0`.
    simpa using (hasDerivAt_id 0).add_const (1 : ℝ)
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p) p 0 := by
    -- Differentiate the power function at `1` and compose with the shift.
    have hcomp :
        HasDerivAt ((fun s : ℝ ↦ s ^ p) ∘ fun t : ℝ ↦ t + 1)
          (p * 1 ^ (p - 1) * 1) 0 := by
      exact HasDerivAt.comp_of_eq
        (x := 0)
        (y := (1 : ℝ))
        (h := fun t : ℝ ↦ t + 1)
        (h₂ := fun s : ℝ ↦ s ^ p)
        (h' := (1 : ℝ))
        (h₂' := p * 1 ^ (p - 1))
        (hh₂ := Real.hasDerivAt_rpow_const (x := 1) (p := p) (Or.inl one_ne_zero))
        (hh := hshift)
        (by simp)
    change HasDerivAt (fun t : ℝ ↦ (t + 1) ^ p) (p * 1 ^ (p - 1) * 1) 0 at hcomp
    simpa [add_comm] using hcomp
  -- Multiplying by the constant finite value `fx` gives the scalar profile used in the slope
  -- limits.
  simpa [mul_comm, mul_left_comm, mul_assoc] using hpow.mul_const fx

/-- For a positively homogeneous extended-valued function of degree `p` on its effective
domain, any subgradient `g` at `x` satisfies `inner ℝ g x ≤ p * withTopRealPart f x`.
The bound comes from scales greater than one. -/
private lemma inner_le_degree_mul_value
    {f : V → WithTop ℝ} {p : ℝ}
    (hhom : IsPositivelyHomogeneousOn p (dom f) (withTopRealPart f))
    {x g : V} (hg : g ∈ ∂ f(x)) :
    inner ℝ g x ≤ p * withTopRealPart f x := by
  let w : ℝ → ℝ := fun t ↦ (1 + t) ^ p * withTopRealPart f x
  have hw : HasDerivAt w (p * withTopRealPart f x) 0 := by
    -- Shift the quotient from `τ = 1` to `t = 0` so the right-hand derivative theorem applies.
    simpa [w] using one_add_rpow_mul_hasDerivAt_zero (p := p) (fx := withTopRealPart f x)
  have hslope :
      ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        inner ℝ g x ≤ t⁻¹ * (w (0 + t) - w 0) := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hτ : 0 ≤ 1 + t := by
      nlinarith [ht.1]
    have hineq : w t ≥ w 0 + t * inner ℝ g x := by
      -- Reuse the ray inequality at `τ = 1 + t`.
      have := rpow_mul_realPart_ge_of_mem_subdifferential hhom hg hτ
      simpa [w, add_comm 1 t] using this
    have hdiff : t * inner ℝ g x ≤ w t - w 0 := by
      linarith
    have hquot : inner ℝ g x ≤ (w t - w 0) / t := by
      exact (le_div_iff₀ ht.1).2 (by simpa [mul_comm] using hdiff)
    simpa only [zero_add, div_eq_mul_inv, mul_comm] using hquot
  exact ge_of_tendsto hw.tendsto_slope_zero_right hslope

/-- For a positively homogeneous extended-valued function of degree `p` on its effective
domain, any subgradient `g` at `x` satisfies `p * withTopRealPart f x ≤ inner ℝ g x`.
The bound comes from nonnegative scales below one. -/
private lemma degree_mul_value_le_inner
    {f : V → WithTop ℝ} {p : ℝ}
    (hhom : IsPositivelyHomogeneousOn p (dom f) (withTopRealPart f))
    {x g : V} (hg : g ∈ ∂ f(x)) :
    p * withTopRealPart f x ≤ inner ℝ g x := by
  let w : ℝ → ℝ := fun t ↦ (1 + t) ^ p * withTopRealPart f x
  have hw : HasDerivAt w (p * withTopRealPart f x) 0 := by
    -- The same shifted profile controls the left-hand slope as `t ↑ 0`.
    simpa [w] using one_add_rpow_mul_hasDerivAt_zero (p := p) (fx := withTopRealPart f x)
  have hslope :
      ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Iio 0),
        t⁻¹ * (w (0 + t) - w 0) ≤ inner ℝ g x := by
    filter_upwards [Ico_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have hτ : 0 ≤ 1 + t := by
      nlinarith [ht.1]
    have hineq : w t ≥ w 0 + t * inner ℝ g x := by
      -- Reuse the same ray inequality, now with a negative increment `t`.
      have := rpow_mul_realPart_ge_of_mem_subdifferential hhom hg hτ
      simpa [w, add_comm 1 t] using this
    have hdiff : t * inner ℝ g x ≤ w t - w 0 := by
      linarith
    have hquot : (w t - w 0) / t ≤ inner ℝ g x := by
      exact (div_le_iff_of_neg ht.2).2 (by simpa [mul_comm] using hdiff)
    simpa only [zero_add, div_eq_mul_inv, mul_comm] using hquot
  exact le_of_tendsto hw.tendsto_slope_zero_left hslope

/-- Euler's identity for a positively homogeneous `WithTop ℝ`-valued function of real degree
`p`: if `g` is a subgradient at `x`, then `inner ℝ g x` equals `p` times the finite real part
at `x`. Homogeneity is required on the effective domain. -/
-- Proof sketch: apply the subgradient inequality to the points `τ • x` along the ray through
-- `x`, then rewrite the function values using the homogeneity assumption. Dividing by `τ - 1` for
-- `τ > 1` and `0 ≤ τ < 1` yields opposite inequalities for `inner ℝ g x`; passing to the limit
-- `τ → 1` gives `inner ℝ g x = p * withTopRealPart f x`.
theorem inner_eq_degree_mul_value_of_mem_subdifferential
    {f : V → WithTop ℝ} {p : ℝ}
    (hhom : IsPositivelyHomogeneousOn p (dom f) (withTopRealPart f))
    {x g : V} (hg : g ∈ ∂ f(x)) :
    inner ℝ g x = p * withTopRealPart f x := by
  -- The right- and left-hand slope limits give matching upper and lower bounds.
  exact le_antisymm (inner_le_degree_mul_value hhom hg) (degree_mul_value_le_inner hhom hg)

end WithTopConvexAnalysis
