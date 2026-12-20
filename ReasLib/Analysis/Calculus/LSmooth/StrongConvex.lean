/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Add
public import ReasLib.Analysis.Calculus.Gradient.Quadratic
public import ReasLib.Analysis.Calculus.LSmooth.Cocoercive
public import ReasLib.Analysis.Convex.StrongConvex

/-!
# Gradient pairings for smooth strongly convex functions

For an `m`-strongly convex, `L`-smooth function on a real Hilbert space
with positive moduli, the inner product of the gradient difference and the
point difference controls both squared norms. The coefficients are
`m * L / (m + L)` for the squared point distance and `1 / (m + L)` for
the squared gradient distance.
-/

@[expose] public section

section
noncomputable section
open Set InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {m : ℝ} {L : NNReal}

/- The joint strong-convexity and smoothness pairing estimate. -/
theorem is_l_smooth_on.strongConvex_gradient_pairing (hf : is_l_smooth_on f univ L)
    (hsc : StrongConvexOn univ m f) (hm : 0 < m) (hL : 0 < L) (x y : E) :
    m * (L : ℝ) / (m + L) * ‖x-y‖^2 +
      1 / (m + L) * ‖gradient f x-gradient f y‖^2 ≤
        inner ℝ (gradient f x-gradient f y) (x-y) := by
  have hsum : 0 < m + (L : ℝ) := add_pos hm hL
  have hc : ConvexOn ℝ univ f := (hsc.strictConvexOn hm).convexOn
  have hd : Differentiable ℝ f := fun x ↦ hf.1 x (mem_univ x)
  have hnum : m * (L : ℝ) * ‖x-y‖^2 + ‖gradient f x-gradient f y‖^2 ≤
      (m + L) * inner ℝ (gradient f x-gradient f y) (x-y) := by
    by_cases hK : 0 < (L : ℝ) - m
    · let g : E → ℝ := fun z ↦ f z - m/2*‖z‖^2
      have hg (z : E) : HasGradientAt g (gradient f z - m • z) z := by
        have htwo : (2 : ℝ)*(m/2)=m := by ring
        have hq : HasGradientAt (fun u : E ↦ m/2*‖u‖^2) (m • z) z := by
          simpa only [sub_zero, htwo] using hasGradientAt_const_mul_norm_sub_sq (m/2) (0:E) z
        exact (hd z).hasGradientAt.sub hq
      have hg_eq (z : E) : gradient g z = gradient f z - m • z := (hg z).gradient
      have hcg : ConvexOn ℝ univ g := strongConvexOn_iff_convex.mp hsc
      have hshift : ConvexOn ℝ univ (fun z ↦ (L : ℝ)/2*‖z‖^2-f z) := by
        apply (convexOn_quadratic_sub_iff_fderiv_upper_model convex_univ (fun z _ ↦ hd z)).mpr
        intro z _ w _
        exact hf.upper_bound convex_univ (mem_univ z) (mem_univ w)
      have hshiftg : ConvexOn ℝ univ (fun z ↦ ((L : ℝ)-m)/2*‖z‖^2-g z) := by
        convert hshift using 1
        funext z
        dsimp [g]
        ring
      have hco := (convexOn_quadratic_sub_iff_gradient_cocoercive
        (fun z ↦ (hg z).differentiableAt) hcg hK).mp hshiftg x y
      have he : gradient g x-gradient g y =
          (gradient f x-gradient f y)-m • (x-y) := by
        rw [hg_eq, hg_eq, smul_sub]
        abel
      have hdiv : ‖gradient g x-gradient g y‖^2 / ((L : ℝ)-m) ≤
          inner ℝ (gradient g x-gradient g y) (x-y) := by
        simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hco
      have hmul := (div_le_iff₀ hK).mp hdiv
      rw [he] at hmul
      have hn (u v : E) : ‖u-m • v‖^2 =
          ‖u‖^2-2*m*inner ℝ u v+m^2*‖v‖^2 := by
        rw [norm_sub_sq_real,inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
        ring
      have hi (u v : E) : inner ℝ (u-m • v) v = inner ℝ u v-m*‖v‖^2 := by
        rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
      rw [hn,hi] at hmul
      nlinarith [hmul]
    · have hs := (strongConvexOn_iff_monotone_fderiv convex_univ
        (fun z _ ↦ (hd z).hasGradientAt.hasFDerivAt)).mp hsc x (mem_univ x) y (mem_univ y)
      simp only [sub_apply, toDual_apply_apply, ← inner_sub_left] at hs
      have hco := (is_l_smooth_on_univ_iff_gradient_cocoercive hc hL).mp hf
      have hdiv : ‖gradient f x-gradient f y‖^2 / (L : ℝ) ≤
          inner ℝ (gradient f x-gradient f y) (x-y) := by
        simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using hco.2 x y
      have hn := (div_le_iff₀ (show 0 < (L : ℝ) from hL)).mp hdiv
      have hLm : (L : ℝ) ≤ m := by linarith
      have hbound : m * (L : ℝ) * ‖x-y‖^2 ≤
          m * inner ℝ (gradient f x-gradient f y) (x-y) := by
        calc
          _ ≤ m*m*‖x-y‖^2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLm hm.le) (sq_nonneg _)
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hs hm.le]
      nlinarith [hbound, hn]
  calc
    _ = (m*(L : ℝ)*‖x-y‖^2 + ‖gradient f x-gradient f y‖^2)/(m+L) := by ring
    _ ≤ _ := (div_le_iff₀ hsum).mpr (by nlinarith [hnum])

