/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReasLib.Analysis.Convex.UniformConvexity
public import ReasLib.MeasureTheory.Integral.Primitive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Convexity of radial integrals

Integrating a nondecreasing function from zero to the norm of a
vector gives a convex function when the integrand is nonnegative
at zero. A strictly increasing integrand gives strict convexity
in a strictly convex normed space.

In a real inner-product space, a strictly increasing nonnegative
integrand gives uniform convexity on bounded convex sets. This
includes powers of the norm with exponent greater than one.
The constant integrand one gives the norm, whose midpoint gap
vanishes along any segment from zero to a nonzero vector.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapters 8 and 10.
-/

public section

universe u

section Normed

variable {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `ψ` is increasing with `ψ 0 ≥ 0`, then the radial primitive
`x ↦ ∫ t in 0..‖x‖, ψ t` is convex on the whole real seminormed space. -/
theorem convexOn_univ_radialIntegral (ψ : ℝ → ℝ) (hψmono : Monotone ψ) (hψ0 : 0 ≤ ψ 0) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ∫ t in 0..‖x‖, ψ t) := by
  let φ : ℝ → ℝ := fun s ↦ ∫ t in 0..s, ψ t
  have hφmono : MonotoneOn φ (Set.Ici 0) := intervalIntegral.monotoneOn_primitive_Ici_zero ψ hψmono hψ0
  have hφconv : ConvexOn ℝ Set.univ φ := intervalIntegral.convexOn_univ_primitive ψ hψmono
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hle_norm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    -- Convexity of the norm controls the radius of the affine combination.
    simpa [smul_eq_mul] using
      convexOn_univ_norm.2 (x := x) (y := y) (by simp) (by simp) ha hb hab
  have hweighted_nonneg : 0 ≤ a * ‖x‖ + b * ‖y‖ := by
    exact add_nonneg (mul_nonneg ha (norm_nonneg x)) (mul_nonneg hb (norm_nonneg y))
  have hmono_step :
      φ ‖a • x + b • y‖ ≤ φ (a * ‖x‖ + b * ‖y‖) :=
    hφmono (norm_nonneg _) hweighted_nonneg hle_norm
  have hconv_step :
      φ (a * ‖x‖ + b * ‖y‖) ≤ a * φ ‖x‖ + b * φ ‖y‖ := by
    -- Apply convexity of the scalar primitive at the two radii.
    simpa [φ, smul_eq_mul] using hφconv.2 (x := ‖x‖) (y := ‖y‖) (by simp) (by simp) ha hb hab
  -- Chaining the norm bound with scalar convexity proves convexity of the radial primitive.
  exact hmono_step.trans hconv_step

end Normed

section StrictConvex

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [StrictConvexSpace ℝ H]

/-- If `ψ` is strictly increasing and `ψ 0 ≥ 0`, then the radial primitive
`x ↦ ∫ t in 0..‖x‖, ψ t` is strictly convex on the whole space of a strictly convex real normed
space. -/
theorem strictConvexOn_univ_radialIntegral (ψ : ℝ → ℝ) (hψstrict : StrictMono ψ)
    (hψ0 : 0 ≤ ψ 0) :
    StrictConvexOn ℝ Set.univ (fun x : H ↦ ∫ t in 0..‖x‖, ψ t) := by
  let φ : ℝ → ℝ := fun s ↦ ∫ t in 0..s, ψ t
  have hφmono : MonotoneOn φ (Set.Ici 0) :=
    intervalIntegral.monotoneOn_primitive_Ici_zero ψ hψstrict.monotone hψ0
  have hφstrictMono : StrictMonoOn φ (Set.Ici 0) :=
    intervalIntegral.strictMonoOn_primitive_Ici_zero ψ hψstrict hψ0
  have hφstrictConv : StrictConvexOn ℝ Set.univ φ :=
    intervalIntegral.strictConvexOn_univ_primitive ψ hψstrict
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  by_cases hnorm : ‖x‖ = ‖y‖
  · have hlt_norm : ‖a • x + b • y‖ < ‖x‖ := by
      -- Equal radii allow strict convexity of the space to give a strict norm bound.
      refine norm_combo_lt_of_ne le_rfl ?_ hxy ha hb hab
      simp [hnorm]
    have hlt_φ : φ ‖a • x + b • y‖ < φ ‖x‖ :=
      hφstrictMono (norm_nonneg _) (norm_nonneg _) hlt_norm
    calc
      φ ‖a • x + b • y‖ < φ ‖x‖ := hlt_φ
      _ = a * φ ‖x‖ + b * φ ‖y‖ := by
        rw [← hnorm, ← add_mul, hab, one_mul]
  · have hle_norm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      -- When the radii differ, combine convexity of the norm with strict convexity of `φ`.
      simpa [smul_eq_mul] using
        convexOn_univ_norm.2 (x := x) (y := y) (by simp) (by simp) ha.le hb.le hab
    have hweighted_nonneg : 0 ≤ a * ‖x‖ + b * ‖y‖ := by
      exact add_nonneg (mul_nonneg ha.le (norm_nonneg x)) (mul_nonneg hb.le (norm_nonneg y))
    have hmono_step :
        φ ‖a • x + b • y‖ ≤ φ (a * ‖x‖ + b * ‖y‖) :=
      hφmono (norm_nonneg _) hweighted_nonneg hle_norm
    have hstrict_step :
        φ (a * ‖x‖ + b * ‖y‖) < a * φ ‖x‖ + b * φ ‖y‖ := by
      simpa [φ, smul_eq_mul] using hφstrictConv.2 (x := ‖x‖) (y := ‖y‖) (by simp) (by simp) hnorm ha hb hab
    exact lt_of_le_of_lt hmono_step hstrict_step

end StrictConvex

section UniformConvexity

open Set

/-- The radial primitive of the constant integrand `1` is the norm. Its midpoint Jensen gap
vanishes between zero and any nonzero vector, ruling out a modulus positive away from zero on
the segment joining them. -/
theorem not_exists_uniformConvexOn_segment_radialIntegral_const
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E} (hu : u ≠ 0) :
    ¬ ∃ ψ : ℝ → ℝ,
      (∀ ⦃r : ℝ⦄, r ≠ 0 → 0 < ψ r) ∧
        UniformConvexOn (segment ℝ (0 : E) u) ψ
          (fun x : E ↦ ∫ _ in 0..‖x‖, (1 : ℝ)) := by
  rintro ⟨ψ, hψ, hconv⟩
  have hmid := hconv.2 (left_mem_segment ℝ (0 : E) u) (right_mem_segment ℝ (0 : E) u)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp [intervalIntegral.integral_const, norm_smul, smul_eq_mul] at hmid
  have hpos := hψ (norm_ne_zero_iff.mpr hu)
  linarith

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : Set H}

/-- A strictly increasing nonnegative integrand gives a radial primitive that is uniformly
convex on every bounded convex subset of a real inner-product space, with a modulus positive
away from zero. Interval integrability gives continuity of the primitive even if the integrand
has jumps. -/
theorem exists_uniformConvexOn_radialIntegral_of_strictMono
    (φ : NNReal → NNReal) (hφ_strict : StrictMono φ)
    (hC_bounded : Bornology.IsBounded C) (hC_convex : Convex ℝ C) :
    ∃ ψ : ℝ → ℝ,
      (∀ ⦃r : ℝ⦄, r ≠ 0 → 0 < ψ r) ∧
        UniformConvexOn C ψ
          (fun x : H ↦ ∫ t in 0..‖x‖, (φ (Real.toNNReal t) : ℝ)) := by
  let e (t : ℝ) : ℝ := if t < 0 then (φ 0 : ℝ) + t else (φ (Real.toNNReal t) : ℝ)
  have he_nonneg (t : ℝ) (ht : 0 ≤ t) : e t = (φ (Real.toNNReal t) : ℝ) :=
    ite_eq_right ht.not_gt
  have he_strict : StrictMono e := by
    intro a b hab
    by_cases hb : b < 0
    · simpa [e, hb, hab.trans hb] using add_lt_add_left hab (φ 0 : ℝ)
    · have hb0 : 0 ≤ b := le_of_not_gt hb
      rw [he_nonneg b hb0]
      by_cases ha : a < 0
      · rw [show e a = (φ 0 : ℝ) + a from ite_eq_left ha]
        have hφb : φ 0 ≤ φ (Real.toNNReal b) := hφ_strict.monotone zero_le
        exact (add_lt_of_neg_right _ ha).trans_le (NNReal.coe_le_coe.mpr hφb)
      · have ha0 : 0 ≤ a := le_of_not_gt ha
        rw [he_nonneg a ha0]
        have hlt : Real.toNNReal a < Real.toNNReal b := NNReal.coe_lt_coe.mp (by
          simpa only [Real.coe_toNNReal a ha0, Real.coe_toNNReal b hb0] using hab)
        exact NNReal.coe_lt_coe.mpr (hφ_strict hlt)
  have he0 : 0 ≤ e 0 := by
    rw [he_nonneg 0 le_rfl]
    exact NNReal.coe_nonneg _
  let g (r : ℝ) := ∫ t in 0..r, e t
  have hg_cont : Continuous g :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ he_strict.monotone.intervalIntegrable) 0
  have hg_mono : StrictMonoOn g (Ici 0) :=
    intervalIntegral.strictMonoOn_primitive_Ici_zero e he_strict he0
  have hg_conv : StrictConvexOn ℝ (Ici 0) g :=
    (intervalIntegral.strictConvexOn_univ_primitive e he_strict).subset
      (subset_univ _) (convex_Ici _)
  have hfun : (fun x : H ↦ g ‖x‖) = (fun x : H ↦ ∫ t in 0..‖x‖, (φ (Real.toNNReal t) : ℝ)) := by
    funext x
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (norm_nonneg x)] at ht
    exact he_nonneg t ht.1
  simpa only [hfun] using
    exists_uniformConvexOn_comp_norm g hg_cont.continuousOn hg_mono hg_conv hC_bounded hC_convex

/-- For `p > 1`, the norm to the power `p` is uniformly convex on any bounded convex subset
of a real inner-product space, with a modulus positive away from zero. Its radial integrand
is `t ↦ p * t ^ (p - 1)` on the nonnegative ray. -/
theorem exists_uniformConvexOn_norm_rpow
    (hC_bounded : Bornology.IsBounded C) (hC_convex : Convex ℝ C) (p : ℝ) (hp : 1 < p) :
    ∃ ψ : ℝ → ℝ, (∀ ⦃r : ℝ⦄, r ≠ 0 → 0 < ψ r) ∧
      UniformConvexOn C ψ (fun x : H ↦ ‖x‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  let q : NNReal := ⟨p, hp0.le⟩
  let φ (t : NNReal) := q * t ^ (p - 1)
  have hφ : StrictMono φ := by
    intro a b hab
    exact mul_lt_mul_of_pos_left (NNReal.rpow_lt_rpow hab (sub_pos.mpr hp))
      (show 0 < q from hp0)
  have hfun : (fun x : H ↦ ∫ t in 0..‖x‖, (φ (Real.toNNReal t) : ℝ)) =
      (fun x : H ↦ ‖x‖ ^ p) := by
    funext x
    calc
      (∫ t in 0..‖x‖, (φ (Real.toNNReal t) : ℝ)) =
          ∫ t in 0..‖x‖, p * t ^ (p - 1) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (norm_nonneg x)] at ht
        have hq : (q : ℝ) = p := rfl
        simp only [φ, NNReal.coe_mul, NNReal.coe_rpow, hq, Real.coe_toNNReal t ht.1]
      _ = ‖x‖ ^ p := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          sub_add_cancel, Real.zero_rpow hp0.ne', sub_zero, mul_div_cancel₀ _ hp0.ne']
  simpa only [hfun] using
    exists_uniformConvexOn_radialIntegral_of_strictMono φ hφ hC_bounded hC_convex

end UniformConvexity
