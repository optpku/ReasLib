/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
-/

module

public import ReasLib.Analysis.Convex.SeminormSmooth
public import ReasLib.Analysis.Convex.Hessian.Operator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hessian criterion for convex smoothness in a norm

For a globally `C²` function in finite dimensions, convexity and
gradient Lipschitz continuity in the primal and dual norms are
equivalent to requiring the Hessian quadratic form in each direction
`h` to lie between zero and `L * (p h)^2`. A gradient pairing estimate
on the seminorm unit ball also holds for possibly degenerate
seminorms.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 2.
-/

public section

noncomputable section

universe u

open InnerProductSpace Set
open scoped Gradient SmoothConvex SeminormDualNorm

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p : Seminorm ℝ E} {L : NNReal} {f : E → ℝ}

/-- The affine line `s ↦ x + s • d` has derivative `d`. -/
private theorem line_hasDerivAt (x d : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
  simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const d).const_add x

/-- For a `C²` function, the derivative of the gradient paired with a fixed vector `u`
along an affine line is the Hessian applied to the line direction and paired with `u`. -/
private theorem scalarized_gradient_line_hasDerivAt
    (hf_C2 : ContDiff ℝ 2 f) (x d u : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ inner ℝ (∇ f (x + s • d)) u)
      (inner ℝ (hessian f (x + t • d) d) u) t := by
  have hgrad : HasFDerivAt (∇ f) (hessian f (x + t • d)) (x + t • d) := by
    rw [hessian_def]
    exact (hf_C2.contDiffAt (x := x + t • d)).differentiableAt_gradient_of_two.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ ∇ f (x + s • d)) (hessian f (x + t • d) d) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ x + s • d) t hgrad (line_hasDerivAt x d t)
  have hu : HasDerivAt (fun _ : ℝ ↦ u) 0 t := hasDerivAt_const t u
  simpa only [inner_zero_right, zero_add] using hline.inner ℝ hu

/-- A positive operator whose quadratic form is bounded by `L * (p v)^2` has
mixed pairings bounded in absolute value by `L * p d * p u`. -/
private theorem mixed_pairing_le_of_isPositive_and_quadratic_form_bound
    {A : E →L[ℝ] E}
    (hApos : A.IsPositive)
    (hAupper : ∀ v : E, inner ℝ (A v) v ≤ (L : ℝ) * (p v) ^ 2) :
    ∀ d u : E, |inner ℝ (A d) u| ≤ (L : ℝ) * p d * p u := by
  intro d u
  let B : LinearMap.BilinForm ℝ E := (innerₗ E).comp A.toLinearMap
  have hnonneg : ∀ v, 0 ≤ B v v := fun v ↦ hApos.inner_nonneg_left v
  have hsymm : LinearMap.IsSymm B := by
    rw [LinearMap.isSymm_def]
    intro v w
    change inner ℝ (A v) w = inner ℝ (A w) v
    exact (hApos.inner_left_eq_inner_right v w).trans (real_inner_comm _ _)
  have hsq : (inner ℝ (A d) u) ^ 2 ≤ inner ℝ (A d) d * inner ℝ (A u) u :=
    B.apply_sq_le_of_symm hnonneg hsymm d u
  have hprod :
      inner ℝ (A d) d * inner ℝ (A u) u ≤ ((L : ℝ) * p d * p u) ^ 2 := by
    calc
      _ ≤ ((L : ℝ) * (p d) ^ 2) * ((L : ℝ) * (p u) ^ 2) :=
        mul_le_mul (hAupper d) (hAupper u) (hApos.inner_nonneg_left u) (by positivity)
      _ = _ := by ring
  have hRnonneg : 0 ≤ (L : ℝ) * p d * p u :=
    mul_nonneg (mul_nonneg L.coe_nonneg (apply_nonneg p d)) (apply_nonneg p u)
  apply (sq_le_sq₀ (abs_nonneg _) hRnonneg).mp
  simpa only [sq_abs] using hsq.trans hprod

/-- If the Hessian quadratic form of a twice continuously differentiable function lies
between zero and `L * (q h)^2` in every direction `h`, then the gradient difference
between `y` and `z` pairs with every vector of the closed `q`-unit ball by at most
`L * q (y - z)`. The seminorm may be degenerate and `L` is real. -/
theorem gradient_pairing_le_of_hessian_quadratic_form_bounded
    (q : Seminorm ℝ E) {L : ℝ} (hf_C2 : ContDiff ℝ 2 f)
    (hquad : ∀ x h : E,
      0 ≤ inner ℝ (hessian f x h) h ∧ inner ℝ (hessian f x h) h ≤ L * (q h) ^ 2)
    {y z u : E} (hu : q u ≤ 1) :
    inner ℝ (∇ f y - ∇ f z) u ≤ L * q (y - z) := by
  let d : E := y - z
  let K : NNReal := ⟨max L 0, le_max_right L 0⟩
  have hpos (x : E) : (hessian f x).IsPositive :=
    (ContinuousLinearMap.isPositive_iff' (hessian f x)).2
      ⟨hessian_isSelfAdjoint (hf_C2.contDiffAt (x := x)), fun h ↦ (hquad x h).1⟩
  have hupper (x h : E) : inner ℝ (hessian f x h) h ≤ (K : ℝ) * (q h) ^ 2 :=
    (hquad x h).2.trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (sq_nonneg _))
  have hK : (K : ℝ) * q d = L * q d := by
    by_cases hL : 0 ≤ L
    · change max L 0 * q d = L * q d
      rw [max_eq_left hL]
    · -- A negative coefficient forces the seminorm to vanish.
      have hd : q d = 0 := by
        by_contra hne
        have hd_pos : 0 < q d := lt_of_le_of_ne (apply_nonneg q d) (Ne.symm hne)
        exact (not_lt_of_ge ((hquad z d).1.trans (hquad z d).2))
          (mul_neg_of_neg_of_pos (lt_of_not_ge hL) (pow_pos hd_pos 2))
      simp only [hd, mul_zero]
  let ψ : ℝ → ℝ := fun t ↦ inner ℝ (∇ f (z + t • d)) u
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt ψ (inner ℝ (hessian f (z + t • d) d) u) (Icc (0 : ℝ) 1) t :=
    fun t _ ↦ (scalarized_gradient_line_hasDerivAt hf_C2 z d u t).hasDerivWithinAt
  have hψ_bound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖inner ℝ (hessian f (z + t • d) d) u‖ ≤ (K : ℝ) * q d := by
    intro t _
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (K : ℝ) * q d * q u :=
        mixed_pairing_le_of_isPositive_and_quadratic_form_bound
          (p := q) (L := K) (hpos (z + t • d)) (hupper (z + t • d)) d u
      _ ≤ (K : ℝ) * q d * 1 :=
        mul_le_mul_of_nonneg_left hu (mul_nonneg K.coe_nonneg (apply_nonneg q d))
      _ = _ := mul_one _
  have hsegment := norm_image_sub_le_of_norm_deriv_le_segment_01' hψ_deriv hψ_bound
  have hend : z + d = y := by
    dsimp [d]
    abel
  have hrewrite : ψ 1 - ψ 0 = inner ℝ (∇ f y - ∇ f z) u := by
    simp only [ψ, one_smul, zero_smul, add_zero, hend, inner_sub_left]
  rw [hrewrite, Real.norm_eq_abs, hK] at hsegment
  exact (abs_le.mp hsegment).2

end

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]
variable {p : Seminorm ℝ E} [Seminorm.IsNorm p] {L : NNReal} {f : E → ℝ}

namespace ConvexC1SeminormSmooth

/-- For a twice continuously differentiable smooth convex objective, the Hessian
quadratic form in direction `h` is at most the smoothness constant times `(p h)^2`. -/
theorem hessian_quadratic_form_upper_bound
    (hf : f ∈ Set.ofPred (ConvexC1SeminormSmooth p L)) (hf_C2 : ContDiff ℝ 2 f) (x h : E) :
    inner ℝ (hessian f x h) h ≤ (L : ℝ) * (p h) ^ 2 := by
  let φ : ℝ → ℝ := fun s ↦ inner ℝ (∇ f (x + s • h)) h
  have hφ_lip : LipschitzWith ⟨(L : ℝ) * (p h) ^ 2, by positivity⟩ φ := by
    refine LipschitzWith.of_dist_le_mul ?_
    intro s t
    have hsub : (x + s • h) - (x + t • h) = (s - t) • h := by
      rw [sub_smul]
      abel
    calc
      dist (φ s) (φ t)
          = |inner ℝ (∇ f (x + s • h) - ∇ f (x + t • h)) h| := by
            simp only [Real.dist_eq, inner_sub_left, φ]
      _ ≤ ‖∇ f (x + s • h) - ∇ f (x + t • h)‖[p,*] * p h :=
        Seminorm.abs_inner_le_dualNorm_mul h _
      _ ≤ ((L : ℝ) * p ((x + s • h) - (x + t • h))) * p h :=
        mul_le_mul_of_nonneg_right
          (hf.dualNorm_gradient_sub_le (x + s • h) (x + t • h)) (apply_nonneg p h)
      _ = ((L : ℝ) * (p h) ^ 2) * dist s t := by
        rw [hsub, map_smul_eq_mul, Real.norm_eq_abs, Real.dist_eq]
        ring
  have hderiv_eq : deriv φ 0 = inner ℝ (hessian f x h) h := by
    simpa only [φ, zero_smul, add_zero] using
      (scalarized_gradient_line_hasDerivAt (f := f) hf_C2 x h h 0).deriv
  have hderiv_bound : |deriv φ 0| ≤ (L : ℝ) * (p h) ^ 2 := by
    rw [← Real.norm_eq_abs]
    exact norm_deriv_le_of_lipschitz (x₀ := 0) hφ_lip
  rw [hderiv_eq] at hderiv_bound
  exact (abs_le.mp hderiv_bound).2

/-- A globally `C²` convex objective belongs to the seminorm-smooth class if its
Hessian quadratic form in each direction `h` is bounded above by `L * (p h)^2`. -/
theorem of_convexOn_hessian_quadratic_form_upper_bound
    (hf_C2 : ContDiff ℝ 2 f) (hconvex : ConvexOn ℝ Set.univ f)
    (hupper : ∀ x h : E,
      inner ℝ (hessian f x h) h ≤ (L : ℝ) * (p h) ^ 2) :
    f ∈ Set.ofPred (ConvexC1SeminormSmooth p L) := by
  have hpos : ∀ z : E, (hessian f z).IsPositive := fun z ↦
    (Hessian.convexOn_iff_hessian_isPositive isOpen_univ convex_univ hf_C2.contDiffOn).mp
      hconvex z (mem_univ z)
  have hf_C1 : ContDiff ℝ 1 f := hf_C2.of_le (by norm_num)
  refine ⟨⟨hf_C1.contDiffOn, hconvex⟩, ?_, ?_⟩
  · intro x _
    exact (hf_C1.differentiable one_ne_zero x).hasGradientAt
  · intro x _ y _
    let d : E := x - y
    refine Seminorm.dualNorm_le_of_unit_ball_pairing_bound ?_
    intro u hu
    let ψ : ℝ → ℝ := fun t ↦ inner ℝ (∇ f (y + t • d)) u
    have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt ψ (inner ℝ (hessian f (y + t • d) d) u) (Icc (0 : ℝ) 1) t :=
      fun t _ ↦ (scalarized_gradient_line_hasDerivAt hf_C2 y d u t).hasDerivWithinAt
    have hψ_bound : ∀ t ∈ Ico (0 : ℝ) 1,
        ‖inner ℝ (hessian f (y + t • d) d) u‖ ≤ (L : ℝ) * p d := by
      intro t _
      rw [Real.norm_eq_abs]
      calc
        _ ≤ (L : ℝ) * p d * p u :=
          mixed_pairing_le_of_isPositive_and_quadratic_form_bound
            (hpos (y + t • d)) (hupper (y + t • d)) d u
        _ ≤ (L : ℝ) * p d * 1 :=
          mul_le_mul_of_nonneg_left hu (mul_nonneg L.coe_nonneg (apply_nonneg p d))
        _ = _ := mul_one _
    have hsegment := norm_image_sub_le_of_norm_deriv_le_segment_01' hψ_deriv hψ_bound
    have hend : y + d = x := by
      dsimp [d]
      abel
    have hrewrite : ψ 1 - ψ 0 = inner ℝ (∇ f x - ∇ f y) u := by
      simp only [ψ, one_smul, zero_smul, add_zero, hend, inner_sub_left]
    rw [hrewrite, Real.norm_eq_abs] at hsegment
    exact (abs_le.mp hsegment).2

end ConvexC1SeminormSmooth

/-- A globally `C²` function on a finite-dimensional real inner-product space belongs to
`𝓕[L, p]¹¹` if and only if in every direction `h` its Hessian quadratic form is between
zero and `L * (p h)^2` at every point. -/
theorem convexC1SeminormSmooth_iff_hessian_quadratic_form_bounded
    (hf_C2 : ContDiff ℝ 2 f) :
    f ∈ Set.ofPred (ConvexC1SeminormSmooth p L) ↔
      ∀ x h : E,
        0 ≤ inner ℝ (hessian f x h) h ∧
          inner ℝ (hessian f x h) h ≤ (L : ℝ) * (p h) ^ 2 := by
  have hconvex_iff : ConvexOn ℝ Set.univ f ↔
      ∀ x ∈ Set.univ, ∀ h : E, 0 ≤ inner ℝ (hessian f x h) h :=
    convexOn_iff_hessian_quadratic_form_nonneg isOpen_univ convex_univ hf_C2.contDiffOn
  constructor
  · intro hf x h
    exact ⟨(hconvex_iff.mp hf.convexOn) x (mem_univ x) h,
      ConvexC1SeminormSmooth.hessian_quadratic_form_upper_bound hf hf_C2 x h⟩
  · intro hquad
    exact ConvexC1SeminormSmooth.of_convexOn_hessian_quadratic_form_upper_bound hf_C2
      (hconvex_iff.mpr (fun x _ h ↦ (hquad x h).1)) (fun x h ↦ (hquad x h).2)

namespace ConvexC2SeminormSmooth

/-- Whole-space `C²` smooth convexity is equivalent to twice continuous differentiability
and a Hessian quadratic form between zero and `L * (p h)^2` at every point and direction `h`. -/
theorem iff_contDiff_and_hessian_quadratic_form_bounded :
    ConvexC2SeminormSmooth p L f ↔
      ContDiff ℝ 2 f ∧
        ∀ x h : E,
          0 ≤ inner ℝ (hessian f x h) h ∧
            inner ℝ (hessian f x h) h ≤ (L : ℝ) * (p h) ^ 2 := by
  constructor
  · rintro ⟨hf11, hfC2⟩
    exact
      ⟨hfC2,
        (convexC1SeminormSmooth_iff_hessian_quadratic_form_bounded hfC2).mp hf11⟩
  · rintro ⟨hfC2, hquad⟩
    exact
      ⟨(convexC1SeminormSmooth_iff_hessian_quadratic_form_bounded hfC2).mpr hquad, hfC2⟩

/-- For a whole-space `C²` smooth convex objective, the Hessian quadratic form at `x` in
direction `h` is nonnegative and at most `L * (p h)^2`. -/
theorem hessian_quadratic_form_bounded
    (hf : ConvexC2SeminormSmooth p L f) (x h : E) :
    0 ≤ inner ℝ (hessian f x h) h ∧
      inner ℝ (hessian f x h) h ≤ (L : ℝ) * (p h) ^ 2 :=
  (iff_contDiff_and_hessian_quadratic_form_bounded.mp hf).2 x h

end ConvexC2SeminormSmooth

end
