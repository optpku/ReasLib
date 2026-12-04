/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Optimization.Algorithms.ProximalGradient.Iteration
public import ReasLib.Optimization.Algorithms.Stepsize.ProximalGradient
public import ReasLib.Optimization.Proximal.Nonexpansive
public import ReasLib.Analysis.Calculus.LSmooth
public import ReasLib.Analysis.Calculus.LSmooth.Cocoercive
public import ReasLib.Analysis.Convex.FunctionScaling
import ReasLib.Optimization.Algorithms.ProximalGradient.Stepsize
import ReasLib.Algebra.Order.Ring.QuadraticError
import ReasLib.Analysis.Calculus.LSmooth.Cocoercive
import ReasLib.Analysis.InnerProductSpace.Cocoercive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Lipschitz and cocoercivity bounds for proximal gradient

For smoothness constant `Lf` and curvature `L`, the gradient mapping
on the interior of the effective domain is `(2L + Lf)`-Lipschitz.
With a globally convex `L`-smooth term, the proximal-gradient update
at step length `1 / L` is nonexpansive, and the gradient-mapping
norm is nonincreasing along the fixed-step trajectory. In that setting
the mapping is also `3 / (4L)`-cocoercive and `4L / 3`-Lipschitz.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f g : E → EReal} {Lf : NNReal}
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
  [Fact (is_convex_function g)]

private theorem prox_grad_operator_norm_sub_le_forward_point
    (L : PosReal) (x y : interior (effective_domain f)) :
      ‖T[L, f, g] x - T[L, f, g] y‖ ≤
        ‖(((x : E) - (1 / L : ℝ) • ∇ (fun z ↦ (f z).toReal) (x : E)) -
            ((y : E) - (1 / L : ℝ) • ∇ (fun z ↦ (f z).toReal) (y : E)))‖ := by
  have prox_grad_operator_eq_scaled_prox_singleton :
      ∀ x : interior (effective_domain f),
        prox[((((1 / L : PosReal) : EReal) • g))]
            ((x : E) - (1 / L : ℝ) • ∇ (fun y ↦ (f y).toReal) (x : E)) =
          {T[L, f, g] x} := by
    intro x
    simpa [proximal_gradient_step] using
      (prox_grad_operator_eq_singleton f g L x)
  let hg_closed : LowerSemicontinuous g := Fact.out
  let hg_convex : is_convex_function g := Fact.out
  let hg_scaled :=
    scaled_function_proper_closed_convex_of_pos g inferInstance hg_closed hg_convex
      ⟨1 / (L : ℝ), by
        change (0 : ℝ) < 1 / (L : ℝ)
        exact one_div_pos.mpr L.2⟩
  simpa using
    (@prox_eq_singleton_nonexpansive E _ _
      ((((1 / L : PosReal) : EReal) • g))
      ((x : E) - (1 / L : ℝ) • ∇ (fun z ↦ (f z).toReal) (x : E))
      ((y : E) - (1 / L : ℝ) • ∇ (fun z ↦ (f z).toReal) (y : E))
      (T[L, f, g] x)
      (T[L, f, g] y)
      hg_scaled.1
      hg_scaled.2.1
      hg_scaled.2.2
      (prox_grad_operator_eq_scaled_prox_singleton x)
      (prox_grad_operator_eq_scaled_prox_singleton y))

/-- For an `L_f`-smooth function on the effective-domain interior, the proximal-gradient mapping is Lipschitz with constant `2L + L_f`. -/
theorem gradient_mapping_lipschitz
    (hf_smooth :
      is_l_smooth_on (fun x ↦ (f x).toReal) (interior (effective_domain f)) Lf)
    (L : PosReal) :
    LipschitzWith (2 * PosReal.toNNReal L + Lf) (G[L, f, g]) := by
  have forward_gradient_point_norm_sub_le :
      ∀ x y : interior (effective_domain f),
        ‖(((x : E) - (1 / L : ℝ) • ∇ (fun z ↦ (f z).toReal) (x : E)) -
            ((y : E) - (1 / L : ℝ) • ∇ (fun z ↦ (f z).toReal) (y : E)))‖ ≤
          (1 + (Lf : ℝ) / (L : ℝ)) * ‖(x : E) - y‖ := by
    rw [is_l_smooth_on_iff_forall_norm_sub_le] at hf_smooth
    intro x y
    have hgrad :
        ‖∇ (fun z ↦ (f z).toReal) (x : E) - ∇ (fun z ↦ (f z).toReal) (y : E)‖ ≤
          (Lf : ℝ) * ‖(x : E) - y‖ :=
      hf_smooth.2 (x : E) x.2 (y : E) y.2
    have hLinv_nonneg : 0 ≤ (1 / (L : ℝ)) := by
      exact le_of_lt (one_div_pos.mpr L.2)
    have hscaled :
        ‖(1 / (L : ℝ)) •
            (∇ (fun z ↦ (f z).toReal) (x : E) -
              ∇ (fun z ↦ (f z).toReal) (y : E))‖ ≤
          ((Lf : ℝ) / (L : ℝ)) * ‖(x : E) - y‖ := by
      calc
        ‖(1 / (L : ℝ)) •
            (∇ (fun z ↦ (f z).toReal) (x : E) -
              ∇ (fun z ↦ (f z).toReal) (y : E))‖
            = (1 / (L : ℝ)) *
                ‖∇ (fun z ↦ (f z).toReal) (x : E) -
                    ∇ (fun z ↦ (f z).toReal) (y : E)‖ := by
              rw [norm_smul, Real.norm_of_nonneg hLinv_nonneg]
        _ ≤ (1 / (L : ℝ)) * ((Lf : ℝ) * ‖(x : E) - y‖) := by
              gcongr
        _ = ((Lf : ℝ) / (L : ℝ)) * ‖(x : E) - y‖ := by
              ring
    calc
      ‖(((x : E) - (1 / L : ℝ) • ∇ (fun z ↦ (f z).toReal) (x : E)) -
            ((y : E) - (1 / L : ℝ) • ∇ (fun z ↦ (f z).toReal) (y : E)))‖
          ≤ ‖(x : E) - y‖ +
              ‖(1 / (L : ℝ)) •
                (∇ (fun z ↦ (f z).toReal) (x : E) -
                  ∇ (fun z ↦ (f z).toReal) (y : E))‖ := by
            simpa [smul_sub, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
              (norm_sub_le
                ((x : E) - y)
                ((1 / (L : ℝ)) •
                  (∇ (fun z ↦ (f z).toReal) (x : E) -
                    ∇ (fun z ↦ (f z).toReal) (y : E))))
      _ ≤ ‖(x : E) - y‖ + (((Lf : ℝ) / (L : ℝ)) * ‖(x : E) - y‖) := by
            gcongr
      _ = (1 + (Lf : ℝ) / (L : ℝ)) * ‖(x : E) - y‖ := by
            ring
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hL_nonneg : 0 ≤ (L : ℝ) := le_of_lt L.2
  have hcoeff_nonneg : 0 ≤ ((2 : ℝ) * (L : ℝ) + (Lf : ℝ)) := by
    positivity
  have hstep :
      ‖T[L, f, g] x - T[L, f, g] y‖ ≤
        (1 + (Lf : ℝ) / (L : ℝ)) * ‖(x : E) - y‖ := by
    exact le_trans
      (prox_grad_operator_norm_sub_le_forward_point (g := g) L x y)
      (forward_gradient_point_norm_sub_le x y)
  have hresidual :
      ‖G[L, f, g] x - G[L, f, g] y‖ ≤
        (((2 : ℝ) * (L : ℝ)) + (Lf : ℝ)) * ‖(x : E) - y‖ := by
    rw [gradient_mapping_apply, gradient_mapping_apply]
    calc
      ‖(L : ℝ) • ((x : E) - T[L, f, g] x) - (L : ℝ) • ((y : E) - T[L, f, g] y)‖
          = (L : ℝ) * ‖((x : E) - y) - (T[L, f, g] x - T[L, f, g] y)‖ := by
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg hL_nonneg]
            congr 1
            abel
      _ ≤ (L : ℝ) * (‖(x : E) - y‖ + ‖T[L, f, g] x - T[L, f, g] y‖) := by
            gcongr
            exact norm_sub_le ((x : E) - y) (T[L, f, g] x - T[L, f, g] y)
      _ ≤ (L : ℝ) * (‖(x : E) - y‖ + (1 + (Lf : ℝ) / (L : ℝ)) * ‖(x : E) - y‖) := by
            gcongr
      _ = (((2 : ℝ) * (L : ℝ)) + (Lf : ℝ)) * ‖(x : E) - y‖ := by
            field_simp [show (L : ℝ) ≠ 0 from L.2.ne']
            ring
  simpa [Subtype.dist_eq, dist_eq_norm, Real.toNNReal_of_nonneg hcoeff_nonneg] using hresidual

/-- If the smoothness constant equals the positive stepsize parameter `L`, the proximal-gradient mapping is Lipschitz with constant `3L`. -/
theorem gradient_mapping_lipschitz_at_smoothness_constant
    (L : PosReal)
    (hf_smooth :
      is_l_smooth_on (fun x ↦ (f x).toReal) (interior (effective_domain f))
        (PosReal.toNNReal L)) :
    LipschitzWith (3 * PosReal.toNNReal L) (G[L, f, g]) := by
  have hcoeff :
      3 * PosReal.toNNReal L =
        2 * PosReal.toNNReal L + PosReal.toNNReal L := by
    ext
    ring_nf
  rw [hcoeff]
  exact gradient_mapping_lipschitz hf_smooth L

/-- For a proper lower semicontinuous convex penalty, the proximal set of the penalty
scaled by `1/L` at the forward-gradient point is the singleton containing the proximal-gradient
update, where `L > 0`. -/
theorem prox_gradient_operator_eq_singleton
    (f : E → ℝ) (g : E → EReal) (L : PosReal)
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)] (x : E) :
    prox[((((1 / L : PosReal) : EReal) • g))] (x - (1 / (L : ℝ)) • ∇ f x) =
      {T[L; f, g] x} := by
  simpa [proximal_gradient_step] using!
    (prox_grad_operator_eq_singleton f.toEReal g L
      (interior_effective_domain_point_of_real f x))

private theorem gradient_difference_sq_le_of_convex_l_smooth
    (f : E → ℝ) (L : PosReal)
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_smooth : is_l_smooth_on f Set.univ (PosReal.toNNReal L))
    (x y : E) :
    ‖∇ f y - ∇ f x‖ ^ (2 : ℕ) ≤
      (L : ℝ) *
        inner ℝ (∇ f y - ∇ f x) (y - x) := by
  have hcoco :
      (1 / (L : ℝ)) * ‖∇ f y - ∇ f x‖ ^ (2 : ℕ) ≤
        inner ℝ (∇ f y - ∇ f x) (y - x) := by
    simpa using
      (gradient_cocoercive_of_convex_l_smooth_posReal
        (E := E) L hf_convex hf_smooth) y x
  have hmul := mul_le_mul_of_nonneg_left hcoco (le_of_lt L.2)
  have hL : (L : ℝ) * (1 / (L : ℝ)) = 1 := by
    field_simp [show (L : ℝ) ≠ 0 from L.2.ne']
  -- Multiply the cocoercivity estimate by `L`.
  calc
    ‖∇ f y - ∇ f x‖ ^ (2 : ℕ) =
        ((L : ℝ) * (1 / (L : ℝ))) *
          ‖∇ f y - ∇ f x‖ ^ (2 : ℕ) := by
            rw [hL, one_mul]
    _ = (L : ℝ) *
          ((1 / (L : ℝ)) * ‖∇ f y - ∇ f x‖ ^ (2 : ℕ)) := by
            rw [mul_assoc]
    _ ≤ (L : ℝ) *
          inner ℝ (∇ f y - ∇ f x) (y - x) := hmul

/-- For a convex, globally `L`-smooth function with `L > 0`, the squared gradient
difference between the proximal-gradient update and the input is bounded by `L` times its inner
product with the update displacement. -/
theorem convex_smooth_gradient_difference_sq_le
    (f : E → ℝ) (g : E → EReal) (L : PosReal)
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_smooth : is_l_smooth_on f Set.univ (PosReal.toNNReal L))
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)] (x : E) :
    ‖∇ f (T[L; f, g] x) - ∇ f x‖ ^ (2 : ℕ) ≤
      (L : ℝ) *
        inner ℝ (∇ f (T[L; f, g] x) - ∇ f x) (T[L; f, g] x - x) := by
  exact gradient_difference_sq_le_of_convex_l_smooth f L hf_convex hf_smooth x (T[L; f, g] x)

private theorem forward_gradient_points_norm_sub_le
    (f : E → ℝ) (L : PosReal)
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_smooth : is_l_smooth_on f Set.univ (PosReal.toNNReal L))
    (x y : E) :
    ‖(x - (1 / (L : ℝ)) • ∇ f x) -
        (y - (1 / (L : ℝ)) • ∇ f y)‖ ≤
      ‖x - y‖ := by
  let a := ∇ f y - ∇ f x
  let b := y - x
  have hgrad :
      ‖a‖ ^ (2 : ℕ) ≤ (L : ℝ) * inner ℝ a b := by
    simpa [a, b] using
      gradient_difference_sq_le_of_convex_l_smooth f L hf_convex hf_smooth x y
  have hsq :
      ‖((1 / (L : ℝ)) • a) - b‖ ^ (2 : ℕ) ≤ ‖b‖ ^ (2 : ℕ) := by
    -- Expand the squared norm and reduce to the scalar inequality coming from `hgrad`.
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr L.2), pow_two, inner_smul_left]
    simp only [starRingEnd_apply]
    have hLinv_nonneg : 0 ≤ (1 / (L : ℝ)) := le_of_lt (one_div_pos.mpr L.2)
    have hLinv : (1 / (L : ℝ)) * (L : ℝ) = 1 := by
      field_simp [show (L : ℝ) ≠ 0 from L.2.ne']
    have hdiv :
        (1 / (L : ℝ)) * ‖a‖ ^ (2 : ℕ) ≤ inner ℝ a b := by
      have hmul := mul_le_mul_of_nonneg_left hgrad hLinv_nonneg
      calc
        (1 / (L : ℝ)) * ‖a‖ ^ (2 : ℕ) ≤
            (1 / (L : ℝ)) * ((L : ℝ) * inner ℝ a b) := hmul
        _ = ((1 / (L : ℝ)) * (L : ℝ)) * inner ℝ a b := by rw [mul_assoc]
        _ = inner ℝ a b := by rw [hLinv, one_mul]
    have hinner_nonneg : 0 ≤ inner ℝ a b := by
      have hleft_nonneg : 0 ≤ (1 / (L : ℝ)) * ‖a‖ ^ (2 : ℕ) := by
        exact mul_nonneg hLinv_nonneg (sq_nonneg ‖a‖)
      exact le_trans hleft_nonneg hdiv
    have hdiv' :
        (1 / (L : ℝ)) * ((1 / (L : ℝ)) * ‖a‖ ^ (2 : ℕ)) ≤
          (1 / (L : ℝ)) * inner ℝ a b := by
      exact mul_le_mul_of_nonneg_left hdiv hLinv_nonneg
    have hsq_aux :
        (1 / (L : ℝ)) * ‖a‖ * ((1 / (L : ℝ)) * ‖a‖) ≤
          (1 / (L : ℝ)) * inner ℝ a b := by
      nlinarith [hdiv', norm_nonneg a]
    have hs_nonneg : 0 ≤ (1 / (L : ℝ)) * inner ℝ a b := by
      exact mul_nonneg hLinv_nonneg hinner_nonneg
    have htwice :
        (1 / (L : ℝ)) * ‖a‖ * ((1 / (L : ℝ)) * ‖a‖) ≤
          2 * ((1 / (L : ℝ)) * inner ℝ a b) := by
      nlinarith [hsq_aux, hs_nonneg]
    have hcore :
        (1 / (L : ℝ)) * ‖a‖ * ((1 / (L : ℝ)) * ‖a‖) -
          2 * ((1 / (L : ℝ)) * inner ℝ a b) ≤ 0 := by
      linarith [htwice]
    have hcore' :
        (1 / (L : ℝ)) * ‖a‖ * ((1 / (L : ℝ)) * ‖a‖) -
          2 * (star (1 / (L : ℝ)) * inner ℝ a b) ≤ 0 := by
      simpa using hcore
    linarith [hcore']
  have hnorm :
      ‖((1 / (L : ℝ)) • a) - b‖ ≤ ‖b‖ := by
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hforward :
      (x - (1 / (L : ℝ)) • ∇ f x) -
          (y - (1 / (L : ℝ)) • ∇ f y) =
        ((1 / (L : ℝ)) • a) - b := by
    simp [a, b, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  -- Express the estimate in terms of the forward-gradient points.
  calc
    ‖(x - (1 / (L : ℝ)) • ∇ f x) -
        (y - (1 / (L : ℝ)) • ∇ f y)‖ =
        ‖((1 / (L : ℝ)) • a) - b‖ := by
          rw [hforward]
    _ ≤ ‖b‖ := hnorm
    _ = ‖x - y‖ := by
          simp [b, norm_sub_rev]

/-- For a convex, globally `L`-smooth function with `L > 0`, the forward-gradient
points at the input and its proximal-gradient update are separated by at most the length of
the update, using step length `1/L`. -/
theorem prox_gradient_forward_points_dist_le_step
    (f : E → ℝ) (g : E → EReal) (L : PosReal)
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_smooth : is_l_smooth_on f Set.univ (PosReal.toNNReal L))
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)] (x : E) :
    ‖(x - (1 / (L : ℝ)) • ∇ f x) -
        (T[L; f, g] x - (1 / (L : ℝ)) • ∇ f (T[L; f, g] x))‖ ≤
      ‖x - T[L; f, g] x‖ := by
  exact forward_gradient_points_norm_sub_le f L hf_convex hf_smooth x (T[L; f, g] x)

/-- For a convex, globally `L`-smooth term and a proper lower semicontinuous convex
penalty, the proximal-gradient operator with step length `1/L` is nonexpansive for `L > 0`. -/
theorem lipschitzWith_prox_gradient_operator
    (f : E → ℝ) (g : E → EReal) (L : PosReal)
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_smooth : is_l_smooth_on f Set.univ (PosReal.toNNReal L))
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)] :
    LipschitzWith 1 (prox_gradient_operator f g L) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hprox :
      ‖T[L; f, g] x - T[L; f, g] y‖ ≤
        ‖(x - (1 / (L : ℝ)) • ∇ f x) - (y - (1 / (L : ℝ)) • ∇ f y)‖ := by
    simpa using!
      (prox_grad_operator_norm_sub_le_forward_point (g := g) L
        (interior_effective_domain_point_of_real f x)
        (interior_effective_domain_point_of_real f y))
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    hprox.trans (forward_gradient_points_norm_sub_le f L hf_convex hf_smooth x y)

/-- For a convex, globally `L`-smooth term and a proper lower semicontinuous convex
penalty, successive proximal-gradient step lengths are nonincreasing at the fixed step
length `1/L`, where `L > 0`. -/
theorem prox_gradient_step_distance_monotone
    (f : E → ℝ) (g : E → EReal) (L : PosReal)
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_smooth : is_l_smooth_on f Set.univ (PosReal.toNNReal L))
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)] (x : E) :
    ‖T[L; f, g] x - T[L; f, g] (T[L; f, g] x)‖ ≤ ‖x - T[L; f, g] x‖ := by
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    (lipschitzWith_prox_gradient_operator f g L hf_convex hf_smooth).dist_le_mul
      x (T[L; f, g] x)

/-- For a convex, globally `L`-smooth term and a proper lower semicontinuous convex
penalty, one proximal-gradient update of length parameter `1/L` does not increase the norm
of the gradient mapping, where `L > 0`. -/
theorem prox_grad_step_gradient_mapping_norm_monotone
    (f : E → ℝ) (g : E → EReal) (L : PosReal)
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_smooth : is_l_smooth_on f Set.univ (PosReal.toNNReal L))
    [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
    [Fact (is_convex_function g)] (x : E) :
    ‖G[L; f, g] (T[L; f, g] x)‖ ≤ ‖G[L; f, g] x‖ := by
  let xPlus := T[L; f, g] x
  let xNext := T[L; f, g] xPlus
  have hstep :
      ‖xPlus - xNext‖ ≤ ‖x - xPlus‖ := by
    -- First compare the lengths of two consecutive prox-gradient steps.
    simpa [xPlus, xNext] using
      prox_gradient_step_distance_monotone
        f g L hf_convex hf_smooth x
  have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt L.2)
  have hGxPlus :
      ‖G[L; f, g] xPlus‖ = (L : ℝ) * ‖xPlus - xNext‖ := by
    -- Rewrite the residual at `x⁺` as the scaled step `L (x⁺ - x⁺⁺)`.
    calc
      ‖G[L; f, g] xPlus‖ =
          ‖(L : ℝ) •
              ((interior_effective_domain_point_of_real f xPlus : E) -
                T[L, f.toEReal, g] (interior_effective_domain_point_of_real f xPlus))‖ := by
            rw [prox_gradient_mapping_apply, gradient_mapping_apply]
      _ = (L : ℝ) *
            ‖(interior_effective_domain_point_of_real f xPlus : E) -
              T[L, f.toEReal, g] (interior_effective_domain_point_of_real f xPlus)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt L.2)]
      _ = (L : ℝ) * ‖xPlus - xNext‖ := by
            congr 1
  have hGx :
      ‖G[L; f, g] x‖ = (L : ℝ) * ‖x - xPlus‖ := by
    -- The same residual rewrite at the original point gives the right-hand side.
    calc
      ‖G[L; f, g] x‖ =
          ‖(L : ℝ) •
              ((interior_effective_domain_point_of_real f x : E) -
                T[L, f.toEReal, g] (interior_effective_domain_point_of_real f x))‖ := by
            rw [prox_gradient_mapping_apply, gradient_mapping_apply]
      _ = (L : ℝ) *
            ‖(interior_effective_domain_point_of_real f x : E) -
              T[L, f.toEReal, g] (interior_effective_domain_point_of_real f x)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (le_of_lt L.2)]
      _ = (L : ℝ) * ‖x - xPlus‖ := by
            congr 1
  -- After both residual rewrites, the theorem is exactly the step-length monotonicity above.
  calc
    ‖G[L; f, g] (T[L; f, g] x)‖ = ‖G[L; f, g] xPlus‖ := by simp [xPlus]
    _ = (L : ℝ) * ‖xPlus - xNext‖ := hGxPlus
    _ ≤ (L : ℝ) * ‖x - xPlus‖ := hmul
    _ = ‖G[L; f, g] x‖ := hGx.symm

end

section ConstantStepsize

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {f : E → ℝ} {g : E → EReal} {Lf : NNReal}
variable {x : ℕ → E} {L : ℕ → PosReal}

/-- For a globally convex, `Lf`-smooth term `f` and a proper lower semicontinuous convex
penalty `g`, the gradient-mapping norm is nonincreasing at successive iterates of a
proximal-gradient trajectory with constant curvature `L k = Lf` and step length `1 / Lf`. -/
theorem proximal_gradient_mapping_norm_nonincreasing_of_constant_stepsize
    [hg_proper : IsProperExtendedRealFunction g] [hg_closed : Fact (LowerSemicontinuous g)]
    [hg_convex : Fact (is_convex_function g)]
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_smooth : is_l_smooth_on f Set.univ Lf)
    (htraj : is_proximal_gradient_trajectory f.toEReal g x L)
    (hLconst : uses_proximal_gradient_Lf_stepsize_rule Lf L) (k : ℕ) :
    ‖G[hLconst.stepsize; f, g] (x (k + 1))‖ ≤ ‖G[hLconst.stepsize; f, g] (x k)‖ := by
  have hsmooth_stepsize : is_l_smooth_on f Set.univ (PosReal.toNNReal hLconst.stepsize) :=
    hf_smooth
  have hk_stepsize : L k = hLconst.stepsize := by
    -- The exact constant-rule owner identifies the realized parameter `L_k` with `L_f`.
    ext
    simp [hLconst k]
  have hsmooth_k : is_l_smooth_on f Set.univ (PosReal.toNNReal (L k)) := by
    -- Re-express the global `L_f`-smoothness hypothesis at the realized parameter `L_k`.
    rw [hk_stepsize]
    simpa using hsmooth_stepsize
  have hmono :
      ‖G[L k; f, g] (T[L k; f, g] (x k))‖ ≤ ‖G[L k; f, g] (x k)‖ := by
    -- Apply the one-step residual comparison at the current iterate.
    exact
      prox_grad_step_gradient_mapping_norm_monotone
        f g (L k) hf_convex hsmooth_k (x k)
  have hsucc : x (k + 1) = T[L k; f, g] (x k) := by
    have hpoint : proximal_gradient_trajectory_iterate htraj k =
        interior_effective_domain_point_of_real f (x k) := Subtype.ext rfl
    simpa only [prox_gradient_operator_apply, hpoint] using
      proximal_gradient_trajectory_succ_eq_operator htraj k
  have hsucc' : x (k + 1) = T[hLconst.stepsize; f, g] (x k) := by
    simpa [hk_stepsize] using hsucc
  rw [hk_stepsize] at hmono
  -- Rewrite the realized successor iterate as the prox-gradient operator at `x^k`.
  simpa [hsucc'] using hmono
end ConstantStepsize

section RealDomain

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (f : E → ℝ) (g : E → EReal) (L : PosReal)
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
  [Fact (is_convex_function g)]

/-- Bilinearity and symmetry expand the proximal-gradient residual pairing into two
input pairings, a squared residual norm, and a mixed gradient-residual pairing. -/
lemma prox_gradient_cross_term_expansion (x y : E) :
    inner ℝ
        ((x - y) - (1 / (L : ℝ)) • (G[L; f, g] x - G[L; f, g] y))
        ((G[L; f, g] x - G[L; f, g] y) - (∇ f x - ∇ f y)) =
      inner ℝ (G[L; f, g] x - G[L; f, g] y) (x - y) -
        inner ℝ (∇ f x - ∇ f y) (x - y) -
        (1 / (L : ℝ)) * ‖G[L; f, g] x - G[L; f, g] y‖ ^ (2 : ℕ) +
        (1 / (L : ℝ)) *
          inner ℝ (G[L; f, g] x - G[L; f, g] y) (∇ f x - ∇ f y) := by
  -- Expand the bilinear form once so the main theorem can stay on the scalar side.
  let dG := G[L; f, g] x - G[L; f, g] y
  let dGrad := ∇ f x - ∇ f y
  have hdG_pair :
      inner ℝ dG (dG - dGrad) = ‖dG‖ ^ (2 : ℕ) - inner ℝ dG dGrad := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have hcore :
      inner ℝ ((x - y) - (1 / (L : ℝ)) • dG) (dG - dGrad) =
        inner ℝ (x - y) dG - inner ℝ (x - y) dGrad -
          (1 / (L : ℝ)) * (‖dG‖ ^ (2 : ℕ) - inner ℝ dG dGrad) := by
    rw [inner_sub_left, inner_sub_right, real_inner_smul_left, hdG_pair]
  calc
    inner ℝ
        ((x - y) - (1 / (L : ℝ)) • (G[L; f, g] x - G[L; f, g] y))
        ((G[L; f, g] x - G[L; f, g] y) - (∇ f x - ∇ f y)) =
      inner ℝ ((x - y) - (1 / (L : ℝ)) • dG) (dG - dGrad) := by
        simp [dG, dGrad]
    _ = inner ℝ (x - y) dG - inner ℝ (x - y) dGrad -
          (1 / (L : ℝ)) * (‖dG‖ ^ (2 : ℕ) - inner ℝ dG dGrad) := hcore
    _ = inner ℝ dG (x - y) - inner ℝ dGrad (x - y) -
          (1 / (L : ℝ)) * ‖dG‖ ^ (2 : ℕ) +
          (1 / (L : ℝ)) * inner ℝ dG dGrad := by
        rw [real_inner_comm (x - y) dG, real_inner_comm (x - y) dGrad]
        ring

/-- For a proper lower semicontinuous convex penalty `g`, firm nonexpansiveness of its
scaled proximal map makes the pairing of the update difference and the residual-gap
difference nonnegative. -/
lemma prox_gradient_cross_term_nonneg (x y : E) :
    0 ≤
      inner ℝ
        ((x - y) - (1 / (L : ℝ)) • (G[L; f, g] x - G[L; f, g] y))
        ((G[L; f, g] x - G[L; f, g] y) - (∇ f x - ∇ f y)) := by
  let hg_closed : LowerSemicontinuous g := Fact.out
  let hg_convex : is_convex_function g := Fact.out
  let hg_scaled :=
    scaled_function_proper_closed_convex_of_pos g inferInstance hg_closed hg_convex (1 / L)
  have hfirm :
      inner ℝ
          ((x - (1 / (L : ℝ)) • ∇ f x) - (y - (1 / (L : ℝ)) • ∇ f y))
          (T[L; f, g] x - T[L; f, g] y) ≥
        ‖T[L; f, g] x - T[L; f, g] y‖ ^ (2 : ℕ) := by
    -- Apply firm nonexpansivity to the singleton proximal points at the two forward inputs.
    exact
      prox_eq_singleton_firmly_nonexpansive
        ((((1 / L : PosReal) : EReal) • g))
        (x - (1 / (L : ℝ)) • ∇ f x)
        (y - (1 / (L : ℝ)) • ∇ f y)
        (T[L; f, g] x)
        (T[L; f, g] y)
        hg_scaled.1
        hg_scaled.2.1
        hg_scaled.2.2
        (prox_gradient_operator_real_eq_singleton_forward f g L x)
        (prox_gradient_operator_real_eq_singleton_forward f g L y)
  have hscaled_nonneg :
      0 ≤
        (1 / (L : ℝ)) *
          inner ℝ
            ((G[L; f, g] x - G[L; f, g] y) - (∇ f x - ∇ f y))
            (T[L; f, g] x - T[L; f, g] y) := by
    -- Rewrite the forward-point difference as `step + (1 / L) • residualGap` and cancel
    -- the common `‖step‖²` term.
    have hrewrite :
        inner ℝ
            ((x - (1 / (L : ℝ)) • ∇ f x) - (y - (1 / (L : ℝ)) • ∇ f y))
            (T[L; f, g] x - T[L; f, g] y) =
          ‖T[L; f, g] x - T[L; f, g] y‖ ^ (2 : ℕ) +
            (1 / (L : ℝ)) *
              inner ℝ
                ((G[L; f, g] x - G[L; f, g] y) - (∇ f x - ∇ f y))
                (T[L; f, g] x - T[L; f, g] y) := by
      rw [prox_gradient_forward_difference_eq_step_add_residual_gap f g L]
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hfirm' :
        ‖T[L; f, g] x - T[L; f, g] y‖ ^ (2 : ℕ) +
            (1 / (L : ℝ)) *
              inner ℝ
                ((G[L; f, g] x - G[L; f, g] y) - (∇ f x - ∇ f y))
                (T[L; f, g] x - T[L; f, g] y) ≥
          ‖T[L; f, g] x - T[L; f, g] y‖ ^ (2 : ℕ) := by
      rw [← hrewrite]
      exact hfirm
    linarith
  have hcross_nonneg :
      0 ≤
        inner ℝ
          ((G[L; f, g] x - G[L; f, g] y) - (∇ f x - ∇ f y))
          (T[L; f, g] x - T[L; f, g] y) := by
    -- The scalar factor `1 / L` is positive, so it can be removed.
    have hLinv_pos : 0 < (1 / (L : ℝ)) := by
      exact one_div_pos.mpr L.2
    nlinarith
      [hscaled_nonneg, hLinv_pos]
  have hstep :
      T[L; f, g] x - T[L; f, g] y =
        (x - y) - (1 / (L : ℝ)) • (G[L; f, g] x - G[L; f, g] y) := by
    -- Normalize the prox-gradient step difference into the residual form from the statement.
    rw [prox_gradient_operator_eq_sub_gradient_mapping]
    rw [prox_gradient_operator_eq_sub_gradient_mapping]
    simp only [sub_eq_add_neg, add_assoc]
    module
  -- Replace the step difference by the residual form and swap the real inner-product arguments.
  simpa [hstep, real_inner_comm] using hcross_nonneg

/-- For globally convex and `L`-smooth `f` and proper lower semicontinuous convex `g`,
the real-domain proximal-gradient mapping is `3 / (4L)`-cocoercive. -/
theorem prox_gradient_mapping_cocoercive
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_smooth : is_l_smooth_on f Set.univ (PosReal.toNNReal L))
    (x y : E) :
    inner ℝ (G[L; f, g] x - G[L; f, g] y) (x - y) ≥
      (3 / (4 * (L : ℝ))) *
        ‖G[L; f, g] x - G[L; f, g] y‖ ^ (2 : ℕ) := by
  let dG := G[L; f, g] x - G[L; f, g] y
  let dGrad := ∇ f x - ∇ f y
  have hcross :
      0 ≤
        inner ℝ dG (x - y) - inner ℝ dGrad (x - y) -
          (1 / (L : ℝ)) * ‖dG‖ ^ (2 : ℕ) +
          (1 / (L : ℝ)) * inner ℝ dG dGrad := by
    have hcross0 :=
      prox_gradient_cross_term_nonneg f g L x y
    rw [prox_gradient_cross_term_expansion f g L x y] at hcross0
    simpa [dG, dGrad] using hcross0
  have hgrad :
      (1 / (L : ℝ)) * ‖dGrad‖ ^ (2 : ℕ) ≤ inner ℝ dGrad (x - y) := by
    -- Use cocoercivity of the smooth gradient.
    simpa [dGrad] using
      (gradient_cocoercive_of_convex_l_smooth_posReal
        (E := E) L hf_convex hf_smooth) x y
  have hcs :
      inner ℝ dG dGrad ≤ ‖dG‖ * ‖dGrad‖ := by
    -- Cauchy--Schwarz controls the mixed inner product.
    exact real_inner_le_norm dG dGrad
  have hLinv_nonneg : 0 ≤ (1 / (L : ℝ)) := by
    exact le_of_lt (one_div_pos.mpr L.2)
  have hcs_scaled :
      (1 / (L : ℝ)) * inner ℝ dG dGrad ≤
        (1 / (L : ℝ)) * (‖dG‖ * ‖dGrad‖) := by
    exact mul_le_mul_of_nonneg_left hcs hLinv_nonneg
  have hlower :
      inner ℝ dG (x - y) ≥
        (1 / (L : ℝ)) *
          (‖dG‖ ^ (2 : ℕ) + ‖dGrad‖ ^ (2 : ℕ) - ‖dG‖ * ‖dGrad‖) := by
    -- Combine the nonnegative cross term, gradient cocoercivity, and Cauchy–Schwarz.
    nlinarith
      [hcross, hgrad, hcs_scaled]
  have hmixed :
      (3 / 4 : ℝ) * ‖dG‖ ^ (2 : ℕ) ≤
        ‖dG‖ ^ (2 : ℕ) + ‖dGrad‖ ^ (2 : ℕ) - ‖dG‖ * ‖dGrad‖ := by
    exact mixed_quadratic_lower_bound_three_quarters ‖dG‖ ‖dGrad‖
  have hmixed_scaled :
      (1 / (L : ℝ)) * ((3 / 4 : ℝ) * ‖dG‖ ^ (2 : ℕ)) ≤
        (1 / (L : ℝ)) *
          (‖dG‖ ^ (2 : ℕ) + ‖dGrad‖ ^ (2 : ℕ) - ‖dG‖ * ‖dGrad‖) := by
    exact mul_le_mul_of_nonneg_left hmixed hLinv_nonneg
  have hcoeff :
      (1 / (L : ℝ)) * ((3 / 4 : ℝ) * ‖dG‖ ^ (2 : ℕ)) =
        (3 / (4 * (L : ℝ))) * ‖dG‖ ^ (2 : ℕ) := by
    field_simp [show (L : ℝ) ≠ 0 from L.2.ne']
  -- Chain the quadratic lower bound back to the stated `3 / (4L)` inequality.
  calc
    inner ℝ dG (x - y) ≥
        (1 / (L : ℝ)) *
          (‖dG‖ ^ (2 : ℕ) + ‖dGrad‖ ^ (2 : ℕ) - ‖dG‖ * ‖dGrad‖) :=
      hlower
    _ ≥ (1 / (L : ℝ)) * ((3 / 4 : ℝ) * ‖dG‖ ^ (2 : ℕ)) := by
      exact hmixed_scaled
    _ = (3 / (4 * (L : ℝ))) * ‖dG‖ ^ (2 : ℕ) := hcoeff

/-- For globally convex and `L`-smooth `f` and proper lower semicontinuous convex `g`,
the real-domain proximal-gradient mapping is `4L / 3`-Lipschitz. -/
theorem prox_gradient_mapping_lipschitz
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_smooth : is_l_smooth_on f Set.univ (PosReal.toNNReal L)) :
    LipschitzWith (Real.toNNReal (((4 : ℝ) * (L : ℝ)) / 3))
      (G[L; f, g]) := by
  have hcoeff_pos : 0 < (4 : ℝ) * (L : ℝ) / 3 :=
    div_pos (mul_pos (by norm_num) L.2) (by norm_num)
  have hrecip : 1 / (↑(Real.toNNReal ((4 : ℝ) * (L : ℝ) / 3)) : ℝ) =
      3 / (4 * (L : ℝ)) := by
    rw [Real.coe_toNNReal _ hcoeff_pos.le]
    field_simp [show (L : ℝ) ≠ 0 from L.2.ne']
  -- The generic implication applies Cauchy–Schwarz and cancels the output difference norm.
  apply lipschitzOnWith_univ.mp
  refine lipschitzOnWith_of_inv_mul_norm_sub_sq_le_inner (Real.toNNReal_pos.mpr hcoeff_pos) ?_
  intro x _ y _
  rw [hrecip]
  exact prox_gradient_mapping_cocoercive f g L hf_convex hf_smooth x y

/-- For globally convex and `L`-smooth `f` and proper lower semicontinuous convex `g`,
the norm of the proximal-gradient mapping difference is bounded by `4L / 3` times
the norm of the input difference. -/
theorem prox_gradient_mapping_lipschitz_norm_sub_le
    (hf_convex : ConvexOn ℝ Set.univ f)
    (hf_smooth : is_l_smooth_on f Set.univ (PosReal.toNNReal L))
    (x y : E) :
    ‖G[L; f, g] x - G[L; f, g] y‖ ≤ ((4 : ℝ) * (L : ℝ) / 3) * ‖x - y‖ := by
  have hcoeff : 0 ≤ ((4 : ℝ) * (L : ℝ) / 3) := by
    exact div_nonneg (mul_nonneg (by norm_num) (le_of_lt L.2)) (by norm_num)
  simpa [dist_eq_norm, Real.toNNReal_of_nonneg hcoeff] using
    (prox_gradient_mapping_lipschitz f g L hf_convex hf_smooth).dist_le_mul x y

end RealDomain
