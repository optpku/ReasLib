module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import ReasLib.Analysis.Convex.StrongConvex.FirstOrder
import ReasLib.Analysis.Calculus.Gradient.LineDeriv
import ReasLib.Analysis.Calculus.IteratedDeriv
import ReasLib.Analysis.Convex.Hessian.SecondDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hessian criteria for strong convexity

On an open convex subset of a real Hilbert space, a twice continuously
differentiable function is strongly convex relative to a seminorm precisely
when its Hessian quadratic form dominates the modulus times the squared
seminorm in every direction. Continuity extends the ambient-norm criterion
to convex domains with nonempty interior using Hessian bounds in the
interior. The module also gives the Loewner-order form and relates uniform
positivity of the second Fréchet derivative to strong monotonicity of the gradient.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 2.
-/

public section

open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (p : Seminorm ℝ E)
variable {μ : ℝ} {U Q : Set E} {f : E → ℝ}

/-- For a `C²` function along an affine line of direction `d`, the derivative after
subtracting the seminorm quadratic is the gradient pairing with `d` minus
the linear correction `μ * (p d)^2 * t`. -/
private theorem corrected_line_hasDerivAt
    (μ : ℝ) {x d : E} {t : ℝ} (hf_C2 : ContDiffAt ℝ 2 f (x + t • d)) :
    HasDerivAt
      (fun s : ℝ ↦ f (x + s • d) - ((μ / 2) * (p d) ^ (2 : ℕ)) * s ^ (2 : ℕ))
      (inner ℝ (∇ f (x + t • d)) d - μ * (p d) ^ (2 : ℕ) * t) t := by
  have hline :
      HasDerivAt (fun s : ℝ ↦ f (x + s • d)) (inner ℝ (∇ f (x + t • d)) d) t := by
    simpa [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm] using
      (hasDerivAt_lineMap_eq_inner_gradient f (x := x) (y := x + d) (t := t)
        (by simpa [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm] using hf_C2))
  have hquad :
      HasDerivAt
        (fun s : ℝ ↦ ((μ / 2) * (p d) ^ (2 : ℕ)) * s ^ (2 : ℕ))
        (μ * (p d) ^ (2 : ℕ) * t) t := by
    -- The quadratic correction differentiates to the expected linear term.
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ (2 : ℕ)) (2 * t) t := by
      simpa [two_mul] using (hasDerivAt_id' t).fun_pow 2
    rw [show μ * (p d) ^ (2 : ℕ) * t = ((μ / 2) * (p d) ^ (2 : ℕ)) * (2 * t) by ring]
    exact hsq.const_mul _
  -- Subtract the quadratic correction from the line restriction.
  exact hline.fun_sub hquad

/-- The derivative of the corrected line derivative is the Hessian pairing minus `μ * (p d)^2`. -/
private theorem corrected_line_deriv_hasDerivAt
    (μ : ℝ) {x d : E} {t : ℝ} (hf_C2 : ContDiffAt ℝ 2 f (x + t • d)) :
    HasDerivAt
      (fun s : ℝ ↦ inner ℝ (∇ f (x + s • d)) d - μ * (p d) ^ (2 : ℕ) * s)
      (inner ℝ (hessian f (x + t • d) d) d - μ * (p d) ^ (2 : ℕ)) t := by
  have hgrad :
      HasDerivAt (fun s : ℝ ↦ inner ℝ (∇ f (x + s • d)) d)
        (inner ℝ (hessian f (x + t • d) d) d) t := by
    simpa [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm] using
      (hasDerivAt_inner_gradient_lineMap f (x := x) (y := x + d) (t := t)
        (by simpa [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm] using hf_C2))
  have hlin :
      HasDerivAt (fun s : ℝ ↦ μ * (p d) ^ (2 : ℕ) * s)
        (μ * (p d) ^ (2 : ℕ)) t := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (hasDerivAt_id t).const_mul (μ * (p d) ^ (2 : ℕ))
  -- Differentiate the scalarized gradient and subtract the explicit linear correction.
  exact hgrad.fun_sub hlin

/-- A scalar lower-tangent inequality forces the supporting slopes to be monotone. -/
private theorem monotoneOn_of_lower_tangent
    {D : Set ℝ} {φ g : ℝ → ℝ}
    (hlower : ∀ s ∈ D, ∀ t ∈ D, φ t ≥ φ s + g s * (t - s)) :
    MonotoneOn g D := by
  intro s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hst'
  · rfl
  have hs' := hlower s hs t ht
  have ht' := hlower t ht s hs
  have hineq : 0 ≥ (g s - g t) * (t - s) := by
    linarith
  nlinarith

/-- The seminorm-corrected restriction of a function to a segment from an interior point
to a feasible point is convex under the interior Hessian lower bound. -/
private theorem corrected_segment_convexOn_of_hessian_lower_bound
    (μ : ℝ) (hQ_conv : Convex ℝ Q) (hf_cont : ContinuousOn f Q)
    (hf_C2 : ContDiffOn ℝ 2 f (interior Q))
    (hquad : ∀ x ∈ interior Q, ∀ h : E,
      μ * (p h) ^ 2 ≤ inner ℝ (hessian f x h) h)
    {x y : E} (hx : x ∈ interior Q) (hy : y ∈ Q) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun t : ℝ ↦ f (x + t • (y - x)) - ((μ / 2) * (p (y - x)) ^ (2 : ℕ)) * t ^ (2 : ℕ)) := by
  let d : E := y - x
  let φ : ℝ → ℝ := fun t ↦ f (x + t • d) - ((μ / 2) * (p d) ^ (2 : ℕ)) * t ^ (2 : ℕ)
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  have hline_mem_Q : Set.MapsTo (fun t : ℝ ↦ x + t • d) I Q := by
    intro t ht
    have hcombo : (1 - t) • x + t • y ∈ Q :=
      hQ_conv (interior_subset hx) hy (sub_nonneg.mpr ht.2) ht.1 (by linarith)
    have hline_eq : x + t • d = (1 - t) • x + t • y := by
      simp [d, sub_eq_add_neg, smul_add, add_smul, add_left_comm, add_comm]
    change x + t • d ∈ Q
    rw [hline_eq]
    exact hcombo
  have hline_mem_int : ∀ t ∈ interior I, x + t • d ∈ interior Q := by
    intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := by
      simpa [I] using ht
    have hcombo : (1 - t) • x + t • y ∈ interior Q :=
      hQ_conv.combo_interior_self_mem_interior hx hy
        (sub_pos.mpr ht'.2) ht'.1.le (by linarith)
    have hline_eq : x + t • d = (1 - t) • x + t • y := by
      simp [d, sub_eq_add_neg, smul_add, add_smul, add_left_comm, add_comm]
    change x + t • d ∈ interior Q
    rw [hline_eq]
    exact hcombo
  have hφ_cont : ContinuousOn φ I := by
    have hcont_line : ContinuousOn (fun t : ℝ ↦ f (x + t • d)) I :=
      hf_cont.comp ((continuous_const.add (continuous_id.smul continuous_const)).continuousOn)
        hline_mem_Q
    have hcont_quad : ContinuousOn
        (fun t : ℝ ↦ ((μ / 2) * (p d) ^ (2 : ℕ)) * t ^ (2 : ℕ)) I := by
      fun_prop
    -- The corrected restriction is the difference of two continuous scalar functions.
    exact hcont_line.fun_sub hcont_quad
  have hφ' :
      ∀ t ∈ interior I,
        HasDerivWithinAt φ
          (inner ℝ (∇ f (x + t • d)) d - μ * (p d) ^ (2 : ℕ) * t)
          (interior I) t := by
    intro t ht
    have htC2 : ContDiffAt ℝ 2 f (x + t • d) := by
      exact hf_C2.contDiffAt (isOpen_interior.mem_nhds (hline_mem_int t ht))
    -- On the open interval `(0,1)`, the ambient derivative is also the within-interval derivative.
    exact (corrected_line_hasDerivAt (p := p) (x := x) (d := d) (t := t) μ htC2).hasDerivWithinAt
  have hφ'' :
      ∀ t ∈ interior I,
        HasDerivWithinAt
          (fun s : ℝ ↦ inner ℝ (∇ f (x + s • d)) d - μ * (p d) ^ (2 : ℕ) * s)
          (inner ℝ (hessian f (x + t • d) d) d - μ * (p d) ^ (2 : ℕ))
          (interior I) t := by
    intro t ht
    have htC2 : ContDiffAt ℝ 2 f (x + t • d) := by
      exact hf_C2.contDiffAt (isOpen_interior.mem_nhds (hline_mem_int t ht))
    have hderivAt :=
      corrected_line_deriv_hasDerivAt (p := p) (x := x) (d := d) (t := t) μ htC2
    -- Differentiate the corrected one-dimensional derivative.
    exact hderivAt.hasDerivWithinAt
  have hφ''_nonneg :
      ∀ t ∈ interior I,
        0 ≤ inner ℝ (hessian f (x + t • d) d) d - μ * (p d) ^ (2 : ℕ) := by
    intro t ht
    have htdom : x + t • d ∈ interior Q := hline_mem_int t ht
    -- The Hessian lower bound says exactly that the corrected second derivative is nonnegative.
    linarith [hquad (x + t • d) htdom d]
  -- The corrected line restriction is convex because its second derivative is nonnegative.
  simpa [I, φ] using
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc (0 : ℝ) 1) hφ_cont hφ' hφ'' hφ''_nonneg

/-- For a function continuous on a convex set `Q` in a real Hilbert space and `C²` on its
interior, the lower-tangent inequality with seminorm quadratic term and parameter `μ`,
from interior base points to all feasible endpoints, is equivalent to the interior Hessian
quadratic-form bound `μ * (p h)^2 ≤ inner ℝ (hessian f x h) h` in every direction. -/
theorem interior_lower_tangent_iff_hessian_lower_bound
    (μ : ℝ) (hQ_conv : Convex ℝ Q) (hf_cont : ContinuousOn f Q)
    (hf_C2 : ContDiffOn ℝ 2 f (interior Q)) :
    (∀ x : E, x ∈ interior Q → ∀ y : E, y ∈ Q →
      f y ≥ f x + inner ℝ (∇ f x) (y - x) + (μ / 2) * (p (y - x)) ^ 2) ↔
      ∀ x ∈ interior Q, ∀ h : E,
        μ * (p h) ^ 2 ≤ inner ℝ (hessian f x h) h := by
  constructor
  · intro hlower x hx h
    by_cases hh : h = 0
    · -- The zero direction is immediate.
      simp [hh]
    rcases Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx) with ⟨r, hr_pos, hr_ball⟩
    let δ : ℝ := r / (2 * ‖h‖)
    let I : Set ℝ := Set.Icc (-δ) δ
    have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      positivity
    have hzero_mem : (0 : ℝ) ∈ I := by
      dsimp [I]
      constructor <;> linarith
    have hline_mem : Set.MapsTo (fun t : ℝ ↦ x + t • h) I (interior Q) := by
      intro t ht
      apply hr_ball
      rw [Metric.mem_ball, dist_eq_norm]
      have habs : |t| ≤ δ := by
        exact abs_le.mpr ⟨ht.1, ht.2⟩
      have hnorm :
          ‖x + t • h - x‖ = |t| * ‖h‖ := by
        calc
          ‖x + t • h - x‖ = ‖t • h‖ := by
            congr
            abel_nf
          _ = |t| * ‖h‖ := by
            simpa [Real.norm_eq_abs] using norm_smul t h
      have hhalf : δ * ‖h‖ = r / 2 := by
        dsimp [δ]
        field_simp [hnorm_pos.ne']
      have hbound : ‖x + t • h - x‖ < r := by
        rw [hnorm]
        have hle : |t| * ‖h‖ ≤ r / 2 := by
          calc
            |t| * ‖h‖ ≤ δ * ‖h‖ := mul_le_mul_of_nonneg_right habs (norm_nonneg _)
            _ = r / 2 := hhalf
        linarith
      simpa using hbound
    let φ : ℝ → ℝ := fun t ↦ f (x + t • h) - ((μ / 2) * (p h) ^ (2 : ℕ)) * t ^ (2 : ℕ)
    let g : ℝ → ℝ := fun t ↦ inner ℝ (∇ f (x + t • h)) h - μ * (p h) ^ (2 : ℕ) * t
    have hline_lower :
        ∀ s ∈ I, ∀ t ∈ I, φ t ≥ φ s + g s * (t - s) := by
      intro s hs t ht
      have hs_int : x + s • h ∈ interior Q := hline_mem hs
      have ht_int : x + t • h ∈ interior Q := hline_mem ht
      have hbase := hlower (x + s • h) hs_int (x + t • h) (interior_subset ht_int)
      have hsub : x + t • h - (x + s • h) = (t - s) • h := by
        calc
          x + t • h - (x + s • h) = t • h - s • h := by
            abel_nf
          _ = (t - s) • h := by
            rw [sub_smul]
      have hp :
          (p ((t - s) • h)) ^ (2 : ℕ) =
            (t - s) ^ (2 : ℕ) * (p h) ^ (2 : ℕ) := by
        rw [map_smul_eq_mul]
        rw [Real.norm_eq_abs, mul_pow, sq_abs]
      have hbase' :
          f (x + t • h) ≥
            f (x + s • h) + (t - s) * inner ℝ (∇ f (x + s • h)) h +
              ((μ / 2) * (p h) ^ (2 : ℕ)) * (t - s) ^ (2 : ℕ) := by
        rw [hsub, real_inner_smul_right] at hbase
        rw [hp] at hbase
        simpa [mul_assoc, mul_left_comm, mul_comm] using hbase
      -- Repackage the tangent inequality as a one-variable lower support condition.
      dsimp [φ, g]
      linarith
    have hg_mono : MonotoneOn g I :=
      monotoneOn_of_lower_tangent hline_lower
    have hxC2 : ContDiffAt ℝ 2 f x := hf_C2.contDiffAt (isOpen_interior.mem_nhds hx)
    have hderiv :
        HasDerivWithinAt g
          (inner ℝ (hessian f x h) h - μ * (p h) ^ (2 : ℕ))
          I 0 := by
      simpa [g] using
        (corrected_line_deriv_hasDerivAt (p := p) (x := x) (d := h) (t := 0) μ
          (by simpa using hxC2)).hasDerivWithinAt
    have hnonneg : 0 ≤ derivWithin g I 0 := by
      simpa using (hg_mono.derivWithin_nonneg : 0 ≤ derivWithin g I 0)
    have hderiv_eq :
        derivWithin g I 0 = inner ℝ (hessian f x h) h - μ * (p h) ^ (2 : ℕ) := by
      exact hderiv.derivWithin ((uniqueDiffOn_Icc (show -δ < δ by linarith)).uniqueDiffWithinAt
        hzero_mem)
    rw [hderiv_eq] at hnonneg
    linarith
  · intro hquad x hx y hy
    let d : E := y - x
    let φ : ℝ → ℝ := fun t ↦ f (x + t • d) - ((μ / 2) * (p d) ^ (2 : ℕ)) * t ^ (2 : ℕ)
    have hφ_conv :
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
      simpa [φ, d] using
        corrected_segment_convexOn_of_hessian_lower_bound
          (p := p) (Q := Q) (f := f) μ hQ_conv hf_cont hf_C2 hquad hx hy
    have hxC2 : ContDiffAt ℝ 2 f x := hf_C2.contDiffAt (isOpen_interior.mem_nhds hx)
    have hderiv0 :
        HasDerivWithinAt φ (inner ℝ (∇ f x) d) (Set.Icc (0 : ℝ) 1) 0 := by
      -- The quadratic correction has zero derivative at the left endpoint.
      simpa [φ, d] using
        (corrected_line_hasDerivAt (p := p) (x := x) (d := d) (t := 0) μ
          (by simpa using hxC2)).hasDerivWithinAt
    have hslope :=
      hφ_conv.le_slope_of_hasDerivWithinAt (by simp) (by simp) zero_lt_one hderiv0
    have hslope' :
        inner ℝ (∇ f x) d ≤ f (x + 1 • d) - ((μ / 2) * (p d) ^ (2 : ℕ)) - f x := by
      simpa [φ, d, slope] using hslope
    have hslope'' :
        inner ℝ (∇ f x) d ≤ f y - ((μ / 2) * (p d) ^ (2 : ℕ)) - f x := by
      simpa [d] using hslope'
    have hresult :
        f y ≥ f x + inner ℝ (∇ f x) (y - x) + (μ / 2) * (p (y - x)) ^ 2 := by
      linarith [hslope'']
    simpa using hresult

namespace StrongConvexOnWith

/-- For a `C²` function on an open convex subset of a real Hilbert space and `0 < μ`,
strong convexity with respect to the seminorm `p` is equivalent to the pointwise Hessian
quadratic-form lower bound `μ * (p h)^2` in every direction `h`. -/
theorem iff_hessian_quadratic_form_lower_bound
    (hμ : 0 < μ) (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hf_C2 : ContDiffOn ℝ 2 f U) :
    StrongConvexOnWith p μ U f ↔
      ∀ x ∈ U, ∀ h : E,
        μ * (p h) ^ 2 ≤ inner ℝ (hessian f x h) h := by
  constructor
  · intro hf
    have hf_cont : ContinuousOn f U := hf_C2.continuousOn
    have hlower :
        ∀ x : E, x ∈ interior U → ∀ y : E, y ∈ U →
          f y ≥ f x + inner ℝ (∇ f x) (y - x) + (μ / 2) * (p (y - x)) ^ 2 := by
      intro x hx y hy
      have hxU : x ∈ U := by simpa [hU_open.interior_eq] using hx
      have hxC2 : ContDiffAt ℝ 2 f x := hf_C2.contDiffAt (hU_open.mem_nhds hxU)
      have hdiffx : DifferentiableAt ℝ f x :=
        (hxC2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
      have hgradx : HasGradientAt f (∇ f x) x := hdiffx.hasGradientAt
      -- Strong convexity gives the corrected lower tangent inequality on the owner domain.
      exact hf.lower_tangent_quadratic hxU hy hgradx
    -- On an open set, every point belongs to the interior.
    simpa [hU_open.interior_eq] using
      (interior_lower_tangent_iff_hessian_lower_bound
        (p := p) (Q := U) (f := f) μ hU_conv hf_cont
        (by simpa [hU_open.interior_eq] using hf_C2)).1 hlower
  · intro hquad
    refine ⟨hU_conv, hμ, ?_⟩
    intro x hx y hy a b ha hb hab
    let d : E := y - x
    let c : ℝ := (μ / 2) * (p d) ^ (2 : ℕ)
    let φ : ℝ → ℝ := fun t ↦ f (x + t • d) - ((μ / 2) * (p d) ^ (2 : ℕ)) * t ^ (2 : ℕ)
    have hx_int : x ∈ interior U := by simpa [hU_open.interior_eq] using hx
    have hφ_conv :
        ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
      simpa [φ, d, hU_open.interior_eq] using
        corrected_segment_convexOn_of_hessian_lower_bound
          (p := p) (Q := U) (f := f) μ hU_conv hf_C2.continuousOn
          (by simpa [hU_open.interior_eq] using hf_C2)
          (by simpa [hU_open.interior_eq] using hquad) hx_int hy
    have hsegment :
        φ (a • (0 : ℝ) + b • (1 : ℝ)) ≤ a • φ 0 + b • φ 1 := by
      exact hφ_conv.2 (by simp) (by simp) ha hb hab
    have hab' : a = 1 - b := by
      linarith
    have hline_eq : x + b • d = a • x + b • y := by
      calc
        x + b • d = (1 - b) • x + b • y := by
          simp [d, sub_eq_add_neg, smul_add, add_smul, add_left_comm, add_comm]
        _ = a • x + b • y := by
          rw [hab']
    have hp_sym : p d = p (x - y) := by
      simpa [d, sub_eq_add_neg] using (map_neg_eq_map p (x - y))
    have hsegment' :
        f (a • x + b • y) - c * b ^ (2 : ℕ) ≤ a * f x + b * (f y - c) := by
      simpa [φ, c, hline_eq, d, smul_eq_mul] using hsegment
    -- Evaluate convexity of the corrected line restriction at the endpoint weights `a, b`.
    have hresult :
        f (a • x + b • y) ≤
          a • f x + b • f y - a * b * ((μ / 2) * (p (x - y)) ^ (2 : ℕ)) := by
      dsimp [c] at hsegment'
      rw [hp_sym] at hsegment'
      have hab'' : a * b = b - b ^ (2 : ℕ) := by
        nlinarith [hab]
      have hresult' :
          f (a • x + b • y) ≤
            a * f x + b * f y - (b - b ^ (2 : ℕ)) * ((μ / 2) * (p (x - y)) ^ (2 : ℕ)) := by
        linarith [hsegment']
      rw [smul_eq_mul, smul_eq_mul, hab'']
      exact hresult'
    simpa [smul_eq_mul] using hresult

end StrongConvexOnWith

/-- For `μ > 0` and a convex set `Q` with nonempty interior, a function continuous on
`Q` and `C²` on its interior is `μ`-strongly convex on `Q` exactly when its Hessian
quadratic form on the interior is bounded below by `μ * ‖h‖ ^ 2` in every direction `h`. -/
lemma strongConvexOn_iff_hessian_quadratic_form_lower_bound
    (hμ : 0 < μ) (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty)
    (hf_cont : ContinuousOn f Q) (hf_C2 : ContDiffOn ℝ 2 f (interior Q)) :
    StrongConvexOn Q μ f ↔
      ∀ x ∈ interior Q, ∀ h : E, μ * ‖h‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f x h) h := by
  constructor
  · intro hstrong
    -- Strong convexity gives the corrected tangent inequality at every interior base point.
    have hlower :
        ∀ x : E, x ∈ interior Q → ∀ y : E, y ∈ Q →
          f y ≥ f x + inner ℝ (∇ f x) (y - x) + (μ / 2) * ‖y - x‖ ^ (2 : ℕ) := by
      intro x hx y hy
      have hxQ : x ∈ Q := interior_subset hx
      have hC2x : ContDiffAt ℝ 2 f x := hf_C2.contDiffAt (isOpen_interior.mem_nhds hx)
      have hdiffx : DifferentiableAt ℝ f x :=
        (hC2x.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
      have hgradx : HasGradientAt f (∇ f x) x := hdiffx.hasGradientAt
      exact
        StrongConvexOn.lower_tangent_quadratic_of_hasGradientAt
          (hf := hstrong) hxQ hy hgradx
    -- The interior tangent criterion gives the Hessian lower bound.
    simpa using
      (interior_lower_tangent_iff_hessian_lower_bound
        (p := normSeminorm ℝ E) (Q := Q) (f := f) μ hQ_conv hf_cont hf_C2).1 hlower
  · intro hquad
    -- First recover strong convexity on the open owner domain `interior Q`.
    have hstrongWith_int : StrongConvexOnWith (normSeminorm ℝ E) μ (interior Q) f := by
      refine
        (StrongConvexOnWith.iff_hessian_quadratic_form_lower_bound
          (p := normSeminorm ℝ E) (U := interior Q) (f := f)
          hμ isOpen_interior hQ_conv.interior hf_C2).2 ?_
      simpa using hquad
    have hstrong_int : StrongConvexOn (interior Q) μ f := by
      exact (strongConvexOnWith_normSeminorm_iff.mp hstrongWith_int).2
    rcases hQ_int with ⟨x₀, hx₀⟩
    have hx₀Q : x₀ ∈ Q := interior_subset hx₀
    refine ⟨hQ_conv, ?_⟩
    intro x hx y hy a b ha hb hab
    let xt : ℝ → E := fun t ↦ (1 - t) • x + t • x₀
    let yt : ℝ → E := fun t ↦ (1 - t) • y + t • x₀
    let zt : ℝ → E := fun t ↦ a • xt t + b • yt t
    let corr : ℝ → ℝ := fun t ↦ ((a * b) * (μ / 2)) * ‖xt t - yt t‖ ^ (2 : ℕ)
    let ψ : ℝ → ℝ := fun t ↦ a * f (xt t) + b * f (yt t) - corr t - f (zt t)
    have hxtQ : Set.MapsTo xt (Set.Icc (0 : ℝ) 1) Q := by
      intro t ht
      exact hQ_conv hx hx₀Q (sub_nonneg.mpr ht.2) ht.1 (by linarith)
    have hytQ : Set.MapsTo yt (Set.Icc (0 : ℝ) 1) Q := by
      intro t ht
      exact hQ_conv hy hx₀Q (sub_nonneg.mpr ht.2) ht.1 (by linarith)
    have hztQ : Set.MapsTo zt (Set.Icc (0 : ℝ) 1) Q := by
      intro t ht
      exact hQ_conv (hxtQ ht) (hytQ ht) ha hb hab
    have hxt_int : ∀ t ∈ Set.Ioc (0 : ℝ) 1, xt t ∈ interior Q := by
      intro t ht
      exact hQ_conv.combo_self_interior_mem_interior hx hx₀ (sub_nonneg.mpr ht.2) ht.1
        (by linarith)
    have hyt_int : ∀ t ∈ Set.Ioc (0 : ℝ) 1, yt t ∈ interior Q := by
      intro t ht
      exact hQ_conv.combo_self_interior_mem_interior hy hx₀ (sub_nonneg.mpr ht.2) ht.1
        (by linarith)
    have hzt_int : ∀ t ∈ Set.Ioc (0 : ℝ) 1, zt t ∈ interior Q := by
      intro t ht
      exact hstrong_int.1 (hxt_int t ht) (hyt_int t ht) ha hb hab
    have hxt_cont : Continuous xt := by
      exact ((continuous_const.fun_sub continuous_id).fun_smul continuous_const).fun_add
        (continuous_id.fun_smul continuous_const)
    have hyt_cont : Continuous yt := by
      exact ((continuous_const.fun_sub continuous_id).fun_smul continuous_const).fun_add
        (continuous_id.fun_smul continuous_const)
    have hzt_cont : Continuous zt := by
      exact (continuous_const.fun_smul hxt_cont).fun_add (continuous_const.fun_smul hyt_cont)
    have hcorr_cont : Continuous corr := by
      simpa [corr] using (((hxt_cont.sub hyt_cont).norm.pow (2 : ℕ)).const_mul
        ((a * b) * (μ / 2)))
    have hψ_cont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := by
      have hfx_cont : ContinuousOn (fun t ↦ f (xt t)) (Set.Icc (0 : ℝ) 1) :=
        hf_cont.comp hxt_cont.continuousOn hxtQ
      have hfy_cont : ContinuousOn (fun t ↦ f (yt t)) (Set.Icc (0 : ℝ) 1) :=
        hf_cont.comp hyt_cont.continuousOn hytQ
      have hfz_cont : ContinuousOn (fun t ↦ f (zt t)) (Set.Icc (0 : ℝ) 1) :=
        hf_cont.comp hzt_cont.continuousOn hztQ
      -- The boundary extension is a one-parameter limit of the interior strong-convexity gap.
      exact
        (((hfx_cont.const_mul a).fun_add (hfy_cont.const_mul b)).fun_sub
          hcorr_cont.continuousOn).fun_sub
          hfz_cont
    have hψ_nonneg : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ ψ t := by
      intro t ht
      have hstrong_t :
          f (zt t) ≤
            a * f (xt t) + b * f (yt t) -
              a * b * ((μ / 2) * ‖xt t - yt t‖ ^ (2 : ℕ)) :=
        hstrong_int.2 (hxt_int t ht) (hyt_int t ht) ha hb hab
      have hstrong_t' : f (zt t) ≤ a * f (xt t) + b * f (yt t) - corr t := by
        simpa [corr, mul_assoc, mul_left_comm, mul_comm] using hstrong_t
      exact sub_nonneg.mpr hstrong_t'
    have hψ_tendsto :
        Filter.Tendsto ψ (nhdsWithin 0 (Set.Ioc (0 : ℝ) 1)) (nhds (ψ 0)) := by
      have hcont0 : ContinuousWithinAt ψ (Set.Icc (0 : ℝ) 1) 0 :=
        hψ_cont.continuousWithinAt (by simp)
      exact tendsto_nhdsWithin_mono_left (f := ψ) (a := 0)
        (s := Set.Ioc (0 : ℝ) 1) (t := Set.Icc (0 : ℝ) 1)
        (by intro t ht; exact ⟨ht.1.le, ht.2⟩) hcont0.tendsto
    have hneBot : Filter.NeBot (nhdsWithin 0 (Set.Ioc (0 : ℝ) 1)) := by
      have hclosure : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by
        rw [closure_Ioc zero_ne_one]
        simp
      exact mem_closure_iff_nhdsWithin_neBot.mp hclosure
    have hψ0_nonneg : 0 ≤ ψ 0 := by
      refine ge_of_tendsto (hx := hneBot) hψ_tendsto ?_
      exact Filter.mem_of_superset self_mem_nhdsWithin (fun t ht => hψ_nonneg t ht)
    -- Evaluate the limiting inequality at `t = 0` to recover the target segment inequality.
    have hψ0_le :
        f (zt 0) ≤ a * f (xt 0) + b * f (yt 0) - corr 0 := by
      exact sub_nonneg.mp hψ0_nonneg
    simpa [xt, yt, zt, corr, mul_assoc, mul_left_comm, mul_comm] using hψ0_le

/-- For `μ > 0` and a convex set `Q` with nonempty interior, a function continuous on
`Q` and `C²` on its interior is `μ`-strongly convex on `Q` exactly when its Hessian
at every interior point is bounded below by `μ • id` in the Loewner order. -/
theorem strongConvexOn_iff_hessian_lower_bound
    (hμ : 0 < μ) (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty)
    (hf_cont : ContinuousOn f Q) (hf_C2 : ContDiffOn ℝ 2 f (interior Q)) :
    StrongConvexOn Q μ f ↔
      ∀ x ∈ interior Q, μ • (1 : E →L[ℝ] E) ≤ hessian f x := by
  -- Reduce the operator-valued statement to the scalar quadratic-form criterion.
  rw [strongConvexOn_iff_hessian_quadratic_form_lower_bound hμ hQ_conv hQ_int hf_cont hf_C2]
  constructor
  · intro hquad x hx
    -- The pointwise Hessian lower bound is exactly the quadratic-form bound at each interior point.
    exact
      (hessian_loewner_lower_bound_iff_quadratic_form_lower_bound
        hμ hf_C2 hx).2 (hquad x hx)
  · intro hbound x hx h
    -- Conversely, the Loewner bound immediately implies the scalar bound on every direction.
    exact
      (hessian_loewner_lower_bound_iff_quadratic_form_lower_bound
        hμ hf_C2 hx).1 (hbound x hx) h

/-- For `μ > 0` and a convex set `Q` with nonempty interior, a function continuous on
`Q` and `C²` on its interior is `μ`-strongly convex with respect to the ambient norm
seminorm exactly when its interior Hessians are bounded below by `μ • id` in the Loewner order. -/
theorem strongConvexOnWith_normSeminorm_iff_hessian_lower_bound
    (hμ : 0 < μ) (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty)
    (hf_cont : ContinuousOn f Q) (hf_C2 : ContDiffOn ℝ 2 f (interior Q)) :
    StrongConvexOnWith (normSeminorm ℝ E) μ Q f ↔
      ∀ x ∈ interior Q, μ • (1 : E →L[ℝ] E) ≤ hessian f x := by
  have h :=
    strongConvexOn_iff_hessian_lower_bound hμ hQ_conv hQ_int hf_cont hf_C2
  simpa [strongConvexOnWith_normSeminorm_iff, hμ] using h

section

variable {S : Set E}

/-- Subtracting a multiple of the squared norm preserves twice continuous differentiability
on the domain. -/
private lemma contDiffOn_sub_half_mul_norm_sq
    (hC2 : ContDiffOn ℝ 2 f S) (m : ℝ) :
    ContDiffOn ℝ 2 (fun z : E ↦ f z - (m / 2) * ‖z‖ ^ (2 : ℕ)) S := by
  have hquad : ContDiffOn ℝ 2 (fun z : E ↦ ‖z‖ ^ (2 : ℕ) * (m / 2 : ℝ)) S := by
    simpa using
      ((((contDiff_norm_sq ℝ :
          ContDiff ℝ 2 fun z : E ↦ ‖z‖ ^ (2 : ℕ)).smul_const (m / 2 : ℝ)).contDiffOn :
        ContDiffOn ℝ 2 (fun z : E ↦ ‖z‖ ^ (2 : ℕ) • (m / 2 : ℝ)) S))
  refine hC2.sub ?_
  simpa [mul_comm] using hquad

/-- Along the affine line `t ↦ x + t • u`, the second derivative at zero of the
quadratic `(m / 2) * ‖x + t • u‖^2` is `m * ‖u‖^2`. -/
private lemma deriv2_half_mul_norm_sq_line
    (m : ℝ) (x u : E) :
    (deriv^[2]) (fun t : ℝ ↦ (m / 2) * ‖x + t • u‖ ^ (2 : ℕ)) 0 =
      m * ‖u‖ ^ (2 : ℕ) := by
  let q : ℝ → ℝ := fun t ↦ (m / 2) * ‖x + t • u‖ ^ (2 : ℕ)
  have hray : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • u) u t := by
    intro t
    -- The restriction uses the affine line through `x` with direction `u`.
    simpa [one_smul] using ((hasDerivAt_id' t).smul_const u).const_add x
  have hnormSq : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ ‖x + s • u‖ ^ (2 : ℕ))
        (2 * inner ℝ (x + t • u) u) t := by
    intro t
    simpa using (hray t).norm_sq
  have hqDeriv : ∀ t : ℝ,
      HasDerivAt q ((m / 2) * (2 * inner ℝ (x + t • u) u)) t := by
    intro t
    simpa [q, mul_assoc, mul_left_comm, mul_comm] using (hnormSq t).const_mul (m / 2 : ℝ)
  have hqDerivEq :
      deriv q = fun t : ℝ ↦ (m / 2) * (2 * inner ℝ (x + t • u) u) := by
    funext t
    exact (hqDeriv t).deriv
  have hinner : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ inner ℝ (x + s • u) u) (‖u‖ ^ (2 : ℕ)) t := by
    intro t
    -- Differentiating the inner product kills the constant term and leaves `inner u u`.
    simpa [real_inner_self_eq_norm_sq] using
      (hray t).inner ℝ (hasDerivAt_const t u)
  have hqSecond :
      HasDerivAt (deriv q) (((m / 2) * 2) * ‖u‖ ^ (2 : ℕ)) 0 := by
    rw [hqDerivEq]
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (hinner 0).const_mul ((m / 2) * 2 : ℝ)
  -- The first derivative is affine in `t`, so the second derivative is the constant Hessian term.
  simpa [q, Function.iterate_succ_apply] using hqSecond.deriv

/-- Subtracting `(m / 2) * ‖·‖^2` subtracts `m * ‖u‖^2` from the second Fréchet derivative
evaluated twice in direction `u` at a point of the open domain. -/
private lemma iteratedFDeriv_diag_sub_half_mul_norm_sq
    (hS_open : IsOpen S) (hC2 : ContDiffOn ℝ 2 f S)
    {m : ℝ} {x : E} (hx : x ∈ S) (u : E) :
    (iteratedFDeriv ℝ 2 (fun z : E ↦ f z - (m / 2) * ‖z‖ ^ (2 : ℕ)) x) ![u, u] =
      (iteratedFDeriv ℝ 2 f x) ![u, u] - m * ‖u‖ ^ (2 : ℕ) := by
  let q : E → ℝ := fun z ↦ (m / 2) * ‖z‖ ^ (2 : ℕ)
  have hq : ContDiff ℝ 2 q :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hqAt : ContDiffAt ℝ 2 q (x + (0 : ℝ) • u) := hq.contDiffAt
  have hvec : (fun _ : Fin 2 ↦ u) = ![u, u] := by
    funext i
    fin_cases i <;> rfl
  have hqDiag : iteratedFDeriv ℝ 2 q x ![u, u] = m * ‖u‖ ^ (2 : ℕ) := by
    calc
      iteratedFDeriv ℝ 2 q x ![u, u] =
          iteratedDeriv 2 (fun t : ℝ ↦ q (x + t • u)) 0 := by
        simpa only [zero_smul, add_zero, hvec] using
          (ReasLib.iteratedDeriv_comp_add_smul (n := 2) (x := x) (h := u) (t := 0) hqAt).symm
      _ = m * ‖u‖ ^ (2 : ℕ) := by
        simpa only [q, iteratedDeriv_eq_iterate] using deriv2_half_mul_norm_sq_line m x u
  change iteratedFDeriv ℝ 2 (f - q) x ![u, u] = _
  rw [iteratedFDeriv_sub_apply (hC2.contDiffAt (hS_open.mem_nhds hx)) hq.contDiffAt,
    ContinuousMultilinearMap.sub_apply, hqDiag]

/-- On an open convex set, a twice continuously differentiable function is strongly convex
with modulus `m` if and only if its second derivative in each direction `u` is bounded below
by `m * ‖u‖^2` at every point. This holds for every real `m`. -/
theorem strongConvexOn_iff_iteratedFDeriv_lower_bound
    (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S)
    (m : ℝ) :
    StrongConvexOn S m f ↔
      ∀ x ∈ S, ∀ u : E, m * ‖u‖ ^ (2 : ℕ) ≤ (iteratedFDeriv ℝ 2 f x) ![u, u] := by
  rw [strongConvexOn_iff_convex,
    convexOn_iff_iteratedFDeriv_nonneg hS_open hS_convex (contDiffOn_sub_half_mul_norm_sq hC2 m)]
  constructor
  · intro h x hx u
    have hdiag := h x hx u
    rw [iteratedFDeriv_diag_sub_half_mul_norm_sq hS_open hC2 hx u] at hdiag
    exact sub_nonneg.mp hdiag
  · intro h x hx u
    rw [iteratedFDeriv_diag_sub_half_mul_norm_sq hS_open hC2 hx u]
    exact sub_nonneg.mpr (h x hx u)

/-- A twice continuously differentiable function on an open convex set has a positive
strong-convexity modulus if and only if its Hessian quadratic form is uniformly positive
definite, with the same positive lower bound multiplying the squared norm of every direction. -/
theorem exists_strongConvexOn_iff_iteratedFDeriv_uniformly_pos
    (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S) :
    (∃ m > 0, StrongConvexOn S m f) ↔
      ∃ m > 0, ∀ x ∈ S, ∀ u : E,
        m * ‖u‖ ^ (2 : ℕ) ≤ (iteratedFDeriv ℝ 2 f x) ![u, u] := by
  constructor
  · rintro ⟨m, hm, hstrong⟩
    exact ⟨m, hm, (strongConvexOn_iff_iteratedFDeriv_lower_bound hS_open hS_convex hC2 m).mp hstrong⟩
  · rintro ⟨m, hm, hbound⟩
    exact ⟨m, hm, (strongConvexOn_iff_iteratedFDeriv_lower_bound hS_open hS_convex hC2 m).mpr hbound⟩

/-- The gradient of a twice continuously differentiable real-valued function on an open convex
set is strongly monotone if and only if its Hessian quadratic form is uniformly positive
definite. A single positive constant times the squared norm bounds the quadratic form from
below in every direction at every point of the set. -/
theorem innerStrongMonotoneOn_gradient_iff_iteratedFDeriv_uniformly_pos
    (hS_open : IsOpen S) (hS_convex : Convex ℝ S) (hC2 : ContDiffOn ℝ 2 f S) :
    InnerStrongMonotoneOn (fun x : S ↦ gradient f x) Set.univ ↔
      ∃ c > 0, ∀ x ∈ S, ∀ u : E,
        c * ‖u‖ ^ (2 : ℕ) ≤ (iteratedFDeriv ℝ 2 f x) ![u, u] := by
  have hDiff : DifferentiableOn ℝ f S := hC2.differentiableOn two_ne_zero
  exact (exists_strongConvexOn_iff_innerStrongMonotoneOn_gradient (D := S) (S := S) (f := f)
    hS_open Set.Subset.rfl hS_convex hDiff).symm.trans
      (exists_strongConvexOn_iff_iteratedFDeriv_uniformly_pos hS_open hS_convex hC2)

end
