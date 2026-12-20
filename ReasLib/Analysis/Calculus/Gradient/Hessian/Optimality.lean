/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long,
  ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import ReasLib.Analysis.Calculus.Gradient.Optimality
public import Mathlib.Analysis.InnerProductSpace.Positive
public import ReasLib.Analysis.InnerProductSpace.Positive
public import ReasLib.Analysis.Normed.LocalMin
import ReasLib.Analysis.Calculus.FDeriv.Second
import ReasLib.Analysis.Calculus.Gradient.Taylor.Formula
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-order conditions for a local minimum

At a local minimum of a real-valued function on a real Hilbert space,
differentiability of the function and its gradient at the point implies
that the gradient vanishes and the Hessian quadratic form is nonnegative in
every direction. Pointwise `C²` regularity also makes the Hessian a positive
operator.

Conversely, at a stationary point where the gradient is differentiable, a
Hessian quadratic lower bound of `μ * ‖h‖²` for `μ > 0` gives a strict local
minimum via restriction to affine lines. When the function is differentiable
near the point and its derivative map is differentiable there, Taylor expansion
gives a quadratic growth estimate under the same Hessian bound and yields
strict local minimality, in particular for stationary points with pointwise
`C²` regularity.
-/

open scoped Gradient Topology
open Filter

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- Restricting `f` to an affine line through `xStar`
-- preserves local minimality at the origin.
omit [CompleteSpace E] in
private lemma line_restriction_isLocalMin
    {f : E → ℝ} {xStar : E} (hmin : IsLocalMin f xStar) (s : E) :
    IsLocalMin (fun t : ℝ ↦ f (xStar + t • s)) 0 := by
  let g : ℝ → E := fun t ↦ xStar + t • s
  have hmin' : IsLocalMin f (g 0) := by
    dsimp [g]
    simpa using hmin
  have hcont : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  -- Compose the local minimum with the continuous affine line parameterization.
  exact hmin'.comp_continuous hcont.continuousAt

-- The derivative of the line restriction at `t` is the line
-- derivative of `f` at the translated base point.
omit [CompleteSpace E] in
private lemma line_restriction_deriv_eq_lineDeriv
    {f : E → ℝ} {xStar s : E} (t : ℝ) :
    deriv (fun u : ℝ ↦ f (xStar + u • s)) t = lineDeriv ℝ f (xStar + t • s) s := by
  -- Shift the affine parameter so the derivative at `t` becomes a line derivative at the origin.
  rw [lineDeriv]
  nth_rewrite 1 [← zero_add t]
  rw [← deriv_comp_add_const (fun u : ℝ ↦ f (xStar + u • s)) t 0]
  congr with u
  simp [add_smul, add_assoc, add_comm (u • s)]

/-- Differentiating the directional gradient along a line recovers the
Hessian quadratic form in that direction. -/
private lemma directional_gradient_deriv_eq_hessian_quadratic
    {f : E → ℝ} {xStar : E} (hgradDiff : DifferentiableAt ℝ (∇ f) xStar) (s : E) :
    HasDerivAt (fun t : ℝ ↦ inner ℝ (∇ f (xStar + t • s)) s)
      (inner ℝ ((fderiv ℝ (∇ f) xStar) s) s) 0 := by
  have hLine : HasDerivAt (fun t : ℝ ↦ ∇ f (xStar + t • s))
      ((fderiv ℝ (∇ f) xStar) s) 0 := by
    -- Differentiate the gradient field along the affine line.
    simpa only [HasLineDerivAt] using hgradDiff.hasFDerivAt.hasLineDerivAt s
  have hs : HasDerivAt (fun _ : ℝ ↦ s) 0 0 := hasDerivAt_const 0 s
  -- Pair the differentiated gradient with the fixed direction `s`.
  simpa using hLine.inner ℝ hs

/-- At points where `f` is differentiable, the derivative of the line
restriction agrees with the directional pairing of the gradient. -/
private lemma line_restriction_deriv_eq_directional_gradient
    {f : E → ℝ} {xStar s : E} {t : ℝ}
    (hdiff : DifferentiableAt ℝ f (xStar + t • s)) :
    deriv (fun u : ℝ ↦ f (xStar + u • s)) t = inner ℝ (∇ f (xStar + t • s)) s := by
  -- Rewrite the line derivative at time `t` using differentiability of `f` at the translated
  -- base point.
  rw [line_restriction_deriv_eq_lineDeriv t]
  rw [hdiff.lineDeriv_eq_fderiv]
  symm
  exact inner_gradient_left

/-- If a scalar function is constant on a neighborhood of the origin,
then every interior derivative in that neighborhood vanishes. -/
private lemma deriv_zero_of_locally_constant_near_zero
    {φ : ℝ → ℝ} {ε t : ℝ} (ht : |t| < ε)
    (hconst : ∀ u, |u| < ε → φ u = φ 0) : HasDerivAt φ 0 t := by
  have hδ : 0 < ε - |t| := sub_pos.mpr ht
  have heq : φ =ᶠ[nhds t] fun _ ↦ φ 0 := by
    -- Shrink the original neighborhood of constancy so it becomes a neighborhood of `t`.
    refine Metric.mem_nhds_iff.mpr ?_
    refine ⟨ε - |t|, hδ, ?_⟩
    intro u hu
    have hu' : |u| < ε := by
      have hut' : |u - t| < ε - |t| := by
        simpa [Real.dist_eq] using hu
      have habs : |u| ≤ |u - t| + |t| := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using (abs_sub_le u t 0)
      linarith
    exact hconst u hu'
  -- Replace `φ` by the locally equal constant function.
  exact ((heq.hasDerivAt_iff).2 (hasDerivAt_const t (φ 0)))

/-- Every directional Hessian quadratic form is nonnegative at a local
minimizer. -/
private lemma directional_quadratic_nonneg_of_isLocalMin
    {f : E → ℝ} {xStar : E} (hf : DifferentiableAt ℝ f xStar)
    (hgradDiff : DifferentiableAt ℝ (∇ f) xStar) (hmin : IsLocalMin f xStar) (s : E) :
    0 ≤ inner ℝ ((fderiv ℝ (∇ f) xStar) s) s := by
  let φ : ℝ → ℝ := fun t ↦ f (xStar + t • s)
  let ψ : ℝ → ℝ := fun t ↦ inner ℝ (∇ f (xStar + t • s)) s
  have hφmin : IsLocalMin φ 0 := by
    -- Restrict the multivariate local minimum to the affine line through `xStar` in direction `s`.
    simpa [φ] using line_restriction_isLocalMin hmin s
  have hgrad0 : ∇ f xStar = 0 :=
    hmin.gradient_eq_zero
  have hψderiv : HasDerivAt ψ (inner ℝ ((fderiv ℝ (∇ f) xStar) s) s) 0 := by
    -- The derivative of the directional gradient at the origin is the Hessian quadratic form.
    simpa [ψ] using directional_gradient_deriv_eq_hessian_quadratic hgradDiff s
  have hψ0 : ψ 0 = 0 := by
    simp only [ψ, zero_smul, add_zero, hgrad0, inner_zero_left]
  by_contra hneg
  have hψright : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ψ t < 0 := by
    have hsign : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        SignType.sign (ψ t) = SignType.sign (0 - t) :=
      (eventually_nhdsWithin_sign_eq_of_deriv_neg
        (by simpa [hψderiv.deriv] using hneg) hψ0).filter_mono inf_le_left
    -- A negative derivative at `0` forces the directional gradient to be negative on the right.
    filter_upwards [hsign, self_mem_nhdsWithin] with t ht hpos
    have hsignneg : SignType.sign (ψ t) = -1 := by
      calc
        SignType.sign (ψ t) = SignType.sign (0 - t) := ht
        _ = -1 := by
          apply sign_eq_neg_one_iff.mpr
          have htpos : 0 < t := hpos
          linarith
    exact sign_eq_neg_one_iff.mp hsignneg
  have hψleft : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), 0 < ψ t := by
    have hsign : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
        SignType.sign (ψ t) = SignType.sign (0 - t) :=
      (eventually_nhdsWithin_sign_eq_of_deriv_neg
        (by simpa [hψderiv.deriv] using hneg) hψ0).filter_mono inf_le_left
    -- The same derivative information makes the directional gradient positive on the left.
    filter_upwards [hsign, self_mem_nhdsWithin] with t ht hneg_t
    have hsignpos : SignType.sign (ψ t) = 1 := by
      calc
        SignType.sign (ψ t) = SignType.sign (0 - t) := ht
        _ = 1 := by
          apply sign_eq_one_iff.mpr
          have htneg : t < 0 := hneg_t
          linarith
    exact sign_eq_one_iff.mp hsignpos
  have hφcont : ContinuousAt φ 0 := by
    let g : ℝ → E := fun t ↦ xStar + t • s
    have hline : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    have hcont_f : ContinuousAt f (g 0) := by
      dsimp [g]
      simpa using hf.continuousAt
    -- Continuity of `f` at `xStar` gives continuity of the restricted scalar function at `0`.
    exact hcont_f.comp hline.continuousAt
  have hfdiff_right : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      DifferentiableAt ℝ f (xStar + t • s) := by
    -- On the right, a nonzero directional gradient forces `∇ f` to be nonzero, hence `f` is
    -- genuinely differentiable there because the totalized gradient vanishes at non-differentiable
    -- points.
    filter_upwards [hψright] with t ht
    have hgrad_ne : ∇ f (xStar + t • s) ≠ 0 := by
      intro hzero
      have : ψ t = 0 := by
        simp only [ψ, hzero, inner_zero_left]
      exact ht.ne this
    by_contra hdiff
    exact hgrad_ne (by simpa using gradient_eq_zero_of_not_differentiableAt hdiff)
  have hfdiff_left : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0),
      DifferentiableAt ℝ f (xStar + t • s) := by
    -- The same argument works on the left.
    filter_upwards [hψleft] with t ht
    have hgrad_ne : ∇ f (xStar + t • s) ≠ 0 := by
      intro hzero
      have : ψ t = 0 := by
        simp only [ψ, hzero, inner_zero_left]
      exact ht.ne' this
    by_contra hdiff
    exact hgrad_ne (by simpa using gradient_eq_zero_of_not_differentiableAt hdiff)
  have hφdiff_right : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), DifferentiableAt ℝ φ t := by
    filter_upwards [hfdiff_right] with t hdiff_f
    have hline : DifferentiableAt ℝ (fun u : ℝ ↦ xStar + u • s) t :=
      (differentiableAt_id.smul_const s).const_add xStar
    -- Compose the affine line with the differentiability of `f`.
    simpa only [φ, Function.comp_def] using hdiff_f.comp t hline
  have hφdiff_left : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), DifferentiableAt ℝ φ t := by
    filter_upwards [hfdiff_left] with t hdiff_f
    have hline : DifferentiableAt ℝ (fun u : ℝ ↦ xStar + u • s) t :=
      (differentiableAt_id.smul_const s).const_add xStar
    -- Compose the affine line with the differentiability of `f`.
    simpa only [φ, Function.comp_def] using hdiff_f.comp t hline
  have hderiv_right : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), deriv φ t < 0 := by
    -- On the right, the derivative of the restricted function is exactly the negative directional
    -- gradient.
    filter_upwards [hψright, hfdiff_right] with t ht hdiff
    rw [line_restriction_deriv_eq_directional_gradient hdiff]
    simpa [φ, ψ] using ht
  have hderiv_left : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), 0 < deriv φ t := by
    -- On the left, the derivative of the restricted function is positive.
    filter_upwards [hψleft, hfdiff_left] with t ht hdiff
    rw [line_restriction_deriv_eq_directional_gradient hdiff]
    simpa [φ, ψ] using ht
  have hφmax : IsLocalMax φ 0 := by
    -- These one-sided derivative signs force a local maximum of the restricted function at `0`.
    refine isLocalMax_of_deriv' hφcont hφdiff_left hφdiff_right ?_ ?_
    · exact hderiv_left.mono fun _ ht ↦ le_of_lt ht
    · exact hderiv_right.mono fun _ ht ↦ le_of_lt ht
  have hconst_event : ∀ᶠ t in nhds (0 : ℝ), φ t = φ 0 := by
    -- Having both a local minimum and a local maximum makes the line restriction locally constant.
    filter_upwards [hφmin, hφmax] with t htmin htmax
    exact le_antisymm htmax htmin
  obtain ⟨ε, hε, hconst⟩ : ∃ ε > 0, ∀ t, |t| < ε → φ t = φ 0 := by
    rcases Metric.mem_nhds_iff.mp hconst_event with ⟨ε, hε, hεmem⟩
    refine ⟨ε, hε, ?_⟩
    intro t ht
    exact hεmem (by simpa [Metric.ball, Real.dist_eq] using ht)
  obtain ⟨δ, hδ, hδprop⟩ : ∃ δ > 0, ∀ t, t ∈ Set.Ioo (0 : ℝ) δ → deriv φ t < 0 := by
    rcases (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hderiv_right with ⟨δ, hδ, hδprop⟩
    exact ⟨δ, hδ, fun t ht ↦ hδprop ht⟩
  let t0 : ℝ := min ε δ / 2
  have ht0_pos : 0 < t0 := by
    positivity
  have ht0_lt_ε : |t0| < ε := by
    have ht0_lt : t0 < ε := by
      have hmin_pos : 0 < min ε δ := lt_min hε hδ
      have : min ε δ / 2 < min ε δ := by
        nlinarith
      exact this.trans_le (min_le_left _ _)
    simpa [t0, abs_of_pos ht0_pos] using ht0_lt
  have ht0_mem : t0 ∈ Set.Ioo (0 : ℝ) δ := by
    refine ⟨ht0_pos, ?_⟩
    have hmin_pos : 0 < min ε δ := lt_min hε hδ
    have : min ε δ / 2 < min ε δ := by
      nlinarith
    exact this.trans_le (min_le_right _ _)
  have hderiv_zero : deriv φ t0 = 0 := by
    -- A function constant near `0` is constant near `t0`, so its derivative at `t0` vanishes.
    exact (deriv_zero_of_locally_constant_near_zero ht0_lt_ε hconst).deriv
  have hderiv_neg : deriv φ t0 < 0 := hδprop t0 ht0_mem
  exact hderiv_neg.ne' hderiv_zero.symm

/-- At a local minimizer `xStar` of a real-valued function on a complete real inner product space,
the gradient vanishes and the Hessian quadratic form is nonnegative in every direction, provided
that both `f` and its gradient are differentiable at `xStar`. -/
public theorem isLocalMin_gradient_eq_zero_and_hessian_quadratic_nonneg
    {f : E → ℝ} {xStar : E} (hf : DifferentiableAt ℝ f xStar)
    (hgradDiff : DifferentiableAt ℝ (∇ f) xStar) (hmin : IsLocalMin f xStar) :
    ∇ f xStar = 0 ∧ ∀ s : E, 0 ≤ inner ℝ (hessian f xStar s) s := by
  refine ⟨hmin.gradient_eq_zero, ?_⟩
  intro s
  simpa only [hessian_def] using directional_quadratic_nonneg_of_isLocalMin hf hgradDiff hmin s

/-- At a local minimizer `xStar` of a real-valued function on a complete real inner product space,
pointwise `C²` regularity implies that the gradient vanishes and the Hessian is a positive
operator. -/
public theorem isLocalMin_gradient_eq_zero_and_hessian_isPositive
    {f : E → ℝ} {xStar : E} (hf : ContDiffAt ℝ 2 f xStar) (hmin : IsLocalMin f xStar) :
    ∇ f xStar = 0 ∧ ContinuousLinearMap.IsPositive (hessian f xStar) := by
  have hdiff : DifferentiableAt ℝ f xStar :=
    hf.differentiableAt (by norm_num)
  have hgrad : ContDiffAt ℝ 1 (∇ f) xStar := by
    apply ContDiffAt.gradient_succ (n := 1)
    rwa [show ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 by decide]
  have hgradDiff := hgrad.differentiableAt one_ne_zero
  rcases isLocalMin_gradient_eq_zero_and_hessian_quadratic_nonneg hdiff hgradDiff hmin with
    ⟨hgrad0, hquad⟩
  exact ⟨hgrad0, (ContinuousLinearMap.isPositive_iff' _).2 ⟨hessian_isSelfAdjoint hf, hquad⟩⟩

section

open scoped Asymptotics

variable {f : E → ℝ} {xStar : E}

/-- Pairing the gradient linearization remainder with the displacement
turns the vector little-`o` term into a scalar `o(‖h‖²)` remainder. -/
private lemma paired_gradient_remainder_isLittleO_quadratic
    (hgradDiff : HasFDerivAt (∇ f) (hessian f xStar) xStar) :
    (fun h : E ↦ inner ℝ (∇ f (xStar + h) - ∇ f xStar - hessian f xStar h) h) =o[nhds (0 : E)]
      fun h ↦ ‖h‖ ^ (2 : ℕ) := by
  let r : E → E := fun h ↦ ∇ f (xStar + h) - ∇ f xStar - hessian f xStar h
  have hr : r =o[nhds (0 : E)] fun h ↦ h :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mp hgradDiff
  -- Control the scalar pairing by Cauchy-Schwarz and reuse the vector little-`o` estimate.
  refine Asymptotics.IsLittleO.of_bound ?_
  intro c hc
  have hr_bound : ∀ᶠ h : E in nhds (0 : E), ‖r h‖ ≤ c * ‖h‖ := by
    rw [Asymptotics.isLittleO_iff] at hr
    simpa using hr hc
  filter_upwards [hr_bound] with h hh
  calc
    ‖inner ℝ (r h) h‖ ≤ ‖r h‖ * ‖h‖ := by
      simpa [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) (r h) h)
    _ ≤ (c * ‖h‖) * ‖h‖ := by gcongr
    _ = c * ‖h‖ ^ (2 : ℕ) := by ring
    _ = c * ‖‖h‖ ^ (2 : ℕ)‖ := by
      rw [Real.norm_eq_abs, abs_of_nonneg]
      positivity

/-- A quadratic little-o remainder is
eventually bounded by one quarter of a positive quadratic coefficient. -/
private lemma remainder_abs_le_quarter_quadratic_eventually
    {E : Type u} [NormedAddCommGroup E] {R : E → ℝ} {μ : ℝ}
    (hR : R =o[nhds (0 : E)] fun h : E ↦ ‖h‖ ^ (2 : ℕ))
    (hμ : 0 < μ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ h : E, ‖h‖ < δ → |R h| ≤ (μ / 4) * ‖h‖ ^ (2 : ℕ) := by
  have hquarter : 0 < μ / 4 := by positivity
  rw [Asymptotics.isLittleO_iff] at hR
  rcases Metric.mem_nhds_iff.mp (hR hquarter) with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  have hmem : h ∈ Metric.ball (0 : E) δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hh
  have hbound := hball hmem
  simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg h) _)] using hbound

omit [CompleteSpace E] in
/-- Scaling a displacement by a parameter in `[0,1]` keeps it inside
the same radius bound. -/
private lemma norm_smul_lt_of_mem_Icc
    {δ : ℝ} {h : E} (hh : ‖h‖ < δ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖t • h‖ < δ := by
  -- Along a segment, the displacement norm contracts by at most the scalar parameter.
  have hle : ‖t • h‖ ≤ ‖h‖ := by
    calc
      ‖t • h‖ = |t| * ‖h‖ := norm_smul _ _
      _ = t * ‖h‖ := by rw [abs_of_nonneg ht0]
      _ ≤ 1 * ‖h‖ := by gcongr
      _ = ‖h‖ := by ring
  exact lt_of_le_of_lt hle hh

/-- Near `xStar`, the displacement pairing with the gradient is
strictly positive once the Hessian quadratic form has a positive lower bound. -/
private lemma inner_gradient_displacement_pos_eventually
    (hstationary : HasGradientAt f 0 xStar)
    (hgradDiff : HasFDerivAt (∇ f) (hessian f xStar) xStar)
    {μ : ℝ} (hμ : 0 < μ)
    (hH : ∀ h : E, μ * ‖h‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f xStar h) h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : E, h ≠ 0 → ‖h‖ < δ → 0 < inner ℝ (∇ f (xStar + h)) h := by
  have hpair := paired_gradient_remainder_isLittleO_quadratic (f := f) (xStar := xStar) hgradDiff
  obtain ⟨δ, hδ, hδbound⟩ :=
    remainder_abs_le_quarter_quadratic_eventually hpair (show 0 < 2 * μ by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro h hh_ne hh_norm
  have hrem_abs :
      |inner ℝ (∇ f (xStar + h) - ∇ f xStar - hessian f xStar h) h| ≤
        ((2 * μ) / 4) * ‖h‖ ^ (2 : ℕ) :=
    hδbound h hh_norm
  have hquad : μ * ‖h‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f xStar h) h := hH h
  have hrem_lower :
      -(((2 * μ) / 4) * ‖h‖ ^ (2 : ℕ)) ≤
        inner ℝ (∇ f (xStar + h) - ∇ f xStar - hessian f xStar h) h := by
    exact (abs_le.mp hrem_abs).1
  -- The positive Hessian term dominates the quadratic error term.
  have hmain : (μ / 2) * ‖h‖ ^ (2 : ℕ) ≤ inner ℝ (∇ f (xStar + h)) h := by
    calc
      (μ / 2) * ‖h‖ ^ (2 : ℕ) ≤
          inner ℝ (hessian f xStar h) h +
            inner ℝ (∇ f (xStar + h) - ∇ f xStar - hessian f xStar h) h := by
        nlinarith
      _ = inner ℝ ((hessian f xStar h) + (∇ f (xStar + h) - ∇ f xStar - hessian f xStar h)) h := by
        rw [inner_add_left]
      _ = inner ℝ (∇ f (xStar + h) - ∇ f xStar) h := by
        abel_nf
      _ = inner ℝ (∇ f (xStar + h)) h := by
        simp [hstationary.gradient]
  have hsq_pos : 0 < ‖h‖ ^ (2 : ℕ) := by
    have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
    positivity
  have hpos : 0 < (μ / 2) * ‖h‖ ^ (2 : ℕ) := by
    positivity
  exact lt_of_lt_of_le hpos hmain

/-- On a complete real inner product space, if `f` is
stationary at `xStar`, the gradient map `∇ f` is differentiable at `xStar`, and the Hessian
quadratic form at `xStar` is bounded below by `μ ‖h‖²` for some `μ > 0`, then `xStar` is a strict
local minimizer of `f`. -/
public theorem strict_local_minimizer_of_gradient_zero_of_hessian_lower_bound
    {μ : ℝ}
    (hstationary : HasGradientAt f 0 xStar)
    (hgradDiff : DifferentiableAt ℝ (∇ f) xStar)
    (hμ : 0 < μ)
    (hH : ∀ h : E, μ * ‖h‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f xStar h) h) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y : E, y ≠ xStar → dist y xStar < δ → f xStar < f y := by
  -- Every short segment from the stationary point has positive directional
  -- derivative away from its starting point.
  have hgradDiffAt : HasFDerivAt (∇ f) (hessian f xStar) xStar := by
    simpa only [hessian_def] using hgradDiff.hasFDerivAt
  obtain ⟨δ, hδ, hpos⟩ :=
    inner_gradient_displacement_pos_eventually hstationary hgradDiffAt hμ hH
  refine ⟨δ, hδ, ?_⟩
  intro y hy_ne hy_dist
  let h : E := y - xStar
  have hy_eq : xStar + h = y := by
    simp [h]
  have hh_ne : h ≠ 0 := by
    dsimp [h]
    intro hzero
    apply hy_ne
    simpa using sub_eq_zero.mp hzero
  have hh_norm : ‖h‖ < δ := by
    simpa [h, dist_eq_norm] using hy_dist
  let φ : ℝ → ℝ := fun t ↦ f (xStar + t • h)
  -- The displacement pairing is positive along the whole short segment, hence the ray map is
  -- strictly increasing on `[0,1]`.
  have hφ_mono : StrictMonoOn φ (Set.Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    · intro t ht
      by_cases ht0 : t = 0
      · subst t
        have hline : DifferentiableAt ℝ (fun s : ℝ ↦ xStar + s • h) (0 : ℝ) := by
          exact (((hasDerivAt_id 0).smul_const h).const_add xStar).differentiableAt
        have hbase : DifferentiableAt ℝ f (xStar + (0 : ℝ) • h) := by
          simpa [zero_smul] using hstationary.differentiableAt
        simpa only [Function.comp_def, φ] using
          (hbase.comp (0 : ℝ) hline).continuousAt.continuousWithinAt
      · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hsmall : ‖t • h‖ < δ := norm_smul_lt_of_mem_Icc hh_norm ht.1 ht.2
        have hth_ne : t • h ≠ 0 := smul_ne_zero ht_pos.ne' hh_ne
        have hdisp_pos : 0 < inner ℝ (∇ f (xStar + t • h)) (t • h) :=
          hpos (t • h) hth_ne hsmall
        have hdiff : DifferentiableAt ℝ f (xStar + t • h) := by
          by_contra hnot
          have hzero : ∇ f (xStar + t • h) = 0 := gradient_eq_zero_of_not_differentiableAt hnot
          have : ¬ 0 < inner ℝ (∇ f (xStar + t • h)) (t • h) := by
            simp [hzero]
          exact this hdisp_pos
        have hline : DifferentiableAt ℝ (fun s : ℝ ↦ xStar + s • h) t := by
          exact (((hasDerivAt_id t).smul_const h).const_add xStar).differentiableAt
        simpa only [Function.comp_def, φ] using
          (hdiff.comp t hline).continuousAt.continuousWithinAt
    · intro t ht
      have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 := by
        simpa [interior_Icc] using ht
      have ht_pos : 0 < t := htIoo.1
      have hsmall : ‖t • h‖ < δ :=
        norm_smul_lt_of_mem_Icc hh_norm (le_of_lt htIoo.1) (le_of_lt htIoo.2)
      have hth_ne : t • h ≠ 0 := smul_ne_zero ht_pos.ne' hh_ne
      have hdisp_pos : 0 < inner ℝ (∇ f (xStar + t • h)) (t • h) :=
        hpos (t • h) hth_ne hsmall
      have hdiff : DifferentiableAt ℝ f (xStar + t • h) := by
        by_contra hnot
        have hzero : ∇ f (xStar + t • h) = 0 := gradient_eq_zero_of_not_differentiableAt hnot
        have : ¬ 0 < inner ℝ (∇ f (xStar + t • h)) (t • h) := by
          simp [hzero]
        exact this hdisp_pos
      have hline : HasDerivAt (fun s : ℝ ↦ xStar + s • h) h t := by
        simpa [one_smul] using (((hasDerivAt_id t).smul_const h).const_add xStar)
      have hderiv : HasDerivAt φ (inner ℝ (∇ f (xStar + t • h)) h) t := by
        have hcomp : HasDerivAt φ (fderiv ℝ f (xStar + t • h) h) t :=
          hdiff.hasFDerivAt.comp_hasDerivAt t hline
        rwa [hdiff.hasGradientAt.fderiv_apply] at hcomp
      rw [hderiv.deriv]
      have hderiv_pos : 0 < inner ℝ (∇ f (xStar + t • h)) h := by
        rw [inner_smul_right] at hdisp_pos
        exact (mul_pos_iff_of_pos_left ht_pos).mp hdisp_pos
      exact hderiv_pos
  have hlt : φ 0 < φ 1 := hφ_mono (by simp) (by simp) zero_lt_one
  simpa only [φ, zero_smul, add_zero, one_smul, hy_eq] using hlt

end

namespace ReasLib

/-- At a stationary point `fStar` with a strongly positive Hessian, the function `J`
satisfies a quadratic lower bound with a single positive coefficient on a neighborhood.
The first derivative must exist near `fStar` and be differentiable at `fStar`. The uniform
Hessian bound absorbs the second-order Taylor remainder. -/
public theorem eventually_quadratic_lower_bound_of_hessian_stronglyPositive
    (J : E → ℝ) (fStar : E)
    (hJ₁ : ∀ᶠ y in nhds fStar, HasFDerivAt J (fderiv ℝ J y) y)
    (hJ₂ : HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) fStar) fStar)
    (hgrad : gradient J fStar = 0)
    (hHess : (hessian J fStar).IsStronglyPositive) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in 𝓝 fStar, J fStar + c * ‖x - fStar‖ ^ 2 ≤ J x := by
  -- Expand `J` to second order at the base point.
  rcases secondOrderTaylorFormulaAt J fStar hJ₁ hJ₂ with ⟨r, hr, hTaylor⟩
  -- Extract the quadratic coercivity constant from strong positivity.
  rcases hHess.exists_inner_lowerBound with ⟨c0, hc0, hlower⟩
  refine ⟨c0 / 4, by positivity, ?_⟩
  have hremNorm : ∀ᶠ h in 𝓝 (0 : E), ‖r h‖ ≤ (c0 / 4) * ‖‖h‖ ^ 2‖ :=
    hr.def (show 0 < c0 / 4 by positivity)
  have hrem : ∀ᶠ h in 𝓝 (0 : E), |r h| ≤ (c0 / 4) * ‖h‖ ^ 2 := by
    filter_upwards [hremNorm] with h hh
    simpa [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖h‖)] using hh
  have hboundAtZero : ∀ᶠ h in 𝓝 (0 : E), J fStar + (c0 / 4) * ‖h‖ ^ 2 ≤ J (fStar + h) := by
    filter_upwards [hrem] with h hh
    have hremLower : -((c0 / 4) * ‖h‖ ^ 2) ≤ r h := (abs_le.mp hh).1
    have hlin : inner ℝ (gradient J fStar) h = 0 := by
      simp [hgrad]
    -- The positive quadratic Hessian term absorbs the small remainder.
    rw [hTaylor h, hlin]
    nlinarith [hlower h, hremLower]
  have hsub : Filter.Tendsto (fun x : E ↦ x - fStar) (𝓝 fStar) (𝓝 (0 : E)) := by
    have hadd :
        Filter.Tendsto (fun x : E ↦ x + -fStar) (𝓝 fStar) (𝓝 (fStar + -fStar)) := by
      exact
        (show Filter.Tendsto (fun x : E ↦ x) (𝓝 fStar) (𝓝 fStar) from Filter.tendsto_id).add
          tendsto_const_nhds
    simpa [sub_eq_add_neg] using
      hadd
  -- Transfer the lower bound from increments `h` back to points `x` near `fStar`.
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    hsub.eventually hboundAtZero

namespace IsStrictLocalMin

/-- If `J` has a Fréchet derivative near `fStar` and its derivative map is
Fréchet differentiable at `fStar`, a zero gradient and a strongly positive Hessian
at `fStar` make it a strict local minimizer of `J`. -/
public theorem of_hessian_stronglyPositive
    (J : E → ℝ) (fStar : E)
    (hJ₁ : ∀ᶠ y in nhds fStar, HasFDerivAt J (fderiv ℝ J y) y)
    (hJ₂ : HasFDerivAt (fderiv ℝ J) (fderiv ℝ (fderiv ℝ J) fStar) fStar)
    (hgrad : gradient J fStar = 0)
    (hHess : (hessian J fStar).IsStronglyPositive) :
    IsStrictLocalMin J fStar := by
  refine (isStrictLocalMin_iff J fStar).2 ?_
  -- First obtain the quantitative quadratic lower bound near `fStar`.
  rcases eventually_quadratic_lower_bound_of_hessian_stronglyPositive J fStar hJ₁ hJ₂ hgrad hHess
    with ⟨c, hc, hbound⟩
  -- Then combine the nonstrict and punctured strict conclusions.
  refine ⟨?_, ?_⟩
  · exact isLocalMin_of_quadratic_lower_bound J fStar hc hbound
  · exact eventually_lt_of_quadratic_lower_bound J fStar hc hbound

/-- If `J` is `C²` at `fStar`, its gradient vanishes there, and its Hessian there
is strongly positive, then `fStar` is a strict local minimizer of `J`. -/
public theorem of_contDiffAt_of_hessian_stronglyPositive
    (J : E → ℝ) (fStar : E) (hJ : ContDiffAt ℝ 2 J fStar)
    (hgrad : gradient J fStar = 0)
    (hHess : (hessian J fStar).IsStronglyPositive) :
    IsStrictLocalMin J fStar := by
  -- Pointwise `C²` regularity supplies both Fréchet derivative hypotheses.
  rcases hasSecondDerivativeData_of_contDiffAt J fStar hJ with ⟨hJ₁, hJ₂⟩
  exact of_hessian_stronglyPositive J fStar hJ₁ hJ₂ hgrad hHess

end IsStrictLocalMin

end ReasLib

end
