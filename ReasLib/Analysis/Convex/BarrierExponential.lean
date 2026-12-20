/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SelfConcordance.BarrierParameter
import ReasLib.Analysis.Convex.FirstOrder.Gradient
import ReasLib.Analysis.Calculus.Gradient.DirectionalSlice
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exponential transforms of self-concordant barriers

On an open convex domain, the Hessian of the negative exponential transform
`-exp (-F / p)` relates concavity of `exp (-F / p)` to a bound on the squared
directional derivative of `F` by `p` times its Hessian quadratic form.
For a standard self-concordant function and a positive parameter, this concavity
characterizes the barrier condition. The module also gives a logarithmic upper
bound along segments and an equivalent logarithmic lower Taylor bound.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 5.
-/

public section

open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The ambient exponential transform attached to a barrier candidate `F` and positive parameter
`p`. -/
@[expose] def barrierExponentialTransform (p : NNRealˣ) (F : E → ℝ) : E → ℝ :=
  fun x ↦ Real.exp (-F x / (p : ℝ))

namespace ConvexAnalysis

/-- The scalar model `t ↦ -exp (-t / p)` has derivative
`exp (-t / p) / p`. -/
private theorem scalar_neg_exp_neg_div_deriv
    {p : NNRealˣ} {t : ℝ} :
    deriv (fun z : ℝ ↦ -Real.exp (-z / (p : ℝ))) t =
      Real.exp (-t / (p : ℝ)) / (p : ℝ) := by
  -- Differentiate the scalar model by the one-dimensional chain rule.
  have hdiv :
      HasDerivAt (fun z : ℝ ↦ z / (p : ℝ)) (1 / (p : ℝ)) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ((p : ℝ)⁻¹)
  have hneg_div :
      HasDerivAt (fun z : ℝ ↦ -z / (p : ℝ)) (-(1 / (p : ℝ))) t := by
    have h := hdiv.neg
    change HasDerivAt (fun z : ℝ ↦ -(z / (p : ℝ))) (-(1 / (p : ℝ))) t at h
    simpa only [neg_div] using h
  have hExp :
      HasDerivAt (fun z : ℝ ↦ Real.exp (-z / (p : ℝ)))
        (Real.exp (-t / (p : ℝ)) * (-(1 / (p : ℝ)))) t := by
    simpa using hneg_div.exp
  have hmodel :
      HasDerivAt (fun z : ℝ ↦ -Real.exp (-z / (p : ℝ)))
        (Real.exp (-t / (p : ℝ)) / (p : ℝ)) t := by
    have h := hExp.neg
    change HasDerivAt (fun z : ℝ ↦ -Real.exp (-z / (p : ℝ)))
      (-(Real.exp (-t / (p : ℝ)) * -(1 / (p : ℝ)))) t at h
    simpa [div_eq_mul_inv] using h
  exact hmodel.deriv

/-- The scalar model `t ↦ -exp (-t / p)` has second derivative
`-exp (-t / p) / p²`. -/
private theorem scalar_neg_exp_neg_div_iteratedDeriv_two
    {p : NNRealˣ} {t : ℝ} :
    iteratedDeriv 2 (fun z : ℝ ↦ -Real.exp (-z / (p : ℝ))) t =
      -(Real.exp (-t / (p : ℝ)) / ((p : ℝ) ^ (2 : ℕ))) := by
  -- Differentiate the explicit first derivative one more time.
  have hderiv_eq :
      deriv (fun z : ℝ ↦ -Real.exp (-z / (p : ℝ))) =
        fun z ↦ Real.exp (-z / (p : ℝ)) / (p : ℝ) := by
    funext z
    exact scalar_neg_exp_neg_div_deriv (p := p) (t := z)
  have hdiv :
      HasDerivAt (fun z : ℝ ↦ z / (p : ℝ)) (1 / (p : ℝ)) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ((p : ℝ)⁻¹)
  have hneg_div :
      HasDerivAt (fun z : ℝ ↦ -z / (p : ℝ)) (-(1 / (p : ℝ))) t := by
    have h := hdiv.neg
    change HasDerivAt (fun z : ℝ ↦ -(z / (p : ℝ))) (-(1 / (p : ℝ))) t at h
    simpa only [neg_div] using h
  have hExp :
      HasDerivAt (fun z : ℝ ↦ Real.exp (-z / (p : ℝ)))
        (Real.exp (-t / (p : ℝ)) * (-(1 / (p : ℝ)))) t := by
    simpa using hneg_div.exp
  have hsecond :
      HasDerivAt (fun z : ℝ ↦ Real.exp (-z / (p : ℝ)) / (p : ℝ))
        (-(Real.exp (-t / (p : ℝ)) / ((p : ℝ) ^ (2 : ℕ)))) t := by
    simpa [div_eq_mul_inv, pow_two, mul_comm, mul_left_comm, mul_assoc] using
      hExp.mul_const ((p : ℝ)⁻¹)
  calc
    iteratedDeriv 2 (fun z : ℝ ↦ -Real.exp (-z / (p : ℝ))) t =
        deriv (deriv (fun z : ℝ ↦ -Real.exp (-z / (p : ℝ)))) t := by
          simp [iteratedDeriv_succ]
    _ = deriv (fun z ↦ Real.exp (-z / (p : ℝ)) / (p : ℝ)) t := by
          rw [hderiv_eq]
    _ = -(Real.exp (-t / (p : ℝ)) / ((p : ℝ) ^ (2 : ℕ))) := hsecond.deriv

omit [CompleteSpace E] in
/-- If `F` is `C²` at `x`, then the negative exponential transform is
also `C²` at `x`. -/
private theorem contDiffAt_neg_barrier_exponential_transform
    {p : NNRealˣ} {F : E → ℝ} {x : E} (hF2 : ContDiffAt ℝ 2 F x) :
    ContDiffAt ℝ 2 (fun y ↦ -barrierExponentialTransform p F y) x := by
  -- The transform is obtained from `F` by negation, scaling by the constant `1 / p`,
  -- exponentiation, and one final negation.
  simpa [barrierExponentialTransform] using (((hF2.neg.div_const (p : ℝ)).exp).neg)

omit [CompleteSpace E] in
/-- A `C²` function on `dom` has a `C²` negative exponential transform on
the same domain. -/
private theorem contDiffOn_neg_barrier_exponential_transform
    {dom : Set E} {p : NNRealˣ} {F : E → ℝ} (hF2 : ContDiffOn ℝ 2 F dom) :
    ContDiffOn ℝ 2 (fun y ↦ -barrierExponentialTransform p F y) dom := by
  intro x hx
  -- The pointwise transform rule can be applied at each point of the domain.
  simpa [barrierExponentialTransform] using (((hF2 x hx).neg.div_const (p : ℝ)).exp).neg

/-- The Hessian quadratic form of the negative exponential transform is
the factor `ξ_p(x) / p²` times `p ⟪u, ∇²F(x)u⟫ - ⟪∇F(x), u⟫²`. -/
private theorem neg_barrier_exponential_transform_hessian_quadratic_form
    {p : NNRealˣ} {F : E → ℝ} {x u : E} (hF2 : ContDiffAt ℝ 2 F x) :
    inner ℝ u (hessian (fun y ↦ -barrierExponentialTransform p F y) x u) =
      barrierExponentialTransform p F x / ((p : ℝ) ^ (2 : ℕ)) *
        ((p : ℝ) * inner ℝ u (hessian F x u) - (inner ℝ (∇ F x) u) ^ (2 : ℕ)) := by
  let φ : ℝ → ℝ := directionalSlice F x u
  let G : E → ℝ := fun y ↦ -barrierExponentialTransform p F y
  let g : ℝ → ℝ := fun z ↦ -Real.exp (-z / (p : ℝ))
  have hline2 :
      ContDiffAt ℝ 2 (fun t : ℝ ↦ x + t • u) 0 := by
    simpa using
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const) :
        ContDiffAt ℝ 2 (fun t : ℝ ↦ x + t • u) 0)
  have hφ2 : ContDiffAt ℝ 2 φ 0 := by
    -- Restrict `F` to the affine line through `x` in direction `u`.
    have hF2_line : ContDiffAt ℝ 2 F ((fun t : ℝ ↦ x + t • u) 0) := by
      simpa using hF2
    change ContDiffAt ℝ 2 (F ∘ fun t : ℝ ↦ x + t • u) 0
    exact hF2_line.comp 0 hline2
  have hG2 : ContDiffAt ℝ 2 G x :=
    contDiffAt_neg_barrier_exponential_transform hF2
  have hF_diff : DifferentiableAt ℝ F x := by
    exact hF2.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hslice_deriv :
      deriv φ 0 = inner ℝ (∇ F x) u := by
    -- The first derivative of the scalar slice is the gradient pairing in direction `u`.
    change lineDeriv ℝ F x u = _
    exact DifferentiableAt.lineDeriv_eq_inner_gradient F x u hF_diff
  have hslice_second :
      iteratedDeriv 2 φ 0 = inner ℝ u (hessian F x u) := by
    -- The second slice derivative is the Hessian quadratic form.
    simpa [φ, secondDirectionalDerivative] using
      (secondDirectionalDerivative_eq_hessian_quadratic_form
        (f := F) (x := x) (u := u) hF2)
  have hG_slice :
      secondDirectionalDerivative G x u = inner ℝ u (hessian G x u) := by
    simpa [G, secondDirectionalDerivative] using
      (secondDirectionalDerivative_eq_hessian_quadratic_form
        (f := G) (x := x) (u := u) hG2)
  have hg2 :
      ContDiffAt ℝ 2 g (φ 0) := by
    -- The scalar model `z ↦ -exp (-z / p)` is smooth everywhere.
    simpa [g] using
      ((((contDiffAt_id.neg.div_const (p : ℝ)).exp).neg) :
        ContDiffAt ℝ 2 (fun z : ℝ ↦ -Real.exp (-z / (p : ℝ))) (φ 0))
  have hcomp :
      iteratedDeriv 2 (fun t : ℝ ↦ g (φ t)) 0 =
        iteratedDeriv 2 g (φ 0) * deriv φ 0 ^ (2 : ℕ) +
          deriv g (φ 0) * iteratedDeriv 2 φ 0 := by
    exact iteratedDeriv_comp_two (g := g) (f := φ) hg2 hφ2
  have hphi0 : φ 0 = F x := by
    simp [φ]
  have hscalar :
      iteratedDeriv 2 (fun t : ℝ ↦ g (φ t)) 0 =
        barrierExponentialTransform p F x / ((p : ℝ) ^ (2 : ℕ)) *
          ((p : ℝ) * inner ℝ u (hessian F x u) - (inner ℝ (∇ F x) u) ^ (2 : ℕ)) := by
    rw [hcomp, scalar_neg_exp_neg_div_iteratedDeriv_two (p := p), scalar_neg_exp_neg_div_deriv]
    rw [hslice_deriv, hslice_second, hphi0]
    -- Rearrange the scalar chain-rule formula into the factorization.
    simp only [barrierExponentialTransform]
    have hp : (p : ℝ) ≠ 0 := by
      exact_mod_cast Units.ne_zero p
    field_simp [hp]
    ring
  -- Translate the slice identity back to the ambient Hessian quadratic form.
  calc
    inner ℝ u (hessian G x u) = secondDirectionalDerivative G x u := by
      symm
      exact hG_slice
    _ = iteratedDeriv 2 (fun t : ℝ ↦ g (φ t)) 0 := by
      rfl
    _ = barrierExponentialTransform p F x / ((p : ℝ) ^ (2 : ℕ)) *
          ((p : ℝ) * inner ℝ u (hessian F x u) - (inner ℝ (∇ F x) u) ^ (2 : ℕ)) := hscalar

/-- On an open convex domain, the exponential transform of a twice continuously differentiable
function is concave exactly when the squared gradient pairing is bounded by the positive
scale times the Hessian quadratic form in every direction. -/
theorem concaveOn_barrierExponentialTransform_iff_gradient_sq_le
    {dom : Set E} {p : NNRealˣ} {F : E → ℝ}
    (hopen : IsOpen dom) (hconv : Convex ℝ dom) (hF2 : ContDiffOn ℝ 2 F dom) :
    ConcaveOn ℝ dom (barrierExponentialTransform p F) ↔
      ∀ x ∈ dom, ∀ u : E,
        (inner ℝ (∇ F x) u) ^ (2 : ℕ) ≤ (p : ℝ) * inner ℝ u (hessian F x u) := by
  have hG2 := contDiffOn_neg_barrier_exponential_transform (p := p) hF2
  rw [← neg_convexOn_iff]
  change ConvexOn ℝ dom (fun y ↦ -barrierExponentialTransform p F y) ↔ _
  rw [convexOn_iff_hessian_quadratic_form_nonneg hopen hconv hG2]
  refine forall_congr' fun x ↦ forall_congr' fun hx ↦ forall_congr' fun u ↦ ?_
  rw [real_inner_comm u (hessian (fun y ↦ -barrierExponentialTransform p F y) x u),
    neg_barrier_exponential_transform_hessian_quadratic_form
      (hF2.contDiffAt (hopen.mem_nhds hx))]
  have hp : (p : ℝ) ≠ 0 := by
    exact_mod_cast Units.ne_zero p
  have hfactor : 0 < barrierExponentialTransform p F x / ((p : ℝ) ^ (2 : ℕ)) :=
    div_pos (Real.exp_pos _) (sq_pos_of_ne_zero hp)
  rw [mul_nonneg_iff_of_pos_left hfactor, sub_nonneg]

/-- Concavity of the exponential transform of a standard self-concordant function bounds the
squared gradient pairing by the positive scale times the Hessian quadratic form at every
point of the domain. -/
theorem gradient_sq_le_hessian_of_concave_barrier_exp
    {dom : Set E} {p : NNRealˣ} {F : E → ℝ}
    (hFsc : IsStandardSelfConcordantOn dom F) {x : E} (hx : x ∈ dom)
    (hconc : ConcaveOn ℝ dom (barrierExponentialTransform p F)) :
    ∀ u : E,
      (inner ℝ (∇ F x) u) ^ (2 : ℕ) ≤ (p : ℝ) * inner ℝ u (hessian F x u) :=
  (concaveOn_barrierExponentialTransform_iff_gradient_sq_le hFsc.isOpen_domain
    hFsc.convex_domain (hFsc.contDiffOn.of_le (by norm_num))).mp hconc x hx

/-- If `F` is a `ν`-self-concordant barrier on `dom`, its exponential transform
`x ↦ exp (-(F x / p))` is concave on `dom` for every positive scale `p ≥ ν`.
Increasing the barrier parameter to `p` supplies the pointwise bound in the Hessian criterion. -/
theorem IsSelfConcordantBarrierOnWith.concaveOn_exp_neg_div
    {dom : Set E} {ν : NNReal} {p : NNRealˣ} {F : E → ℝ}
    (hF : IsSelfConcordantBarrierOnWith dom ν F) (hνp : ν ≤ (p : NNReal)) :
    ConcaveOn ℝ dom (barrierExponentialTransform p F) := by
  have hstd := hF.toIsStandardSelfConcordantOn
  apply (concaveOn_barrierExponentialTransform_iff_gradient_sq_le hstd.isOpen_domain
    hstd.convex_domain (hstd.contDiffOn.of_le (by norm_num))).mpr
  intro x hx
  exact (_root_.IsSelfConcordantBarrierOnWith.gradient_sq_le_mul_hessian_iff_barrier_bound
    (hstd.hessian_isPositive hx)).mp (fun u ↦ (hF.of_le hνp).barrier_parameter_bound hx u)

/-- A standard self-concordant function `F` is a barrier with positive parameter `ν` exactly
when `x ↦ exp (-(F x / ν))` is concave on its domain. The Hessian criterion converts
concavity into the pointwise barrier inequality. -/
theorem isSelfConcordantBarrierOnWith_iff_concaveOn_exp_neg_div
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    (hFsc : IsStandardSelfConcordantOn dom F) (hν : 0 < (ν : ℝ)) :
    IsSelfConcordantBarrierOnWith dom ν F ↔
      ConcaveOn ℝ dom (fun x ↦ Real.exp (-(F x / (ν : ℝ)))) := by
  let νu : NNRealˣ := Units.mk0 ν (by exact_mod_cast ne_of_gt hν)
  have htransform : barrierExponentialTransform νu F =
      (fun x ↦ Real.exp (-(F x / (ν : ℝ)))) := by
    funext x
    change Real.exp (-F x / (ν : ℝ)) = Real.exp (-(F x / (ν : ℝ)))
    rw [neg_div]
  rw [← htransform]
  constructor
  · intro hF
    exact hF.concaveOn_exp_neg_div (show ν ≤ (νu : NNReal) by simp [νu])
  · intro hconc
    refine ⟨hFsc, ?_⟩
    intro x hx
    apply (_root_.IsSelfConcordantBarrierOnWith.gradient_sq_le_mul_hessian_iff_barrier_bound
      (hFsc.hessian_isPositive hx)).mpr
    simpa [νu] using gradient_sq_le_hessian_of_concave_barrier_exp hFsc hx hconc

/-- Along the segment between two points `x, y` in the domain of a `ν`-self-concordant
barrier `F`, the value at `x + α • (y - x)` is at most `F x - ν log (1 - α)`
for every `α ∈ [0, 1)`. -/
theorem IsSelfConcordantBarrierOnWith.segment_upper_bound_log_one_sub
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    (hF : IsSelfConcordantBarrierOnWith dom ν F)
    {x y : E} (hx : x ∈ dom) (hy : y ∈ dom) {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    F (x + α • (y - x)) ≤ F x - (ν : ℝ) * Real.log (1 - α) := by
  rcases hα with ⟨hα0, hα1⟩
  by_cases hαzero : α = 0
  · subst α
    simp
  set z : E := x + α • (y - x)
  have hz_eq : z = (1 - α) • x + α • y := by
    dsimp [z]
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαzero)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hab : (1 - α) + α = 1 := by ring
  -- Drop the nonnegative endpoint term in the concavity bound and take logarithms.
  have segment_upper_bound_at_scale {p : NNRealˣ} (hνp : ν ≤ (p : NNReal)) :
      F z ≤ F x - (p : ℝ) * Real.log (1 - α) := by
    have hconc := hF.concaveOn_exp_neg_div hνp
    have hsegment := hconc.2 hx hy h1α_pos.le hα0 hab
    have hleft :
        (1 - α) * Real.exp (-F x / (p : ℝ)) ≤ Real.exp (-F z / (p : ℝ)) := by
      calc
        (1 - α) * Real.exp (-F x / (p : ℝ)) ≤
            (1 - α) * Real.exp (-F x / (p : ℝ)) + α * Real.exp (-F y / (p : ℝ)) :=
          le_add_of_nonneg_right (mul_nonneg hα0 (Real.exp_pos _).le)
        _ ≤ Real.exp (-F z / (p : ℝ)) := by
          simpa [barrierExponentialTransform, hz_eq] using hsegment
    have hlog := Real.log_le_log (mul_pos h1α_pos (Real.exp_pos _)) hleft
    rw [Real.log_mul h1α_pos.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hlog
    have hp_pos : 0 < (p : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero p))
    have hfrac : F z / (p : ℝ) ≤ F x / (p : ℝ) - Real.log (1 - α) := by
      simp only [neg_div] at hlog
      linarith only [hlog]
    have hscaled := (div_le_iff₀ hp_pos).mp hfrac
    rw [sub_mul, div_mul_cancel₀ _ hp_pos.ne', mul_comm (Real.log (1 - α))] at hscaled
    exact hscaled
  by_cases hν : ν = 0
  · -- At zero barrier parameter, choose a scale whose correction is half the assumed increase.
    have hlog_neg : Real.log (1 - α) < 0 :=
      Real.log_neg h1α_pos (by linarith)
    by_contra hz_gt
    have hz_gt' : F x < F z := by
      simpa [hν] using hz_gt
    let p0 : ℝ := (F z - F x) / (-(2 * Real.log (1 - α)))
    have hp0_pos : 0 < p0 :=
      div_pos (sub_pos.mpr hz_gt') (by linarith)
    have hpNN_ne : (⟨p0, hp0_pos.le⟩ : NNReal) ≠ 0 :=
      NNReal.coe_ne_zero.mp hp0_pos.ne'
    let p : NNRealˣ := Units.mk0 (⟨p0, hp0_pos.le⟩ : NNReal) hpNN_ne
    have hp_eq : (p : ℝ) = p0 := rfl
    have hz_le := segment_upper_bound_at_scale (p := p) (by simp [hν])
    rw [hp_eq] at hz_le
    have hfx : F x - p0 * Real.log (1 - α) = F x + (F z - F x) / 2 := by
      dsimp [p0]
      field_simp [hlog_neg.ne]
      <;> ring
    rw [hfx] at hz_le
    linarith
  · let p : NNRealˣ := Units.mk0 ν hν
    exact segment_upper_bound_at_scale (p := p) (le_refl ν)

/-- The negative exponential transform `x ↦ -exp (-(F x / ν))` of a standard
self-concordant function is `C¹` on its domain. -/
private lemma neg_exp_neg_div_contDiffOn
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    (hFsc : IsStandardSelfConcordantOn dom F) (_hν : 0 < (ν : ℝ)) :
    ContDiffOn ℝ 1 (fun z ↦ -Real.exp (-(F z / (ν : ℝ)))) dom := by
  -- The transform is obtained from `F` by dividing by the positive constant `ν`,
  -- negating, composing with `exp`, and negating again.
  simpa using
    ((((hFsc.contDiffOn.of_le
        (show (1 : WithTop ℕ∞) ≤ (3 : WithTop ℕ∞) by norm_num)).div_const (ν : ℝ)).neg).exp).neg

/-- On the open domain of a standard self-concordant function, the within-gradient of
`-exp (-(F / ν))` at `x` is `exp (-(F x / ν)) / ν` times the ambient gradient of `F`. -/
private lemma gradientWithin_neg_exp_neg_div_eq
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    (hFsc : IsStandardSelfConcordantOn dom F) (_hν : 0 < (ν : ℝ))
    {x : E} (hx : x ∈ dom) :
    gradientWithin (fun z ↦ -Real.exp (-(F z / (ν : ℝ)))) dom x =
      ((Real.exp (-(F x / (ν : ℝ))) / (ν : ℝ)) • ∇ F x) := by
  -- First identify the ambient gradient of the exponential transform by the chain rule.
  have hFx_diff : DifferentiableAt ℝ F x := by
    exact
      (hFsc.contDiffOn.of_le
        (show (1 : WithTop ℕ∞) ≤ (3 : WithTop ℕ∞) by norm_num)).contDiffAt
          (hFsc.isOpen_domain.mem_nhds hx) |>.differentiableAt one_ne_zero
  have hgradAt :
      HasGradientAt (fun z ↦ -Real.exp (-(F z / (ν : ℝ))))
        (((Real.exp (-(F x / (ν : ℝ))) / (ν : ℝ)) • ∇ F x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hFDeriv :
        HasFDerivAt F (InnerProductSpace.toDual ℝ E (∇ F x)) x := hFx_diff.hasGradientAt.hasFDerivAt
    have hdiv :
        HasFDerivAt (fun z ↦ F z / (ν : ℝ))
          ((1 / (ν : ℝ)) • InnerProductSpace.toDual ℝ E (∇ F x)) x := by
      simpa [div_eq_mul_inv] using hFDeriv.mul_const ((ν : ℝ)⁻¹)
    have hneg_div :
        HasFDerivAt (fun z ↦ -(F z / (ν : ℝ)))
          (-((1 / (ν : ℝ)) • InnerProductSpace.toDual ℝ E (∇ F x))) x := by
      exact hdiv.neg
    have hExp :
        HasFDerivAt (fun z ↦ Real.exp (-(F z / (ν : ℝ))))
          (Real.exp (-(F x / (ν : ℝ))) •
            (-((1 / (ν : ℝ)) • InnerProductSpace.toDual ℝ E (∇ F x)))) x := by
      simpa using hneg_div.exp
    -- One final negation turns the derivative into the positive textbook scalar factor.
    have hneg := hExp.neg
    change HasFDerivAt (fun z ↦ -Real.exp (-(F z / (ν : ℝ))))
      (-(Real.exp (-(F x / (ν : ℝ))) •
        (-((1 / (ν : ℝ)) • InnerProductSpace.toDual ℝ E (∇ F x))))) x at hneg
    simpa only [map_smul, smul_neg, neg_neg, smul_smul, div_eq_mul_inv, one_mul] using hneg
  -- On an open domain, the within-gradient agrees with the ambient gradient.
  calc
    gradientWithin (fun z ↦ -Real.exp (-(F z / (ν : ℝ)))) dom x
        = ∇ (fun z ↦ -Real.exp (-(F z / (ν : ℝ)))) x := by
            rw [gradientWithin, gradient, fderivWithin_of_isOpen hFsc.isOpen_domain hx]
    _ = ((Real.exp (-(F x / (ν : ℝ))) / (ν : ℝ)) • ∇ F x) := hgradAt.gradient

/-- For `ν > 0`, the tangent-plane inequality for the negative exponential transform
forces the logarithm argument to be positive and gives the logarithmic lower bound. -/
private lemma logarithmic_bound_of_neg_exp_tangent
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    (hν : 0 < (ν : ℝ)) {x y : E} (_hx : x ∈ dom) (_hy : y ∈ dom)
    (htangent :
      -Real.exp (-(F y / (ν : ℝ))) ≥
        -Real.exp (-(F x / (ν : ℝ))) +
          inner ℝ (((Real.exp (-(F x / (ν : ℝ))) / (ν : ℝ)) • ∇ F x)) (y - x)) :
    let t := 1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)
    0 < t ∧ F y ≥ F x - (ν : ℝ) * Real.log t := by
  dsimp
  have hν_ne : (ν : ℝ) ≠ 0 := by
    linarith
  have hpair :
      inner ℝ
          (((Real.exp (-(F x / (ν : ℝ))) / (ν : ℝ)) • ∇ F x)) (y - x) =
        (Real.exp (-(F x / (ν : ℝ))) / (ν : ℝ)) * inner ℝ (∇ F x) (y - x) := by
    rw [real_inner_smul_left]
  have hfactor :
      Real.exp (-(F x / (ν : ℝ))) *
          (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)) =
        Real.exp (-(F x / (ν : ℝ))) -
          (Real.exp (-(F x / (ν : ℝ))) / (ν : ℝ)) * inner ℝ (∇ F x) (y - x) := by
    field_simp [hν_ne]
  -- Rewrite the tangent inequality as an upper bound on the exponential term at `y`.
  have hraw :
      Real.exp (-(F y / (ν : ℝ))) ≤
        Real.exp (-(F x / (ν : ℝ))) -
          (Real.exp (-(F x / (ν : ℝ))) / (ν : ℝ)) * inner ℝ (∇ F x) (y - x) := by
    rw [hpair] at htangent
    linarith
  have hexp_le :
      Real.exp (-(F y / (ν : ℝ))) ≤
        Real.exp (-(F x / (ν : ℝ))) *
          (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)) := by
    rw [hfactor]
    exact hraw
  -- The positive exponential term forces the logarithm argument to be positive as well.
  have ht_pos :
      0 < 1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x) := by
    by_contra ht_nonpos
    have hprod_nonpos :
        Real.exp (-(F x / (ν : ℝ))) *
            (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)) ≤
          0 := by
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt ht_nonpos)
    exact (not_le_of_gt (Real.exp_pos _)) (le_trans hexp_le hprod_nonpos)
  -- Taking logarithms now converts the exponential inequality back to the stated bound for `F`.
  refine ⟨ht_pos, ?_⟩
  have hlog :
      -(F y / (ν : ℝ)) ≤
        -(F x / (ν : ℝ)) +
          Real.log (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)) := by
    have hlog_raw := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_mul (Real.exp_ne_zero _) ht_pos.ne', Real.log_exp] at hlog_raw
    simpa using hlog_raw
  have hfrac :
      F x / (ν : ℝ) -
          Real.log (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)) ≤
        F y / (ν : ℝ) := by
    linarith
  have hrewrite :
      (F x - (ν : ℝ) * Real.log
          (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x))) / (ν : ℝ) =
        F x / (ν : ℝ) -
          Real.log (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)) := by
    field_simp [hν_ne]
  have hdiv :
      (F x - (ν : ℝ) * Real.log
          (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x))) / (ν : ℝ) ≤
        F y / (ν : ℝ) := by
    rwa [hrewrite]
  exact (div_le_div_iff_of_pos_right hν).mp hdiv

/-- For `ν > 0`, exponentiating the logarithmic lower bound with positive argument
recovers the tangent-plane inequality for the negative exponential transform. -/
private lemma neg_exp_tangent_of_logarithmic_bound
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    (hν : 0 < (ν : ℝ)) {x y : E} (_hx : x ∈ dom) (_hy : y ∈ dom)
    (hbound :
      let t := 1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)
      0 < t ∧ F y ≥ F x - (ν : ℝ) * Real.log t) :
    -Real.exp (-(F y / (ν : ℝ))) ≥
      -Real.exp (-(F x / (ν : ℝ))) +
        inner ℝ (((Real.exp (-(F x / (ν : ℝ))) / (ν : ℝ)) • ∇ F x)) (y - x) := by
  dsimp at hbound ⊢
  rcases hbound with ⟨ht_pos, hFy⟩
  have hν_ne : (ν : ℝ) ≠ 0 := by
    linarith
  have hdiv :
      (F x - (ν : ℝ) * Real.log
          (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x))) / (ν : ℝ) ≤
        F y / (ν : ℝ) := by
    exact div_le_div_of_nonneg_right hFy hν.le
  have hfrac :
      F x / (ν : ℝ) -
          Real.log (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)) ≤
        F y / (ν : ℝ) := by
    have hrewrite :
        (F x - (ν : ℝ) * Real.log
            (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x))) / (ν : ℝ) =
          F x / (ν : ℝ) -
            Real.log (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)) := by
      field_simp [hν_ne]
    rwa [hrewrite] at hdiv
  have hlog :
      -(F y / (ν : ℝ)) ≤
        -(F x / (ν : ℝ)) +
          Real.log (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)) := by
    linarith
  have hexp_le :
      Real.exp (-(F y / (ν : ℝ))) ≤
        Real.exp (-(F x / (ν : ℝ))) *
          (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)) := by
    -- Exponentiate the logarithmic inequality to recover the affine support factor.
    calc
      Real.exp (-(F y / (ν : ℝ))) = Real.exp (-(F y / (ν : ℝ))) := by rfl
      _ ≤
          Real.exp
            (-(F x / (ν : ℝ)) +
              Real.log (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x))) := by
            exact Real.exp_le_exp.mpr hlog
      _ =
          Real.exp (-(F x / (ν : ℝ))) *
            (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)) := by
            rw [Real.exp_add, Real.exp_log ht_pos]
  have hpair :
      inner ℝ
          (((Real.exp (-(F x / (ν : ℝ))) / (ν : ℝ)) • ∇ F x)) (y - x) =
        (Real.exp (-(F x / (ν : ℝ))) / (ν : ℝ)) * inner ℝ (∇ F x) (y - x) := by
    rw [real_inner_smul_left]
  have hfactor :
      Real.exp (-(F x / (ν : ℝ))) *
          (1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)) =
        Real.exp (-(F x / (ν : ℝ))) -
          (Real.exp (-(F x / (ν : ℝ))) / (ν : ℝ)) * inner ℝ (∇ F x) (y - x) := by
    field_simp [hν_ne]
  rw [hpair]
  have hraw :
      Real.exp (-(F y / (ν : ℝ))) ≤
        Real.exp (-(F x / (ν : ℝ))) -
          (Real.exp (-(F x / (ν : ℝ))) / (ν : ℝ)) * inner ℝ (∇ F x) (y - x) := by
    rw [hfactor] at hexp_le
    exact hexp_le
  linarith

/-- For a standard self-concordant function `F`, being a
`ν`-self-concordant barrier with `ν > 0` is equivalent to the logarithmic lower Taylor bound
`F(y) ≥ F(x) - ν log (1 - ν⁻¹ ⟪∇ F(x), y - x⟫)` on the domain, together with the required
positivity of the logarithm argument. -/
theorem isSelfConcordantBarrierOnWith_iff_log_taylor_lower_bound
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    (hFsc : IsStandardSelfConcordantOn dom F) (hν : 0 < (ν : ℝ)) :
    IsSelfConcordantBarrierOnWith dom ν F ↔
      ∀ {x y : E} (hx : x ∈ dom) (hy : y ∈ dom),
        let t := 1 - (1 / (ν : ℝ)) * inner ℝ (∇ F x) (y - x)
        0 < t ∧ F y ≥ F x - (ν : ℝ) * Real.log t := by
  -- Use concavity of the exponential transform and the tangent-plane criterion for its negative.
  rw [isSelfConcordantBarrierOnWith_iff_concaveOn_exp_neg_div hFsc hν, ← neg_convexOn_iff]
  change ConvexOn ℝ dom (fun z ↦ -Real.exp (-(F z / (ν : ℝ)))) ↔ _
  have hC1 := neg_exp_neg_div_contDiffOn hFsc hν
  constructor
  · intro hconv x y hx hy
    have htangent := hconv.lower_tangent_plane x hx (hC1.differentiableOn_one x hx) y hy
    rw [gradientWithin_neg_exp_neg_div_eq hFsc hν hx] at htangent
    exact logarithmic_bound_of_neg_exp_tangent hν hx hy htangent
  · intro hbound
    refine (convexOn_iff_lower_tangent_plane_of_contDiffOn hFsc.convex_domain hC1).2 ?_
    intro x hx y hy
    rw [gradientWithin_neg_exp_neg_div_eq hFsc hν hx]
    exact neg_exp_tangent_of_logarithmic_bound hν hx hy (hbound hx hy)

end ConvexAnalysis

end
