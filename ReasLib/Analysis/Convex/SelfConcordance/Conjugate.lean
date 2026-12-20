/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SelfConcordance
public import ReasLib.Analysis.Convex.Conjugate.Primal
public import ReasLib.Analysis.Convex.Subdifferential.WithTopGradient
import ReasLib.Analysis.Convex.SelfConcordance.Loewner
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Fenchel conjugates of self-concordant functions

A unique interior maximizer in the Fenchel support problem gives an
invertible primal Hessian and identifies the gradient of the conjugate
with that maximizer. With a unique interior maximizer at each finite
dual slope, the dual Hessian is the inverse of the primal Hessian at the
corresponding maximizer. The module also gives a barrier criterion for
a standard self-concordant conjugate whose gradient equals its Hessian
applied to the dual point.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 5.
-/

public section

namespace ConvexAnalysis

open scoped ConvexAnalysis Gradient

section Barrier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The real part of the Fenchel dual of `f` is a `ν`-self-concordant barrier on its finite-value
domain if it is standard self-concordant there, its gradient at each point `s` equals its Hessian
applied to `s`, and its Hessian quadratic form in the direction `s` is at most `ν`. -/
theorem fenchelDual_realPart_isSelfConcordantBarrierOnWith {f : E → WithTop ℝ} {ν : NNReal}
    (hgradient : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
      ∇ (extendedRealRealPart (f⋆)) s = hessian (extendedRealRealPart (f⋆)) s s)
    (hsc : IsStandardSelfConcordantOn (finite_domain (f⋆)) (extendedRealRealPart (f⋆)))
    (hbound : ∀ s ∈ finite_domain (f⋆),
      inner ℝ s (hessian (extendedRealRealPart (f⋆)) s s) ≤ (ν : ℝ)) :
    IsSelfConcordantBarrierOnWith (finite_domain (f⋆)) ν (extendedRealRealPart (f⋆)) :=
  IsSelfConcordantBarrierOnWith.of_gradient_eq_hessian_apply_self hgradient hsc hbound

end Barrier

section SupportDuality

open Filter
open scoped Topology WithTopConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → WithTop ℝ} {xStar : E → E}

/-- The derivative of the gradient along an affine line, paired with a fixed
vector, is the corresponding Hessian pairing. -/
private lemma scalarizedGradientLine_hasDerivAt
    (hf_contDiff : ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)))
    {x d v : E} {t : ℝ} (hxt : x + t • d ∈ interior (dom f)) :
    HasDerivAt (fun s : ℝ ↦ inner ℝ (∇ (withTopRealPart f) (x + s • d)) v)
      (inner ℝ (hessian (withTopRealPart f) (x + t • d) d) v) t := by
  have hgrad :=
    (hf_contDiff.contDiffAt (isOpen_interior.mem_nhds hxt)).differentiableAt_gradient_of_two
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
    have hline_eq : (AffineMap.lineMap x (x + d) : ℝ → E) = fun s ↦ x + s • d := by
      funext s
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
    simpa only [hline_eq, add_sub_cancel_left] using
      (AffineMap.hasDerivAt_lineMap (a := x) (b := x + d) (x := t))
  have hgradLine :
      HasFDerivAt (fun s : ℝ ↦ ∇ (withTopRealPart f) (x + s • d))
        ((hessian (withTopRealPart f) (x + t • d)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ d)) t := by
    -- Differentiate the gradient field and compose it with the affine-line derivative.
    simpa only [hessian_def, Function.comp_def] using hgrad.hasFDerivAt.comp t hline.hasFDerivAt
  let φ : E →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E) v
  have hscalar :
      HasFDerivAt (fun s : ℝ ↦ φ (∇ (withTopRealPart f) (x + s • d)))
        (φ.comp ((hessian (withTopRealPart f) (x + t • d)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ d))) t := by
    -- Postcompose the gradient line with the fixed scalar functional `w ↦ ⟪w, v⟫`.
    exact φ.hasFDerivAt.comp t hgradLine
  simpa [φ, InnerProductSpace.toDual_apply_apply, real_inner_comm] using hscalar.hasDerivAt

/-- A Hessian-kernel direction at an interior point of a self-concordant
function leaves the gradient constant along a sufficiently short affine line. -/
private lemma localGradient_eq_s_onKernelLine
    (hf_contDiff : ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)))
    (hself : IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    {s x u : E}
    (hx : x ∈ interior (dom f))
    (hx_grad : ∇ (withTopRealPart f) x = s)
    (hu_hess : hessian (withTopRealPart f) x u = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| < ε →
      x + t • u ∈ interior (dom f) ∧ ∇ (withTopRealPart f) (x + t • u) = s := by
  rcases hself with ⟨Mf0, hMf0⟩
  let Mf : NNReal := Mf0 + 1
  have hMf : IsSelfConcordantOnWith (interior (dom f)) Mf (withTopRealPart f) :=
    IsSelfConcordantOnWith.of_le hMf0 (by
      change Mf0 ≤ Mf0 + 1
      simp)
  have hMf_pos : 0 < (Mf : ℝ) := by
    dsimp [Mf]
    positivity
  have hx_nhds : interior (dom f) ∈ nhds x :=
    IsOpen.mem_nhds isOpen_interior hx
  rcases Metric.mem_nhds_iff.mp hx_nhds with ⟨εdom, hεdom_pos, hεdom_mem⟩
  let ε : ℝ := εdom / (‖u‖ + 1)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    positivity
  let r : ℝ := (1 / (Mf : ℝ)) / 2
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have hr_nonneg : 0 ≤ r := le_of_lt hr_pos
  have hr_lt_inv : r < 1 / (Mf : ℝ) := by
    simpa [r] using half_lt_self (one_div_pos.mpr hMf_pos)
  have hlineInterior : ∀ {t : ℝ}, |t| < ε → x + t • u ∈ interior (dom f) := by
    intro t ht
    have hden_pos : 0 < ‖u‖ + 1 := by positivity
    have hmul_lt :
        |t| * (‖u‖ + 1) < εdom := by
      have hbase : |t| < εdom / (‖u‖ + 1) := by
        simpa [ε] using ht
      exact (lt_div_iff₀ hden_pos).mp hbase
    have hnorm_lt : ‖(x + t • u) - x‖ < εdom := by
      have hmul_le : |t| * ‖u‖ ≤ |t| * (‖u‖ + 1) := by
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg t)
      have : ‖(x + t • u) - x‖ ≤ |t| * (‖u‖ + 1) := by
        simpa [norm_smul] using hmul_le
      exact lt_of_le_of_lt this hmul_lt
    exact hεdom_mem (by
      rw [Metric.mem_ball, dist_eq_norm]
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hnorm_lt)
  have hlineHessian :
      ∀ {t : ℝ}, |t| < ε →
        hessian (withTopRealPart f) (x + t • u) = hessian (withTopRealPart f) x := by
    intro t ht
    have htInterior : x + t • u ∈ interior (dom f) := hlineInterior ht
    have hquad_nonneg :
        0 ≤ inner ℝ ((x + t • u) - x)
          (hessian (withTopRealPart f) x ((x + t • u) - x)) :=
      hMf.hessian_posSemidef hx ((x + t • u) - x)
    have hdisplacement : (x + t • u) - x = t • u := add_sub_cancel_left _ _
    have hquad_zero :
        inner ℝ ((x + t • u) - x)
          (hessian (withTopRealPart f) x ((x + t • u) - x)) = 0 := by
      simp [hdisplacement, hu_hess]
    have htDikin : x + t • u ∈ openDikinEllipsoid (withTopRealPart f) x r := by
      rw [mem_openDikinEllipsoid_iff_hessian_quadratic_lt_sq
        (f := withTopRealPart f) (x := x) (y := x + t • u) hquad_nonneg hr_nonneg]
      rw [hquad_zero]
      exact sq_pos_of_pos hr_pos
    rcases hMf.hessian_loewner_bounds_of_exact_local_radius hx htInterior hr_lt_inv htDikin with
      ⟨hlower, hupper⟩
    have hnorm_zero :
        hessianLocalNorm (withTopRealPart f) x ((x + t • u) - x) = 0 := by
      rw [hessianLocalNorm_def, hquad_zero, Real.sqrt_zero]
    rw [hnorm_zero] at hupper hlower
    exact le_antisymm (by simpa using hupper) (by simpa using hlower)
  have hlineGradient : ∀ {t : ℝ}, |t| < ε → ∇ (withTopRealPart f) (x + t • u) = s := by
    intro t ht
    apply ext_inner_right ℝ
    intro v
    let φ : ℝ → ℝ := fun τ ↦ inner ℝ (∇ (withTopRealPart f) (x + τ • u)) v
    have hdiffOn : DifferentiableOn ℝ φ (Set.Ioo (-ε) ε) := by
      intro τ hτ
      have hτ_abs : |τ| < ε := by
        exact abs_lt.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hdiffτ :
          DifferentiableAt ℝ (fun s : ℝ ↦ inner ℝ (∇ (withTopRealPart f) (x + s • u)) v) τ :=
        (scalarizedGradientLine_hasDerivAt (f := f) hf_contDiff
          (x := x) (d := u) (v := v) (t := τ) (hlineInterior hτ_abs)).differentiableAt
      exact hdiffτ.differentiableWithinAt
    have hderiv_zero : Set.EqOn (deriv φ) 0 (Set.Ioo (-ε) ε) := by
      intro τ hτ
      have hτ_abs : |τ| < ε := by
        exact abs_lt.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hu_hessτ : hessian (withTopRealPart f) (x + τ • u) u = 0 := by
        simpa [hlineHessian hτ_abs] using hu_hess
      simpa [φ, hu_hessτ] using
        (scalarizedGradientLine_hasDerivAt (f := f) hf_contDiff
          (x := x) (d := u) (v := v) (t := τ) (hlineInterior hτ_abs)).deriv
    have hzero_mem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := by
      constructor <;> linarith
    have ht_mem : t ∈ Set.Ioo (-ε) ε := by
      exact abs_lt.mp ht
    have hconst :
        φ t = φ 0 :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiffOn hderiv_zero ht_mem
        hzero_mem
    calc
      inner ℝ (∇ (withTopRealPart f) (x + t • u)) v = φ t := rfl
      _ = φ 0 := hconst
      _ = inner ℝ (∇ (withTopRealPart f) x) v := by simp [φ]
      _ = inner ℝ s v := by simp [hx_grad]
  refine ⟨ε, hε_pos, ?_⟩
  intro t ht
  exact ⟨hlineInterior ht, hlineGradient ht⟩

/-- At a unique interior Fenchel-support maximizer of a closed convex
self-concordant primal function, the primal Hessian is invertible. -/
theorem fenchelConjugate_primalHessian_isInvertible_of_fenchelSupport_isMaxOn
    (f : E → WithTop ℝ) {s x : E}
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (_hinterior_nonempty : (interior (dom f)).Nonempty)
    (_hs : s ∈ finite_domain (f⋆))
    (hx : x ∈ interior (dom f))
    (hx_isMaximizer :
      IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x)
    (hx_unique :
      ∀ ⦃y : E⦄, y ∈ dom f →
        IsMaxOn (fun z : E ↦ inner ℝ s z - withTopRealPart f z) (dom f) y → y = x) :
    (hessian (withTopRealPart f) x).IsInvertible := by
  have hf_contDiff : ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)) := by
    -- Self-concordance already provides the `C²` regularity needed for the Hessian argument.
    rcases hself with ⟨Mf, hMf⟩
    exact hMf.contDiffOn.of_le (by norm_num)
  have hx_grad : ∇ (withTopRealPart f) x = s :=
    gradient_eq_of_fenchelSupport_isMaxOn_interior (f := f) hf_contDiff hx hx_isMaximizer
  have hinj : Function.Injective ⇑(hessian (withTopRealPart f) x) := by
    intro u v huv
    have huv_zero : hessian (withTopRealPart f) x (u - v) = 0 := by
      simp [map_sub, huv]
    obtain ⟨ε, hε_pos, hline⟩ :=
      localGradient_eq_s_onKernelLine (f := f) hf_contDiff hself hx hx_grad huv_zero
    let t : ℝ := ε / 2
    have ht_abs : |t| < ε := by
      dsimp [t]
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hy : x + t • (u - v) ∈ interior (dom f) := (hline t ht_abs).1
    have hy_grad : ∇ (withTopRealPart f) (x + t • (u - v)) = s := (hline t ht_abs).2
    have hy_isMaximizer :
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) (x + t • (u - v)) :=
      fenchelSupport_isMaxOn_of_gradient_eq_interior hf_closedConvex hf_contDiff hy hy_grad
    have hy_eq : x + t • (u - v) = x := hx_unique (interior_subset hy) hy_isMaximizer
    have htuv : t • (u - v) = 0 := by
      exact add_eq_left.mp hy_eq
    have ht_ne : t ≠ 0 := by
      dsimp [t]
      linarith
    have huv_eq : u - v = 0 := (smul_eq_zero.mp htuv).resolve_left ht_ne
    exact sub_eq_zero.mp huv_eq
  have hker :
      (hessian (withTopRealPart f) x).ker = ⊥ := by
    exact LinearMap.ker_eq_bot.mpr (by simpa using hinj)
  have hrange :
      (hessian (withTopRealPart f) x).range = ⊤ := by
    exact LinearMap.range_eq_top.2 <|
      LinearMap.surjective_of_injective (f := (hessian (withTopRealPart f) x).toLinearMap)
        (by simpa using hinj)
  let e : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofBijective (hessian (withTopRealPart f) x) hker hrange
  exact ⟨e, ContinuousLinearEquiv.coe_ofBijective _ hker hrange⟩

/-- An invertible primal Hessian at an interior point gives a local inverse of
the primal gradient whose derivative at the corresponding slope is the inverse Hessian. -/
private lemma primalGradient_localInverse_atSupportMaximizer
    (hf_contDiff : ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)))
    {s x : E}
    (hx : x ∈ interior (dom f))
    (hx_grad : ∇ (withTopRealPart f) x = s)
    (hinv : (hessian (withTopRealPart f) x).IsInvertible) :
    ∃ ψ : E → E,
      ψ s = x ∧
      HasFDerivAt ψ (hessian (withTopRealPart f) x).inverse s ∧
      Filter.Tendsto ψ (nhds s) (nhds x) ∧
      ∀ᶠ t in nhds s, ∇ (withTopRealPart f) (ψ t) = t := by
  let G : E → E := ∇ (withTopRealPart f)
  let H : E →L[ℝ] E := hessian (withTopRealPart f) x
  obtain ⟨e, he⟩ := hinv
  have hf_at : ContDiffAt ℝ 2 (withTopRealPart f) x :=
    hf_contDiff.contDiffAt (isOpen_interior.mem_nhds hx)
  have hgrad_C1 : ContDiffAt ℝ 1 G x := by
    apply ContDiffAt.gradient_succ (n := 1)
    rwa [show ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 by decide]
  have hgrad_fderiv : HasFDerivAt G H x := by
    simpa only [G, H, hessian_def] using hf_at.differentiableAt_gradient_of_two.hasFDerivAt
  have hgrad_fderiv_e : HasFDerivAt G (e : E →L[ℝ] E) x := by
    -- The chosen continuous linear equivalence is exactly the invertible Hessian.
    rw [he]
    exact hgrad_fderiv
  have hstrict : HasStrictFDerivAt G (e : E →L[ℝ] E) x := by
    -- Upgrade the `C¹` derivative at `x` to the strict derivative required by the inverse API.
    exact hgrad_C1.hasStrictFDerivAt' hgrad_fderiv_e one_ne_zero
  let ψ : E → E := hstrict.localInverse G e x
  have he_inverse : (e.symm : E →L[ℝ] E) = H.inverse := by
    -- Normalize the inverse-function derivative to the project's `ContinuousLinearMap.inverse`.
    calc
      (e.symm : E →L[ℝ] E) = (e : E →L[ℝ] E).inverse := by
        symm
        exact ContinuousLinearMap.inverse_equiv e
      _ = H.inverse := congrArg (fun L : E →L[ℝ] E ↦ L.inverse) he
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · -- The local inverse sends the base dual slope `s = G x` back to the maximizer `x`.
    rw [← hx_grad]
    exact hstrict.localInverse_apply_image
  · -- The inverse-function theorem gives the derivative of the branch as the inverse Hessian.
    rw [← hx_grad, ← he_inverse]
    exact hstrict.to_localInverse.hasFDerivAt
  · -- The same inverse-function package also controls the branch's limit back to `x`.
    rw [← hx_grad]
    exact hstrict.localInverse_tendsto
  · -- Near `s`, the branch is a genuine right inverse of the primal gradient map.
    rw [← hx_grad]
    exact hstrict.eventually_right_inverse

/-- Near a slope with a local inverse branch of the primal gradient returning to
an interior point, the Fenchel dual real part equals the support value along that branch. -/
private lemma fenchelConjugate_eventuallyEq_supportModel_of_localInverse
    (hf_closedConvex : ClosedConvexFunction f)
    (hf_contDiff : ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)))
    {s x : E} {ψ : E → E}
    (hx : x ∈ interior (dom f))
    (hψ_tendsto : Filter.Tendsto ψ (nhds s) (nhds x))
    (hψ_right_inverse : ∀ᶠ t in nhds s, ∇ (withTopRealPart f) (ψ t) = t) :
    extendedRealRealPart (f⋆) =ᶠ[nhds s] fun t ↦ inner ℝ t (ψ t) - withTopRealPart f (ψ t) := by
  have hψ_memInterior : ∀ᶠ t in nhds s, ψ t ∈ interior (dom f) := by
    -- The branch converges back to the interior maximizer, so it stays interior nearby.
    exact hψ_tendsto (IsOpen.mem_nhds isOpen_interior hx)
  filter_upwards [hψ_memInterior, hψ_right_inverse] with t htInterior htGradient
  have htMax :
      IsMaxOn (fun y : E ↦ inner ℝ t y - withTopRealPart f y) (dom f) (ψ t) :=
    fenchelSupport_isMaxOn_of_gradient_eq_interior hf_closedConvex hf_contDiff htInterior htGradient
  -- Once `ψ t` is recognized as the support maximizer at slope `t`, the dual value is exactly
  -- the realized support term.
  simpa using
    extendedRealRealPart_fenchelDual_eq_support_value_of_isMaxOn
      (f := f) (s := t) (x := ψ t) (interior_subset htInterior) htMax

/-- At a slope equal to the primal gradient at the branch point, the two
chain-rule terms involving the branch derivative cancel, leaving the branch point as the
gradient of the support value. -/
private lemma supportModel_hasGradientAt_of_localInverse
    {s x : E} {ψ : E → E}
    (hF_grad : HasGradientAt (withTopRealPart f) s x)
    (hψ : ψ s = x)
    (hψ_deriv : HasFDerivAt ψ (hessian (withTopRealPart f) x).inverse s) :
    HasGradientAt (fun t ↦ inner ℝ t (ψ t) - withTopRealPart f (ψ t)) x s := by
  let D := (hessian (withTopRealPart f) x).inverse
  let L := (fderivInnerCLM ℝ (s, x)).comp ((ContinuousLinearMap.id ℝ E).prod D)
  have hInner : HasFDerivAt (fun t ↦ inner ℝ t (ψ t)) L s := by
    -- Differentiate the support pairing by the product rule for the inner product.
    have hId : HasFDerivAt (fun t : E ↦ t) (ContinuousLinearMap.id ℝ E) s :=
      hasFDerivAt_id s
    change HasFDerivAt _ ((fderivInnerCLM ℝ (s, x)).comp
      ((ContinuousLinearMap.id ℝ E).prod D)) s
    rw [← hψ]
    exact hId.inner ℝ hψ_deriv
  have hF_grad_at_ψs :
      HasFDerivAt (withTopRealPart f) ((InnerProductSpace.toDual ℝ E) s) (ψ s) := by
    rw [hψ]
    exact hF_grad.hasFDerivAt
  have hPrimalComp :
      HasFDerivAt (fun t ↦ withTopRealPart f (ψ t))
        (((InnerProductSpace.toDual ℝ E) s).comp D) s :=
    hF_grad_at_ψs.comp s hψ_deriv
  have hcancel : L - ((InnerProductSpace.toDual ℝ E) s).comp D =
      (InnerProductSpace.toDual ℝ E) x := by
    -- The two chain-rule terms involving the branch derivative have the same slope.
    apply ContinuousLinearMap.ext
    intro v
    simp only [L, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply]
    rw [add_sub_cancel_left, real_inner_comm]
  have hModel := hInner.fun_sub hPrimalComp
  rw [hcancel] at hModel
  exact hasGradientAt_iff_hasFDerivAt.mpr hModel

/-- At a finite dual slope with a unique interior support maximizer `x` for a
closed convex self-concordant primal function, the Fenchel dual real part has gradient `x`. -/
theorem fenchelConjugate_hasGradientAt_of_fenchelSupport_isMaxOn
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    {s x : E}
    (hs : s ∈ finite_domain (f⋆))
    (hx : x ∈ interior (dom f))
    (hmax : IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x)
    (hunique :
      ∀ ⦃y : E⦄, y ∈ dom f →
        IsMaxOn (fun z : E ↦ inner ℝ s z - withTopRealPart f z) (dom f) y → y = x) :
    HasGradientAt (extendedRealRealPart (f⋆)) x s := by
  have hf_contDiff : ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)) := by
    -- Self-concordance supplies the `C²` regularity needed both for the primal gradient field
    -- and for the support-model transport.
    rcases hself with ⟨Mf, hMf⟩
    exact hMf.contDiffOn.of_le (by norm_num)
  have hx_grad : ∇ (withTopRealPart f) x = s :=
    gradient_eq_of_fenchelSupport_isMaxOn_interior (f := f) hf_contDiff hx hmax
  have hinv :
      (hessian (withTopRealPart f) x).IsInvertible :=
    fenchelConjugate_primalHessian_isInvertible_of_fenchelSupport_isMaxOn (f := f) hf_closedConvex hself
      hinterior_nonempty hs hx hmax hunique
  rcases primalGradient_localInverse_atSupportMaximizer (f := f) hf_contDiff hx hx_grad hinv with
    ⟨ψ, hψ, hψ_deriv, hψ_tendsto, hψ_right_inverse⟩
  have hsupportModelEq :
      extendedRealRealPart (f⋆) =ᶠ[nhds s] fun t ↦ inner ℝ t (ψ t) - withTopRealPart f (ψ t) :=
    fenchelConjugate_eventuallyEq_supportModel_of_localInverse
      (f := f) hf_closedConvex hf_contDiff hx hψ_tendsto hψ_right_inverse
  have hprimal_grad : HasGradientAt (withTopRealPart f) s x := by
    have hcontDiffAt :
        ContDiffAt ℝ 1 (withTopRealPart f) x := by
      -- Restrict the `C²` regularity to the maximizing primal point.
      exact (hf_contDiff.of_le (by norm_num)).contDiffAt (IsOpen.mem_nhds isOpen_interior hx)
    have hdiff :
        DifferentiableAt ℝ (withTopRealPart f) x := by
      -- The support-model calculation only needs the base-point gradient witness.
      exact hcontDiffAt.differentiableAt (by norm_num)
    simpa [hx_grad] using hdiff.hasGradientAt
  have hsupportModelGrad :
      HasGradientAt (fun t ↦ inner ℝ t (ψ t) - withTopRealPart f (ψ t)) x s :=
    supportModel_hasGradientAt_of_localInverse (s := s) (x := x)
      hprimal_grad hψ hψ_deriv
  -- The dual and the support model agree on a neighborhood of `s`, so they share the same
  -- gradient at that point.
  exact hsupportModelGrad.congr_of_eventuallyEq hsupportModelEq

/-- At a finite dual slope with a unique interior support maximizer `x` for a
closed convex self-concordant primal function, the Fenchel dual real part has gradient `x`
relative to the finite dual domain. -/
theorem fenchelConjugate_hasGradientWithinAt_of_fenchelSupport_isMaxOn
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    {s x : E}
    (hs : s ∈ finite_domain (f⋆))
    (hx : x ∈ interior (dom f))
    (hmax : IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x)
    (hunique :
      ∀ ⦃y : E⦄, y ∈ dom f →
        IsMaxOn (fun z : E ↦ inner ℝ s z - withTopRealPart f z) (dom f) y → y = x) :
    HasGradientWithinAt (extendedRealRealPart (f⋆)) x (finite_domain (f⋆)) s := by
  have hgradAt :
      HasGradientAt (extendedRealRealPart (f⋆)) x s :=
    fenchelConjugate_hasGradientAt_of_fenchelSupport_isMaxOn
      (f := f) hf_closedConvex hself hinterior_nonempty hs hx hmax hunique
  -- Once the whole-space gradient identity is available, the relative-domain version is the
  -- immediate restriction to `finite_domain (f⋆)`.
  simpa [HasGradientAt] using hgradAt.hasFDerivAt.hasFDerivWithinAt.hasGradientWithinAt

/-- If a closed convex primal function is self-concordant on its nonempty interior
and `xStar` gives the unique interior Fenchel-support maximizer at every finite dual slope,
then the dual real part has gradient `xStar s` at each such slope `s`, relative to the finite
dual domain. -/
theorem fenchelConjugate_hasGradientWithinAt
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_isMaximizer :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) (xStar s))
    (hxStar_unique :
      ∀ ⦃s x : E⦄, s ∈ finite_domain (f⋆) → x ∈ dom f →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x → x = xStar s)
    {s : E} (hs : s ∈ finite_domain (f⋆)) :
    HasGradientWithinAt (extendedRealRealPart (f⋆)) (xStar s) (finite_domain (f⋆)) s := by
  -- Specialize the single-slope theorem at the chosen maximizer branch `xStar s`.
  exact
    fenchelConjugate_hasGradientWithinAt_of_fenchelSupport_isMaxOn
      hf_closedConvex hself hinterior_nonempty hs (hxStar_mem hs) (hxStar_isMaximizer hs)
      (fun {y} hy hymax ↦ hxStar_unique hs hy hymax)

/-- If a closed convex primal function is self-concordant on its nonempty interior
and `xStar` gives the unique interior Fenchel-support maximizer at every finite dual slope,
then the dual real part has ambient gradient `xStar s` at each such slope `s`. -/
theorem fenchelConjugate_hasGradientAt
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_isMaximizer :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) (xStar s))
    (hxStar_unique :
      ∀ ⦃s x : E⦄, s ∈ finite_domain (f⋆) → x ∈ dom f →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x → x = xStar s)
    {s : E} (hs : s ∈ finite_domain (f⋆)) :
    HasGradientAt (extendedRealRealPart (f⋆)) (xStar s) s := by
  -- Specialize the single-slope whole-space gradient theorem at the chosen maximizing branch.
  exact
    fenchelConjugate_hasGradientAt_of_fenchelSupport_isMaxOn
      (f := f) hf_closedConvex hself hinterior_nonempty hs (hxStar_mem hs)
      (hxStar_isMaximizer hs) (fun {y} hy hymax ↦ hxStar_unique hs hy hymax)

/-- For a closed convex primal function self-concordant on its nonempty interior,
the ambient gradient of the dual real part at a finite dual slope `s` equals `xStar s`
when `xStar` selects the unique interior Fenchel-support maximizer at each such slope. -/
theorem fenchelConjugate_gradient_eq
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_isMaximizer :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) (xStar s))
    (hxStar_unique :
      ∀ ⦃s x : E⦄, s ∈ finite_domain (f⋆) → x ∈ dom f →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x → x = xStar s)
    {s : E} (hs : s ∈ finite_domain (f⋆)) :
    ∇ (extendedRealRealPart (f⋆)) s = xStar s := by
  exact (fenchelConjugate_hasGradientAt hf_closedConvex hself hinterior_nonempty
    hxStar_mem hxStar_isMaximizer hxStar_unique hs).gradient

section HessianTransfer

variable (f xStar)

/-- For a closed convex primal function self-concordant on its nonempty interior,
if `xStar` selects the unique interior support maximizer at each finite dual slope, the
Hessian of the Fenchel dual real part at `s` is the inverse primal Hessian at `xStar s`. -/
theorem fenchelConjugate_hessian_eq_inverse
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_isMaximizer :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) (xStar s))
    (hxStar_unique :
      ∀ ⦃s x : E⦄, s ∈ finite_domain (f⋆) → x ∈ dom f →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x → x = xStar s)
    {s : E} (hs : s ∈ finite_domain (f⋆)) :
    hessian (extendedRealRealPart (f⋆)) s =
      (hessian (withTopRealPart f) (xStar s)).inverse := by
  have hf_contDiff : ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)) := by
    -- Self-concordance supplies the `C²` regularity needed for the inverse-function theorem.
    rcases hself with ⟨Mf, hMf⟩
    exact hMf.contDiffOn.of_le (by norm_num)
  let G : E → E := ∇ (withTopRealPart f)
  let x : E := xStar s
  let H : E →L[ℝ] E := hessian (withTopRealPart f) x
  have hx_grad : G x = s := by
    -- The chosen branch point satisfies the source first-order optimality equation.
    simpa [G, x] using
      gradient_eq_of_fenchelSupport_isMaxOn_interior (f := f) hf_contDiff (hxStar_mem hs)
        (hxStar_isMaximizer hs)
  have hinv : H.IsInvertible := by
    simpa [H, x] using
      fenchelConjugate_primalHessian_isInvertible_of_fenchelSupport_isMaxOn (f := f) hf_closedConvex hself
        hinterior_nonempty hs (hxStar_mem hs) (hxStar_isMaximizer hs)
        (fun {y} hy hymax ↦ hxStar_unique hs hy hymax)
  obtain ⟨e, he⟩ := hinv
  have hf_at : ContDiffAt ℝ 2 (withTopRealPart f) x :=
    hf_contDiff.contDiffAt (isOpen_interior.mem_nhds (hxStar_mem hs))
  have hgrad_C1 : ContDiffAt ℝ 1 G x := by
    apply ContDiffAt.gradient_succ (n := 1)
    rwa [show ((1 : ℕ∞) : WithTop ℕ∞) + 1 = 2 by decide]
  have hgrad_fderiv : HasFDerivAt G H x := by
    simpa only [G, H, hessian_def] using hf_at.differentiableAt_gradient_of_two.hasFDerivAt
  have hgrad_fderiv_e : HasFDerivAt G (e : E →L[ℝ] E) x := by
    -- The chosen continuous linear equivalence is exactly the invertible primal Hessian.
    rw [he]
    exact hgrad_fderiv
  have hstrict : HasStrictFDerivAt G (e : E →L[ℝ] E) x := by
    -- Upgrade the `C¹` derivative at the branch point to the strict derivative used by the
    -- inverse-function theorem.
    exact hgrad_C1.hasStrictFDerivAt' hgrad_fderiv_e one_ne_zero
  have he_inverse : (e.symm : E →L[ℝ] E) = H.inverse := by
    -- Rewrite the inverse derivative using the project's totalized inverse operator.
    calc
      (e.symm : E →L[ℝ] E) = (e : E →L[ℝ] E).inverse := by
        symm
        exact ContinuousLinearMap.inverse_equiv e
      _ = H.inverse := congrArg (fun L : E →L[ℝ] E ↦ L.inverse) he
  have hleft :
      ∀ᶠ y in nhds x, ∇ (extendedRealRealPart (f⋆)) (G y) = y := by
    have hmemInterior : ∀ᶠ y in nhds x, y ∈ interior (dom f) := by
      -- The inverse-function theorem only needs a neighborhood where the primal points stay
      -- in the interior domain.
      exact IsOpen.mem_nhds isOpen_interior (hxStar_mem hs)
    filter_upwards [hmemInterior] with y hy
    let t : E := G y
    have hy_isMaximizer :
        IsMaxOn (fun z : E ↦ inner ℝ t z - withTopRealPart f z) (dom f) y := by
      -- Any interior point is the support maximizer at its own primal gradient.
      simpa [G, t] using
        fenchelSupport_isMaxOn_of_gradient_eq_interior (f := f) hf_closedConvex hf_contDiff hy
          (show ∇ (withTopRealPart f) y = t by rfl)
    have ht : t ∈ finite_domain (f⋆) :=
      mem_finite_domain_fenchelDual_of_isMaxOn (f := f) (s := t) (x := y) (interior_subset hy)
        hy_isMaximizer
    have hdual_grad :
        HasGradientAt (extendedRealRealPart (f⋆)) (xStar t) t :=
      fenchelConjugate_hasGradientAt (f := f) (xStar := xStar) hf_closedConvex hself
        hinterior_nonempty hxStar_mem hxStar_isMaximizer hxStar_unique ht
    have hy_eq : y = xStar t := hxStar_unique ht (interior_subset hy) hy_isMaximizer
    -- Uniqueness of the Fenchel-support maximizer identifies the dual gradient with the primal
    -- point near `xStar s`.
    simpa [G, t] using hdual_grad.gradient.trans hy_eq.symm
  have hdual_strict :
      HasStrictFDerivAt (∇ (extendedRealRealPart (f⋆))) H.inverse s := by
    -- The dual gradient is the local left inverse of the primal gradient near the branch point.
    rw [← hx_grad, ← he_inverse]
    exact hstrict.to_local_left_inverse hleft
  -- Read the Hessian as the derivative of the dual gradient.
  simpa only [hessian_def, H, x] using hdual_strict.hasFDerivAt.fderiv

/-- Under global unique interior support attainment for a closed convex primal
function self-concordant on its nonempty interior, an interior point `x` with primal
gradient `s` has inverse primal Hessian equal to the dual Hessian at the finite slope `s`. -/
theorem fenchelConjugate_hessian_eq_inverse_of_eq_gradient {s x : E}
    (hf_closedConvex : ClosedConvexFunction f)
    (hself : IsSelfConcordantOn (interior (dom f)) (withTopRealPart f))
    (hinterior_nonempty : (interior (dom f)).Nonempty)
    (hxStar_mem : ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) → xStar s ∈ interior (dom f))
    (hxStar_isMaximizer :
      ∀ ⦃s : E⦄, s ∈ finite_domain (f⋆) →
        IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) (xStar s))
    (hxStar_unique :
      ∀ ⦃s y : E⦄, s ∈ finite_domain (f⋆) → y ∈ dom f →
        IsMaxOn (fun z : E ↦ inner ℝ s z - withTopRealPart f z) (dom f) y → y = xStar s)
    (hs : s ∈ finite_domain (f⋆))
    (hx : x ∈ interior (dom f))
    (hs_eq_gradient : s = ∇ (withTopRealPart f) x) :
    hessian (extendedRealRealPart (f⋆)) s =
      (hessian (withTopRealPart f) x).inverse := by
  have hf_contDiff : ContDiffOn ℝ 2 (withTopRealPart f) (interior (dom f)) := by
    -- Restrict self-concordance to the `C²` regularity needed for the first-order maximizer
    -- bridge.
    rcases hself with ⟨Mf, hMf⟩
    exact hMf.contDiffOn.of_le (by norm_num)
  have hx_isMaximizer :
      IsMaxOn (fun y : E ↦ inner ℝ s y - withTopRealPart f y) (dom f) x :=
    fenchelSupport_isMaxOn_of_gradient_eq_interior hf_closedConvex hf_contDiff hx
      hs_eq_gradient.symm
  have hx_mem : x ∈ dom f := interior_subset hx
  have hx_eq_xStar : x = xStar s := hxStar_unique hs hx_mem hx_isMaximizer
  -- Reuse the single-slope inverse-Hessian theorem after identifying `x` with the chosen branch.
  have hcore :
      hessian (extendedRealRealPart (f⋆)) s =
        (hessian (withTopRealPart f) x).inverse := by
    simpa [hx_eq_xStar] using
      (fenchelConjugate_hessian_eq_inverse
        (f := f) (xStar := xStar) hf_closedConvex hself hinterior_nonempty hxStar_mem
        hxStar_isMaximizer hxStar_unique hs)
  exact hcore

end HessianTransfer

end SupportDuality

end ConvexAnalysis
