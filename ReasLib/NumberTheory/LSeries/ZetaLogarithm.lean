/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Complex.LocalDegree
import ReasLib.NumberTheory.LSeries.ZetaOrder
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Logarithms, roots and local degrees for the riemannZeta₁ zeta function

The pole is removed at 1. That point then supplies a nonzero value,
a normalization for the logarithm and a basepoint for the primitive.
The criteria in this file use no proof of the Riemann hypothesis.
-/

noncomputable section

open Complex Set Filter Topology

namespace riemannZeta

/-- The primitive vanishing at 1 of the entire function (s − 1) ζ(s). -/
def regularizedPrimitive : ℂ → ℂ :=
  (differentiable_riemannZeta₁.isExactOn_univ.with_val_at 1 0).choose

@[simp] theorem regularizedPrimitive_one : regularizedPrimitive 1 = 0 :=
  (differentiable_riemannZeta₁.isExactOn_univ.with_val_at 1 0).choose_spec.1

theorem hasDerivAt_regularizedPrimitive (z : ℂ) :
    HasDerivAt regularizedPrimitive (riemannZeta₁ z) z :=
  (differentiable_riemannZeta₁.isExactOn_univ.with_val_at 1 0).choose_spec.2 z (mem_univ z)

@[simp] theorem deriv_regularizedPrimitive : deriv regularizedPrimitive = riemannZeta₁ :=
  funext fun z ↦ (hasDerivAt_regularizedPrimitive z).deriv

theorem differentiable_regularizedPrimitive : Differentiable ℂ regularizedPrimitive :=
  fun z ↦ (hasDerivAt_regularizedPrimitive z).differentiableAt

/-- At a zero of ζ of multiplicity m the primitive has local degree m+1.
The formula also covers regular points and the removed pole. -/
theorem exists_power_chart_regularizedPrimitive (s : ℂ) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, s ∈ e.source ∧ e s = 0 ∧
      AnalyticAt ℂ e s ∧ deriv e s ≠ 0 ∧ ∀ z ∈ e.source,
        regularizedPrimitive z = regularizedPrimitive s + e z ^ ((order s).toNat + 1) := by
  apply exists_power_chart_of_deriv_order (differentiable_regularizedPrimitive.analyticAt s)
  rw [deriv_regularizedPrimitive, analyticOrderAt_regularized]

theorem regularizedPrimitive_locally_injective_iff (s : ℂ) :
    (∃ U ∈ 𝓝 s, InjOn regularizedPrimitive U) ↔ riemannZeta s ≠ 0 := by
  rw [(differentiable_regularizedPrimitive.analyticAt s).exists_injOn_iff_deriv_ne_zero,
    deriv_regularizedPrimitive, ne_eq, riemannZeta₁_eq_zero_iff]

end riemannZeta

open riemannZeta

/-- Geometric formulation in terms of the local injectivity of an entire
map. No global injectivity is required. -/
theorem riemannHypothesis_iff_regularizedPrimitive_locally_injective :
    RiemannHypothesis ↔ ∀ s : ℂ, 1/2 < s.re → ∃ U ∈ 𝓝 s, InjOn regularizedPrimitive U := by
  simp only [riemannHypothesis_iff_nonvanishing, regularizedPrimitive_locally_injective_iff]

private theorem rightHalfPlane_connected :
    SimplyConnectedSpace {s : ℂ | 1/2 < s.re} := by
  let _ := (convex_halfSpace_re_gt (1/2)).contractibleSpace ⟨1, by norm_num⟩
  infer_instance

/-- A holomorphic logarithm on the right of the critical line, normalized
at 1. Its derivative is the logarithmic derivative with the pole removed. -/
theorem riemannHypothesis_iff_regularized_log :
    RiemannHypothesis ↔ ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g {s | 1/2 < s.re} ∧ g 1 = 0 ∧
      ∀ s : ℂ, 1/2 < s.re → HasDerivAt g (logDeriv riemannZeta₁ s) s ∧ exp (g s) = riemannZeta₁ s := by
  rw [riemannHypothesis_iff_nonvanishing]
  constructor
  · intro h
    let _ := rightHalfPlane_connected
    have ha : AnalyticOnNhd ℂ riemannZeta₁ {s | 1/2 < s.re} :=
      fun s _ ↦ differentiable_riemannZeta₁.analyticAt s
    simpa only [mem_ofPred_eq, riemannZeta₁_one, div_one] using
      ha.exists_logDeriv_primitive (isOpen_lt continuous_const continuous_re)
        (fun z hz ↦ mt riemannZeta₁_eq_zero_iff.mp (h z hz)) (x := 1) (by norm_num)
  · rintro ⟨g, _, _, hg⟩ s hs
    rw [ne_eq, ← riemannZeta₁_eq_zero_iff, ← (hg s hs).2]
    exact exp_ne_zero _

/-- It suffices that the degrees of analytic roots on the half-plane
are unbounded. A zero of finite order obstructs every larger degree. -/
theorem riemannHypothesis_iff_regularized_roots :
    RiemannHypothesis ↔ ∃ᶠ m : ℕ in atTop, ∃ r : ℂ → ℂ,
      AnalyticOnNhd ℂ r {s | 1/2 < s.re} ∧ ∀ s : ℂ, 1/2 < s.re → r s ^ m = riemannZeta₁ s := by
  have ha : AnalyticOnNhd ℂ riemannZeta₁ {s | 1/2 < s.re} :=
    fun s _ ↦ differentiable_riemannZeta₁.analyticAt s
  have ho : IsOpen {s : ℂ | 1/2 < s.re} := isOpen_lt continuous_const continuous_re
  let _ := rightHalfPlane_connected
  rw [riemannHypothesis_iff_nonvanishing]
  constructor
  · intro h
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact ha.exists_root ho (fun z hz ↦ mt riemannZeta₁_eq_zero_iff.mp (h z hz)) hm.ne'
  · intro h z hz
    rw [ne_eq, ← riemannZeta₁_eq_zero_iff]
    exact ha.nonvanishing_of_frequently_pow ho (convex_halfSpace_re_gt _).isPreconnected
      (x := 1) (by norm_num) (by simp) h z hz
