/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import ReasLib.Analysis.Convex.Conjugate.Restricted
public import ReasLib.Analysis.InnerProductSpace.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Gradients of restricted conjugates from optimizers

A continuous choice of maximizers near a dual point gives the gradient of the
real part of the restricted conjugate at that point.
-/

public section

open Filter
open scoped Topology

namespace ConvexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- If `G` is continuous at `y` and `G z ∈ C` attains the restricted conjugate of `φ`
for `z` near `y`, then the real part of the conjugate has gradient `G y` at `y`.
The supremum bounds the affine remainder between zero and an inner-product cross term. -/
theorem hasGradientAt_conjugateFunctionalToReal_of_continuousOptimizer
    (C : Set E) (φ : E → ℝ) (G : E → E) (y : E)
    (hG : ContinuousAt G y)
    (hmem : ∀ᶠ z in 𝓝 y, G z ∈ C)
    (hrepr : ∀ᶠ z in 𝓝 y,
      conjugateFunctional C φ z = ((inner ℝ (G z) z - φ (G z) : ℝ) : EReal)) :
    HasGradientAt (fun z ↦ (conjugateFunctional C φ z).toReal) (G y) y := by
  have hyC := hmem.self_of_nhds
  have hyrepr := hrepr.self_of_nhds
  have hsup (x z : E) (hx : x ∈ C) :
      ((inner ℝ x z - φ x : ℝ) : EReal) ≤ conjugateFunctional C φ z := by
    rw [conjugateFunctional_def]
    exact le_sSup ⟨x, hx, rfl⟩
  rw [hasGradientAt_iff_isLittleO]
  refine (Asymptotics.IsBigO.of_bound' ?_).trans_isLittleO
    (isLittleO_inner_sub_of_continuousAt G y hG)
  filter_upwards [hmem, hrepr] with z hzC hzrepr
  have hlower : inner ℝ (G y) z - φ (G y) ≤ inner ℝ (G z) z - φ (G z) := by
    exact EReal.coe_le_coe_iff.1 ((hsup (G y) z hyC).trans_eq hzrepr)
  have hupper : inner ℝ (G z) y - φ (G z) ≤ inner ℝ (G y) y - φ (G y) := by
    exact EReal.coe_le_coe_iff.1 ((hsup (G z) y hzC).trans_eq hyrepr)
  simp only [hzrepr, hyrepr, EReal.toReal_coe]
  have hnonneg :
      0 ≤ (inner ℝ (G z) z - φ (G z)) - (inner ℝ (G y) y - φ (G y)) -
        inner ℝ (G y) (z - y) := by
    simp only [inner_sub_right]
    linarith
  have hbound :
      (inner ℝ (G z) z - φ (G z)) - (inner ℝ (G y) y - φ (G y)) -
        inner ℝ (G y) (z - y) ≤ inner ℝ (G z - G y) (z - y) := by
    simp only [inner_sub_left, inner_sub_right]
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.norm_eq_abs]
  exact hbound.trans (le_abs_self _)

/-- Suppose `x₀ ∈ C` lies in the source of `F`, and `F` gives the gradient of `φ`
near `x₀`. If the inverse branch `F.symm y` lies in `C` and realizes the restricted
conjugate near `F x₀`, then its real part has gradient `F.symm y` throughout that
neighborhood, after shrinking if needed. The representation by a real coercion
ensures local finiteness for `EReal.toReal`. -/
theorem eventually_hasGradientAt_conjugateFunctionalToReal_of_localOptimizer
    (C : Set E) (φ : E → ℝ) (F : OpenPartialHomeomorph E E) (x₀ : E)
    (_hx₀C : x₀ ∈ C)
    (hx₀ : x₀ ∈ F.source)
    (_hφ : ∀ᶠ x in 𝓝 x₀, HasGradientAt φ (F x) x)
    (hmem : ∀ᶠ y in 𝓝 (F x₀), F.symm y ∈ C)
    (hrepr : ∀ᶠ y in 𝓝 (F x₀),
      conjugateFunctional C φ y =
        ((inner ℝ (F.symm y) y - φ (F.symm y) : ℝ) : EReal)) :
    ∀ᶠ y in 𝓝 (F x₀),
      HasGradientAt (fun z ↦ (conjugateFunctional C φ z).toReal) (F.symm y) y := by
  -- Continuity of the admissible maximizing branch suffices for the supremum sandwich.
  filter_upwards [F.open_target.eventually_mem (F.map_source hx₀),
    hmem.eventually_nhds, hrepr.eventually_nhds] with y hyTarget hymem hyrepr
  exact hasGradientAt_conjugateFunctionalToReal_of_continuousOptimizer C φ F.symm y
    (F.continuousAt_symm hyTarget) hymem hyrepr

end ConvexAnalysis
