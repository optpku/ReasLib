/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import ReasLib.Analysis.Calculus.FDeriv.Quadratic

/-!
# Second-order Fréchet Taylor expansion

For a real-valued function `J` on a real normed space, assume that `D`
is its Fréchet derivative near `x` and that `D` has derivative `B` at
`x`. Subtracting `J x + D x h + (1 / 2) * B h h` from `J (x + h)`
leaves a remainder that is little-o of `‖h‖²` as `h` tends to zero.
The proof uses symmetry of the second derivative and a mean-value
estimate for the remainder.
-/

open Asymptotics
open scoped Topology

/-- If `D` is the derivative of `J` near `x` and has derivative `B` at `x`, then
subtracting the constant, linear, and quadratic Taylor terms from `J (x + h)` leaves
a remainder that is little-o of `‖h‖ ^ 2` at zero. -/
public theorem HasFDerivAt.second_order_taylor_isLittleO
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : E → ℝ} {D : E → E →L[ℝ] ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ} {x : E}
    (hB : HasFDerivAt D B x) (hD : ∀ᶠ y in 𝓝 x, HasFDerivAt J (D y) y) :
    (fun h ↦ J (x + h) - J x - D x h - (1 / 2 : ℝ) * B h h) =o[𝓝 (0 : E)]
      (fun h ↦ ‖h‖ ^ 2) := by
  let r : E → ℝ := fun h ↦ J (x + h) - J x - D x h - (1 / 2 : ℝ) * B h h
  have hsymm : B.toBilinForm.IsSymm :=
    ⟨fun v w ↦ second_derivative_symmetric_of_eventually_of_real hD hB v w⟩
  rcases Metric.mem_nhds_iff.mp hD with ⟨ε, hεpos, hε⟩
  let s : Set E := Metric.ball 0 ε
  have hderiv : ∀ h ∈ s, HasFDerivWithinAt r (D (x + h) - D x - B h) s h := by
    intro h hh
    have hJh : HasFDerivAt J (D (x + h)) (x + h) := by
      apply hε
      simpa [s, Metric.mem_ball, dist_eq_norm] using hh
    have hshift : HasFDerivAt (fun k : E ↦ J (x + k)) (D (x + h)) h :=
      hJh.comp h ((hasFDerivAt_id h).const_add x)
    have hlin : HasFDerivAt (fun k : E ↦ D x k) (D x) h :=
      (D x).hasFDerivAt
    exact (((hshift.sub_const (J x)).sub hlin).sub
      (B.hasFDerivAt_half_self hsymm h)).hasFDerivWithinAt
  have hsmall : (fun h ↦ D (x + h) - D x - B h) =o[𝓝 (0 : E)] (fun h ↦ ‖h‖) := by
    rw [isLittleO_norm_right]
    exact hasFDerivAt_iff_isLittleO_nhds_zero.mp hB
  have hsmallWithin :
      (fun h ↦ D (x + h) - D x - B h) =o[𝓝[s] (0 : E)] (fun h ↦ ‖h - 0‖ ^ 1) := by
    simpa only [sub_zero, pow_one] using hsmall.mono nhdsWithin_le_nhds
  have hsConv : Convex ℝ s := convex_ball (0 : E) ε
  have hr := hsConv.isLittleO_pow_succ (n := 1)
    (Metric.mem_ball_self hεpos) hderiv hsmallWithin
  have hnhds : 𝓝[s] (0 : E) = 𝓝 0 :=
    nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hεpos)
  rw [hnhds] at hr
  have hzero : r 0 = 0 := by simp [r]
  change r =o[𝓝 (0 : E)] (fun h ↦ ‖h‖ ^ 2)
  simpa only [hzero, sub_zero, one_add_one_eq_two] using hr
