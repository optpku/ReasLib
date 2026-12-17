/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.PolarSet.LogDerivatives
public import ReasLib.Analysis.Convex.PolarSet.LogEstimates
public import ReasLib.Analysis.Convex.PolarSet.LogBarrier
public import ReasLib.Analysis.Convex.SelfConcordance
public import ReasLib.Analysis.Convex.Hessian.Operator
public import ReasLib.Analysis.Calculus.Gradient.DirectionalSlice
import Mathlib.Tactic.NormNum

/-!
# An explicit universal barrier

The logarithm of polar volume, scaled by an absolute constant, satisfies the
standard third derivative inequality and a barrier bound linear in dimension.
The geometric assumptions are local to the polars of the interior points.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology ReasLib ConvexAnalysis
open scoped RealInnerProductSpace Gradient NNReal

namespace PolarVolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Q : Set E}

/-- A universal choice of scale and parameter for every convex domain with
full-dimensional compact interior polars in positive dimension. -/
theorem universalBarrier (hd : 0 < Module.finrank ℝ E) (hc : Convex ℝ Q)
    (hpol : ∀ x ∈ interior Q, IsCompact (polarSetAt Q x) ∧
      (interior (polarSetAt Q x)).Nonempty) :
    IsSelfConcordantBarrierOnWith (interior Q)
      ((2 * 100000^2 : ℝ≥0) * Module.finrank ℝ E)
      (universalBarrierAmbient (100000^2) Q) := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let F := universalBarrierAmbient (100000^2) Q
  have hp (x) (hx : x ∈ interior Q) : 0 < volume.real (polarSetAt Q x) :=
    ENNReal.toReal_pos
      (Measure.measure_pos_of_nonempty_interior volume (hpol x hx).2).ne'
      (hpol x hx).1.measure_lt_top.ne
  have eq (x) (hx : x ∈ interior Q) : F x =
      100000^2 * Real.log (volume.real (polarSetAt Q x)) :=
    universalBarrierAmbient_eq_log_volume hx
  have hf (x) (hx : x ∈ interior Q) : ContDiffAt ℝ 3 F x := by
    have h := (contDiffAt_volume hx (hpol x hx).1).log (hp x hx).ne'
    apply ((contDiffAt_const (c := (100000:ℝ)^2)).mul h).congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy using eq y hy
  have ha (x) (hx : x ∈ interior Q) (u : E) :
      0 ≤ ⟪u,hessian F x u⟫ ∧
      |thirdDirectionalFDeriv F x u| ≤ 2 * (hessianLocalNorm F x u)^3 ∧
      2 * ⟪∇ F x,u⟫ - ⟪u,hessian F x u⟫ ≤ (2 * 100000^2) * (Module.finrank ℝ E : ℝ) := by
    have hs : directionalSlice F x u =ᶠ[𝓝 0] fun t =>
        100000^2 * Real.log (volume.real (polarSetAt Q (x + t • u))) := by
      have he : ∀ᶠ t : ℝ in 𝓝 0, x + t • u ∈ interior Q :=
        (show ContinuousAt (fun t : ℝ => x + t • u) 0 by fun_prop)
          (isOpen_interior.mem_nhds (by simpa using hx))
      exact he.mono fun t ht => eq _ ht
    obtain ⟨m,s,w,hs',hw,d1,d2,d3⟩ := log_volume_derivatives hx (hpol x hx).1
      (convex_polarSet _) (hp x hx) u _ hs
    obtain ⟨e1,e2,e3⟩ := directionalSliceDerivativesAtZero_eq_ambientOwners (u := u) (hf x hx)
    rw [thirdDirectionalDerivative_eq_iteratedFDeriv (hf x hx)] at e3
    change _ = thirdDirectionalFDeriv F x u at e3
    rw [hessianLocalNorm_def, ← e1, ← e2, ← e3, d1, d2, d3]
    exact scaled_estimates (d := (Module.finrank ℝ E : ℝ)) (m := m)
      (by exact_mod_cast hd) hs' hw
  have hf3 : ContDiffOn ℝ 3 F (interior Q) := fun x hx => (hf x hx).contDiffWithinAt
  have hv : ConvexOn ℝ (interior Q) F := by
    refine (convexOn_iff_hessian_quadratic_form_nonneg isOpen_interior hc.interior
      (hf3.of_le (by norm_num))).mpr ?_
    intro x hx u
    rw [real_inner_comm]
    exact (ha x hx u).1
  refine ⟨⟨isOpen_interior, hf3, hv, ?_⟩, ?_⟩
  · intro x hx u
    simpa only [NNReal.coe_one, mul_one] using (ha x hx u).2.1
  · intro x hx u
    simpa using (ha x hx u).2.2

end PolarVolume
