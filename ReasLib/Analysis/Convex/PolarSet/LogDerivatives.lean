/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.PolarSet.Derivatives
public import ReasLib.Analysis.Convex.PolarSet.CentralMoments
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Derivatives of the logarithmic polar volume in central moments
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace PolarVolume


private theorem log_derivatives {P g j k f : ℝ → ℝ} {a : ℝ}
    (hP : ∀ᶠ t in 𝓝 (0:ℝ),
      HasDerivAt P (g t) t ∧ HasDerivAt g (j t) t ∧ HasDerivAt j (k t) t)
    (hp : 0 < P 0) (hf : f =ᶠ[𝓝 0] fun t => a * Real.log (P t)) :
    deriv f 0 = a * (g 0 / P 0) ∧
    iteratedDeriv 2 f 0 = a * (j 0 / P 0 - (g 0 / P 0)^2) ∧
    iteratedDeriv 3 f 0 = a * (k 0 / P 0 - 3 * (j 0 / P 0) * (g 0 / P 0) +
      2 * (g 0 / P 0)^3) := by
  let u := fun t => g t / P t
  let v := fun t => j t / P t
  have hn := hP.and (hP.self_of_nhds.1.continuousAt.eventually_ne hp.ne')
  have d1 : deriv f =ᶠ[𝓝 0] fun t => a * u t := by
    refine hf.deriv.trans ?_
    filter_upwards [hn] with t ht using ((ht.1.1.log ht.2).const_mul a).deriv
  have du : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt u (v t - (u t)^2) t := by
    filter_upwards [hn] with t ht
    have he : v t - (u t)^2 = (j t * P t - g t * g t) / P t ^ 2 := by
      unfold u v
      field_simp [ht.2]
    rw [he]
    exact ht.1.2.1.div ht.1.1 ht.2
  have d2 : deriv (deriv f) =ᶠ[𝓝 0] fun t => a * (v t - (u t)^2) := by
    refine d1.deriv.trans ?_
    filter_upwards [du] with t ht using (ht.const_mul a).deriv
  have dv : HasDerivAt v (k 0 / P 0 - v 0 * u 0) 0 := by
    have he : k 0 / P 0 - v 0 * u 0 = (k 0 * P 0 - j 0 * g 0) / P 0 ^ 2 := by
      unfold u v
      field_simp
    rw [he]
    exact hP.self_of_nhds.2.2.div hP.self_of_nhds.1 hp.ne'
  have d3 := ((dv.sub (du.self_of_nhds.pow 2)).const_mul a).congr_of_eventuallyEq d2
  refine ⟨d1.self_of_nhds, ?_, ?_⟩
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    exact d2.self_of_nhds
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero, d3.deriv]
    dsimp [u, v]
    ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Q : Set E} {x : E}

/-- Derivatives along a line through the base point. The signed skew moment
is controlled even for a degenerate projection. -/
theorem log_volume_derivatives (hx : x ∈ interior Q) (hc : IsCompact (polarSetAt Q x))
    (hv : Convex ℝ (polarSetAt Q x)) (hp : 0 < volume.real (polarSetAt Q x))
    (h : E) (a : ℝ) {f : ℝ → ℝ}
    (hf : f =ᶠ[𝓝 0] fun t => a * Real.log (volume.real (polarSetAt Q (x + t • h)))) :
    let N := (Module.finrank ℝ E : ℝ) + 1
    ∃ m s w : ℝ, 0 ≤ s ∧ |w| ≤ 27648 * s^3 ∧
      deriv f 0 = a * (N*m) ∧
      iteratedDeriv 2 f 0 = a * (N*(N+1)*s^2 + N*m^2) ∧
      iteratedDeriv 3 f 0 = a * (N*(N+1)*(N+2)*w + 6*N*(N+1)*m*s^2 + 2*N*m^3) := by
  obtain ⟨g,j,k,hd,h1,h2,h3⟩ := volume_derivatives hx hc h
  have hp' : 0 < volume.real (polarSetAt Q (x + (0:ℝ) • h)) := by simpa using hp
  obtain ⟨d1,d2,d3⟩ := log_derivatives hd hp' hf
  obtain ⟨m,s,w,hs,hw,e1,e2,e3⟩ := central_moments hc hv hp h
  refine ⟨m,s,w,hs,hw,?_,?_,?_⟩
  · rw [d1, h1, e1, zero_smul, add_zero]
    field_simp
  · rw [d2, h2, h1, e2, e1, zero_smul, add_zero]
    field_simp
    ring
  · rw [d3, h3, h2, h1, e3, e2, e1, zero_smul, add_zero]
    field_simp
    ring

end PolarVolume
