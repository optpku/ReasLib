/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Complex.VerticalStrip
import ReasLib.Analysis.Complex.RectangularContour.Shift
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Asymptotics

/-!
# Uniform decay on vertical strips

Control at both ends of the strip suffices to discard the horizontal
edges. Integrability on any vertical line follows from the same estimate
when the comparison function is integrable.
-/

open Complex Asymptotics Filter Set MeasureTheory Topology

namespace Asymptotics.IsBigO

variable {a b r : ℝ} {S : Set ℝ} {f : ℂ → ℂ} {g : ℝ → ℝ}

/-- A single uniform estimate removes both horizontal edges. -/
theorem hIntegral (h : f =O[atImInfty (Icc a b)] fun s ↦ g s.im) (hab : a ≤ b) :
    HIntegral f a b =O[cocompact ℝ] g := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp h
  refine IsBigO.of_bound (C * |b-a|) ?_
  filter_upwards [eventually_atImInfty.mp hC] with y hy
  rw [mul_right_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
    simpa using hy x (by simpa [uIcc_of_le hab] using uIoc_subset_uIcc hx)

theorem integrable_vertical (h : f =O[atImInfty S] fun s ↦ g s.im)
    (ha : a ∈ S) (hc : Continuous (fun t : ℝ ↦ f (a + t * I))) (hg : Integrable g) :
    Integrable (fun t : ℝ ↦ f (a + t * I)) := by
  refine hc.locallyIntegrable.integrable_of_isBigO_cocompact ?_ (hg.integrableAtFilter _)
  simpa [Function.comp_def] using h.comp_tendsto (tendsto_vertical_atImInfty ha)

theorem tendsto_hIntegral_of_rpow
    (h : f =O[atImInfty (Icc a b)] fun s ↦ (1 + ‖s.im‖) ^ r)
    (hab : a ≤ b) (hr : r < 0) :
    Tendsto (HIntegral f a b) (cocompact ℝ) (𝓝 0) := by
  refine (h.hIntegral (g := fun t ↦ (1 + ‖t‖) ^ r) hab).trans_tendsto ?_
  simpa [Function.comp_def] using (tendsto_rpow_neg_atTop (neg_pos.mpr hr)).comp
    (tendsto_atTop_add_const_left (cocompact ℝ) 1 tendsto_norm_cocompact_atTop)

theorem integrable_vertical_of_rpow
    (h : f =O[atImInfty S] fun s ↦ (1 + ‖s.im‖) ^ r)
    (ha : a ∈ S) (hc : Continuous (fun t : ℝ ↦ f (a + t * I))) (hr : r < -1) :
    Integrable (fun t : ℝ ↦ f (a + t * I)) := by
  apply h.integrable_vertical (g := fun t ↦ (1 + ‖t‖) ^ r) ha hc
  simpa using (integrable_one_add_norm (E := ℝ) (μ := volume) (r := -r) (by simp; linarith))

end Asymptotics.IsBigO
