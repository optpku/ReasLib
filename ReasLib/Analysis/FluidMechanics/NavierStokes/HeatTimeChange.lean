/-
Source: https://github.com/openai/math
-/

/- Adapted from the periodic and tail-space heat proofs in openai/math,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # Differentiating a Gaussian average in heat time -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ReasLib

/-- A curve with scale derivative `s • g s` has derivative `ν • g s` after the
negative-square-root substitution relating Gaussian scale to heat time. -/
theorem hasDerivAt_heatTimeChange {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (h : ∀ s, HasDerivAt f (s • g s) s) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) :
    HasDerivAt (fun r => f (-Real.sqrt (2 * ν * r)))
      (ν • g (-Real.sqrt (2 * ν * t))) t := by
  have hpos : 0 < 2 * ν * t := by positivity
  have hr : Real.sqrt (2 * ν * t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hd : HasDerivAt (fun r : ℝ => -Real.sqrt (2 * ν * r))
      (-(ν / Real.sqrt (2 * ν * t))) t := by
    have hs := ((Real.hasDerivAt_sqrt hpos.ne').comp t
      ((hasDerivAt_id t).const_mul (2 * ν))).neg
    have he : 1 / (2 * Real.sqrt (2 * ν * t)) * (2 * ν * 1) =
        ν / Real.sqrt (2 * ν * t) := by ring
    simp only [he] at hs
    convert hs using 1
    rfl
  have he : -(ν / Real.sqrt (2 * ν * t)) * (-Real.sqrt (2 * ν * t)) = ν := by
    field_simp
  simpa only [Function.comp_def, smul_smul, he] using
    (h (-Real.sqrt (2 * ν * t))).scomp t hd

/-- A continuous curve whose positive-time derivative extends continuously to
zero has the prescribed right derivative at zero. -/
theorem hasDerivWithinAt_zero_of_continuous_derivative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f d : ℝ → E}
    (hf : ContinuousWithinAt f (Ioi 0) 0) (hd : ContinuousWithinAt d (Ioi 0) 0)
    (hpos : ∀ t > 0, HasDerivAt f (d t) t) :
    HasDerivWithinAt f (d 0) (Ici 0) 0 := by
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi (0 : ℝ))
  · exact fun t ht => (hpos t ht).differentiableAt.differentiableWithinAt
  · exact hf
  · exact self_mem_nhdsWithin
  · apply hd.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht using (hpos t ht).deriv.symm

end ReasLib
