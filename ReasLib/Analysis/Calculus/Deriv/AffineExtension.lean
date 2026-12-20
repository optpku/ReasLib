/-
Source: https://github.com/openai/math
-/

/- Adapted from the periodic and tail-space heat extension proofs in openai/math,
revision adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Differentiation of an affine extension from the nonnegative half-line -/

@[expose] public section

open Set Filter
open scoped Topology

namespace ReasLib

/-- A right differentiable curve extends differentiably across zero by following
the affine line with its right derivative on the negative half-line. -/
theorem hasDerivAt_affineExtension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g d : ℝ → E} {x v : E}
    (hleft : ∀ r ≤ 0, f r = x + r • v) (hright : ∀ r ≥ 0, f r = g r)
    (hd : ∀ r ≤ 0, d r = v) (hzero : HasDerivWithinAt g v (Ici 0) 0)
    (hpos : ∀ r > 0, HasDerivAt g (d r) r) (s : ℝ) : HasDerivAt f (d s) s := by
  have hline (r : ℝ) : HasDerivAt (fun u : ℝ => x + u • v) v r := by
    simpa using ((hasDerivAt_id r).smul_const v).const_add x
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [hd s hs.le]
    apply (hline s).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs] with r hr using hleft r hr.le
  · rw [hd 0 le_rfl]
    have hl := (hline 0).hasDerivWithinAt.congr_of_mem
      (s := Iic 0) (fun r hr => hleft r hr) le_rfl
    have hr := hzero.congr_of_mem (fun r hr => hright r hr) le_rfl
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · apply (hpos s hs).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with r hr using hright r hr.le

end ReasLib
