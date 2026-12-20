/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ERealDifferentiability
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic

/-!
# Fréchet derivatives and finite extended-real remainders

At an interior point of the finite domain of an extended-real-valued
function, a continuous linear map is the Fréchet derivative of its real
representative exactly when the first-order remainder divided by the
distance to the base point tends to zero on the punctured neighborhood.
The remainder takes the extended-real difference before converting it
to a real number.
-/

public section

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the interior of the finite domain, an extended-real first-order remainder
along punctured neighborhoods characterizes the Fréchet derivative of the real representative. -/
theorem hasFDerivAt_toReal_iff_tendsto_ereal_remainder
    {f : E → EReal} {x : E} (hx : x ∈ interior (finite_domain f)) (L : E →L[ℝ] ℝ) :
    HasFDerivAt (fun y => (f y).toReal) L x ↔
      Tendsto (fun y => ((f y - f x).toReal - L (y - x)) / ‖y - x‖) (𝓝[≠] x) (𝓝 0) := by
  let q (y : E) := ((f y).toReal - (f x).toReal - L (y - x)) / ‖y - x‖
  have hnorm : (fun y => ‖y - x‖⁻¹ * ‖(f y).toReal - (f x).toReal - L (y - x)‖) =
      fun y => ‖q y‖ := by
    funext y
    simp [q, Real.norm_eq_abs, div_eq_inv_mul]
  have hq : Tendsto q (𝓝 x) (𝓝 0) ↔ Tendsto q (𝓝[≠] x) (𝓝 0) := by
    constructor
    · intro h
      exact h.mono_left nhdsWithin_le_nhds
    · intro h
      rw [← nhdsNE_sup_pure x, tendsto_sup]
      exact ⟨h, by simpa only [q, sub_self, map_zero, norm_zero, div_zero] using
        (tendsto_pure_pure q x).mono_right (pure_le_nhds (q x))⟩
  have hlocal : ∀ᶠ y in 𝓝[≠] x, y ∈ finite_domain f :=
    nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hx)
  have hfinite := mem_finite_domain_iff.mp (interior_subset hx)
  have heq : q =ᶠ[𝓝[≠] x] fun y => ((f y - f x).toReal - L (y - x)) / ‖y - x‖ := by
    filter_upwards [hlocal] with y hy
    have hy' := mem_finite_domain_iff.mp hy
    simp only [q, EReal.toReal_sub hy'.1 hy'.2 hfinite.1 hfinite.2]
  rw [hasFDerivAt_iff_tendsto, hnorm, ← tendsto_zero_iff_norm_tendsto_zero, hq]
  exact tendsto_congr' heq

end
