/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian.Curvature
public import ReasLib.Analysis.Calculus.IteratedDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# Hessian quadratic form of a quartic at zero

For a continuous real linear functional `l` on a real Hilbert space, the
Hessian quadratic form of `x ↦ (l x)⁴` vanishes at the origin in every
direction. Restricting to the line `t ↦ t • d` reduces the computation to
the second derivative of `t⁴ * (l d)⁴` at zero.
-/

@[expose] public section

namespace ReasLib

/-- The Hessian of the fourth power of a real linear functional has zero
quadratic form at the origin in every direction. Along the ray through d,
the function reduces to the scalar quartic t⁴ times a fixed coefficient. -/
theorem hessianQuadraticAt_pow_four_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (l : E →L[ℝ] ℝ) (d : E) :
    hessianQuadraticAt (fun x => l x ^ 4) 0 d = 0 := by
  let f : E → ℝ := fun x => l x ^ 4
  have hc : ContDiffAt ℝ 2 f ((0 : E) + (0 : ℝ) • d) := by
    exact l.contDiff.contDiffAt.pow 4
  have hd : (fun _ : Fin 2 => d) = ![d, d] := by
    funext i
    fin_cases i <;> rfl
  have hline := iteratedDeriv_comp_add_smul (n := 2) (x := (0 : E)) (t := (0 : ℝ)) (h := d) hc
  have hz : iteratedDeriv 2 (fun t : ℝ => t ^ 4 * (l d) ^ 4) 0 = 0 := by
    rw [iteratedDeriv_mul_const_field]
    norm_num [iteratedDeriv_pow]
  have hdiag : (iteratedFDeriv ℝ 2 f 0) ![d, d] = 0 := by
    simpa [f, mul_pow, hd] using (hline.symm.trans (by simpa [f, mul_pow] using hz))
  rw [hessianQuadraticAt, hessianAt_eq_hessian, real_inner_comm, hessian_apply_inner]
  exact hdiag

end ReasLib
