/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Supporting normals at a stationary origin

If a real function on a real inner product space has zero Fréchet derivative
at the origin, every global affine lower bound touching the function there
has zero slope. Subtracting the supporting linear functional gives a local
minimum at the origin, so its derivative vanishes there as well.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ConsensusADMM.SmoothRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a differentiable stationary origin, the only global supporting normal
is zero, so an optimality multiplier represented by such a normal must vanish. -/
theorem supporting_normal_at_origin_eq_zero {f : E → ℝ} {q : E}
    (hf : HasFDerivAt f (0 : E →L[ℝ] ℝ) 0)
    (hs : ∀ z, f 0 + ⟪q, z⟫ ≤ f z) : q = 0 := by
  have hmin : IsLocalMin (fun z ↦ f z - ⟪q, z⟫) 0 := by
    apply Filter.Eventually.of_forall
    intro z
    simp only [inner_zero_right, sub_zero]
    linarith [hs z]
  have hd : HasFDerivAt (fun z ↦ f z - ⟪q, z⟫)
      (-(innerSL ℝ q)) 0 := by
    convert hf.sub ((innerSL ℝ q).hasFDerivAt) using 1 <;>
      first | rfl | simp only [zero_sub]
  have hzero := hmin.hasFDerivAt_eq_zero hd
  have hq := DFunLike.congr_fun hzero q
  have hnorm : ‖q‖ ^ 2 = 0 := by
    simpa only [neg_apply, innerSL_apply_apply,
      zero_apply, real_inner_self_eq_norm_sq, neg_eq_zero] using hq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

end ConsensusADMM.SmoothRealization
