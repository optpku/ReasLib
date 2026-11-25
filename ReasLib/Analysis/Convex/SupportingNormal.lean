module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap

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
    simpa only [ContinuousLinearMap.neg_apply, innerSL_apply_apply,
      ContinuousLinearMap.zero_apply, real_inner_self_eq_norm_sq, neg_eq_zero] using hq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

end ConsensusADMM.SmoothRealization
