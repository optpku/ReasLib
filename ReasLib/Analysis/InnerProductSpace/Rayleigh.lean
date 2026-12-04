/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Rayleigh quotients and the self-adjoint operator norm

For a bounded self-adjoint operator on a real Hilbert space, the operator
norm is the supremum of the absolute value of its quadratic form on the
closed unit ball. The proof uses invariance of the Rayleigh quotient under
nonzero rescaling to evaluate it on unit vectors.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 2.
-/

public section

open scoped InnerProduct InnerProductSpace

universe u

namespace IsSelfAdjoint

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The norm of a self-adjoint operator on a real Hilbert space is the supremum of the
absolute value of its quadratic form over the closed unit ball. -/
theorem norm_eq_sSup_abs_inner_closedBall {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) :
    ‖T‖ = sSup ((fun x : H ↦ |⟪T x, x⟫_ℝ|) '' Metric.closedBall (0 : H) 1) := by
  let s : Set ℝ := (fun x : H ↦ |⟪T x, x⟫_ℝ|) '' Metric.closedBall (0 : H) 1
  have hs_bound : ∀ r ∈ s, r ≤ ‖T‖ := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    calc
      |⟪T x, x⟫_ℝ| ≤ ‖T x‖ * ‖x‖ := by
        simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) (T x) x)
      _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := by
        gcongr
        exact T.le_opNorm x
      _ ≤ (‖T‖ * 1) * 1 := by gcongr
      _ = ‖T‖ := by simp
  have hs_bdd : BddAbove s := ⟨‖T‖, hs_bound⟩
  have hzero : 0 ∈ s := ⟨0, by simp, by simp⟩
  change ‖T‖ = sSup s
  refine le_antisymm ?_ (csSup_le ⟨0, hzero⟩ hs_bound)
  rw [T.norm_eq_iSup_rayleighQuotient hT.isSymmetric]
  refine ciSup_le fun x ↦ ?_
  by_cases hx : x = 0
  · simpa [hx] using (le_csSup hs_bdd hzero)
  · let y : H := ‖x‖⁻¹ • x
    have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hy_norm : ‖y‖ = 1 := by
      calc
        ‖y‖ = ‖x‖⁻¹ * ‖x‖ := by simp [y, norm_smul]
        _ = 1 := inv_mul_cancel₀ hx_norm
    have hy_mem : y ∈ Metric.closedBall (0 : H) 1 := by
      simp [Metric.mem_closedBall, dist_eq_norm, hy_norm]
    have hy_rq : T.rayleighQuotient y = ⟪T y, y⟫_ℝ := by
      calc
        T.rayleighQuotient y = T.reApplyInnerSelf y / ‖y‖ ^ 2 := rfl
        _ = T.reApplyInnerSelf y := by simp [hy_norm]
        _ = ⟪T y, y⟫_ℝ := hT.isSymmetric.coe_reApplyInnerSelf_apply y
    have hxy : T.rayleighQuotient y = T.rayleighQuotient x :=
      T.rayleigh_smul x (inv_ne_zero hx_norm)
    rw [← hxy, hy_rq]
    exact le_csSup hs_bdd ⟨y, hy_mem, rfl⟩

end IsSelfAdjoint
