/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import ReasLib.Analysis.Seminorm.DualNorm
import ReasLib.Analysis.Normed.Lp.Dual

/-!
# The dual of the coordinate ℓ₁ seminorm

On a finite-dimensional real Euclidean space, the supremum of the inner
product with a fixed vector over the coordinate ℓ₁ unit ball is its
coordinate ℓ∞ norm. Thus the dual seminorm is given by the largest absolute
coordinate, with value zero in dimension zero.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 6.
-/

public section

open InnerProductSpace
open scoped ENNReal SeminormDualNorm

namespace EuclideanSpace

/-- The dual of the coordinate ℓ₁ seminorm on a real Euclidean space is the coordinate
ℓ∞ norm, the largest absolute coordinate. -/
theorem l1Seminorm_dualNorm_eq_lInfNorm {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖[l1Seminorm n,*] = lInfNorm y := by
  have hnorm (x : EuclideanSpace ℝ (Fin n)) :
      l1Seminorm n x = ‖WithLp.toLp (1 : ℝ≥0∞) (WithLp.ofLp x)‖ := by
    rw [l1Seminorm_apply]
    change (∑ i, ‖x i‖) = l1Norm x
    simp [Real.norm_eq_abs]
  have hpair (x : EuclideanSpace ℝ (Fin n)) :
      inner ℝ y x = dotProduct (WithLp.ofLp x) (WithLp.ofLp y) := by
    simpa using EuclideanSpace.inner_eq_star_dotProduct y x
  have himage :
      (fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ y x) '' {x | l1Seminorm n x ≤ 1} =
        (fun x : Fin n → ℝ ↦ dotProduct x (WithLp.ofLp y)) ''
          {x | ‖WithLp.toLp (1 : ℝ≥0∞) x‖ ≤ 1} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨WithLp.ofLp x, by simpa only [Set.mem_ofPred_eq, ← hnorm x] using hx,
        (hpair x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨WithLp.toLp 2 x, ?_, ?_⟩
      · change l1Seminorm n (WithLp.toLp 2 x) ≤ 1
        rw [hnorm]
        exact hx
      · change inner ℝ y (WithLp.toLp 2 x) = dotProduct x (WithLp.ofLp y)
        exact hpair (WithLp.toLp 2 x)
  rw [Seminorm.dualNorm_apply, himage, unit_lp_pairing_sSup_eq_dualNorm,
    dualNorm_eq_toContinuousLinearMap_norm, linftyNorm_eq_toLp, PiLp.norm_toLp]
  exact lpPairingDual_one_operatorNorm_eq_linf (WithLp.toLp (⊤ : ℝ≥0∞) (WithLp.ofLp y))

end EuclideanSpace
