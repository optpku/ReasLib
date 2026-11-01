import FirstOrderMethodsOptimization_Beck_2017.Chap01.Proposition_1_9
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_22
import FirstOrderMethodsOptimization_Beck_2017.Chap05.ConjugateFunctionStrongDual
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_15
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap05.Proposition_5_5
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap05.Theorem_5_26
import Mathlib.Analysis.Convex.Deriv
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

section

variable {n : ℕ} {p : ℝ}

local notation "E" => WithLp (ENNReal.ofReal p) (Fin n → ℝ)

private def source0_pairingStrongDualMap
    (n : ℕ) (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)] :
    WithLp (ENNReal.ofReal p) (Fin n → ℝ) →ₗ[ℝ]
      StrongDual ℝ (WithLp (ENNReal.ofReal q) (Fin n → ℝ)) :=
  let G : Type := WithLp (ENNReal.ofReal q) (Fin n → ℝ)
  let A₀ : WithLp (ENNReal.ofReal p) (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ G :=
    { toFun := fun x ↦ lpPairingDual (ENNReal.ofReal q) (WithLp.ofLp x)
      map_add' := by
        intro x y
        ext z
        simp [lpPairingDual_apply, dotProduct, WithLp.ofLp_add, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro a x
        ext z
        simp [lpPairingDual_apply, dotProduct, WithLp.ofLp_smul, Finset.mul_sum,
          mul_assoc, mul_comm] }
  (LinearMap.toContinuousLinearMap : Module.Dual ℝ G ≃ₗ[ℝ] StrongDual ℝ G).toLinearMap.comp A₀

/- Helper for Proposition 5.15: the canonical pairing map from the `ℓ_p` model to the continuous
dual of the `ℓ_q` model preserves the ambient norm. -/
namespace HalfSquaredLpNorm

/- Canonical Chapter 5 owner theorem: for `1 < p ≤ 2`, the half-squared `ℓ_p` norm on the
canonical `WithLp` model is globally `(p - 1)`-strongly convex. -/
end HalfSquaredLpNorm

-- Proof sketch: use the standard uniform convexity of finite-dimensional `ℓ_p` spaces for
-- `1 < p ≤ 2`, in the form of Clarkson's inequality or the equivalent Hessian lower bound for
-- `x ↦ ‖x‖² / 2`, to verify the defining Jensen inequality for `StrongConvexOn` on `Set.univ`.
/- Proposition 5.15: for `1 < p ≤ 2`, the half-squared `ℓ_p` norm on the canonical `WithLp`
model of `ℝ^n` is globally `(p - 1)`-strongly convex. -/
end
