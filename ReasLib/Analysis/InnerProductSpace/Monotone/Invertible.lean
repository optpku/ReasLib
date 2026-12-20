/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import ReasLib.Analysis.InnerProductSpace.Monotone

/-!
# Invertibility of strongly monotone self-adjoint operators

Strong monotonicity of a bounded real linear operator makes its associated
bilinear form coercive with the same modulus. On a real Hilbert space, if the
operator is also self-adjoint, the Lax–Milgram equivalence realizes it as a
continuous linear equivalence. Applying the operator and its inverse to
opposite arguments of the inner product preserves the pairing.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 20.
-/

public section

open scoped InnerProductSpace

universe u

noncomputable section

namespace ContinuousLinearMap

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The sesquilinear form of a strongly monotone real operator is coercive with the same modulus. -/
theorem isCoercive_toSesqForm_of_isStronglyMonotone
    (U : H →L[ℝ] H) {α : ℝ}
    (hU_strong : U.toLinearMap.IsStronglyMonotone α) :
    IsCoercive (ContinuousLinearMap.toSesqForm U) := by
  refine ⟨α, hU_strong.pos, ?_⟩
  intro x
  change α * ‖x‖ * ‖x‖ ≤ ⟪x, U x⟫_ℝ
  simpa [pow_two, real_inner_comm, mul_assoc] using hU_strong.ineq x

variable [CompleteSpace H]

/-- The Lax–Milgram equivalence of the form of a self-adjoint strongly monotone operator
acts by that operator. -/
theorem toSesqForm_coerciveEquiv_eq
    (U : H →L[ℝ] H) (hU_self : IsSelfAdjoint U) {α : ℝ}
    (hU_strong : U.toLinearMap.IsStronglyMonotone α) :
    (((isCoercive_toSesqForm_of_isStronglyMonotone U hU_strong).continuousLinearEquivOfBilin :
        H ≃L[ℝ] H) : H →L[ℝ] H) = U := by
  ext x
  symm
  exact IsCoercive.unique_continuousLinearEquivOfBilin
    (isCoercive_toSesqForm_of_isStronglyMonotone U hU_strong)
    (fun y ↦ by
      calc
        ⟪U x, y⟫_ℝ = ⟪x, U y⟫_ℝ := by
          simpa using hU_self.isSymmetric x y
        _ = ((ContinuousLinearMap.toSesqForm U) x) y := by
          rfl)

/-- A self-adjoint strongly monotone continuous linear operator on a real Hilbert space is invertible. -/
theorem isInvertible_of_selfAdjoint_stronglyMonotone
    (U : H →L[ℝ] H) (hU_self : IsSelfAdjoint U) {α : ℝ}
    (hU_strong : U.toLinearMap.IsStronglyMonotone α) :
    U.IsInvertible := by
  refine ⟨(isCoercive_toSesqForm_of_isStronglyMonotone U hU_strong).continuousLinearEquivOfBilin,
    ?_⟩
  simpa using toSesqForm_coerciveEquiv_eq
    U hU_self hU_strong

/-- The continuous linear inverse of a self-adjoint strongly monotone operator is the inverse of
the Lax–Milgram equivalence of its form. -/
theorem inverse_eq_toSesqForm_coerciveEquiv_symm
    (U : H →L[ℝ] H) (hU_self : IsSelfAdjoint U) {α : ℝ}
    (hU_strong : U.toLinearMap.IsStronglyMonotone α) :
    U.inverse =
      ((
        (isCoercive_toSesqForm_of_isStronglyMonotone U hU_strong).continuousLinearEquivOfBilin
      ).symm : H →L[ℝ] H) := by
  let E := (isCoercive_toSesqForm_of_isStronglyMonotone U hU_strong).continuousLinearEquivOfBilin
  have hE : (E : H →L[ℝ] H) = U :=
    toSesqForm_coerciveEquiv_eq U hU_self hU_strong
  calc
    U.inverse = (E : H →L[ℝ] H).inverse := congrArg ContinuousLinearMap.inverse hE.symm
    _ = (E.symm : H →L[ℝ] H) := ContinuousLinearMap.inverse_equiv E

/-- A self-adjoint strongly monotone operator and its inverse cancel on opposite sides of
the real inner product. -/
theorem inner_inverse_map
    (U : H →L[ℝ] H) (hU_self : IsSelfAdjoint U) {α : ℝ}
    (hU_strong : U.toLinearMap.IsStronglyMonotone α) (x y : H) :
    ⟪U.inverse x, U y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have hU_inv : U.IsInvertible := isInvertible_of_selfAdjoint_stronglyMonotone U hU_self hU_strong
  calc
    ⟪U.inverse x, U y⟫_ℝ = ⟪U (U.inverse x), y⟫_ℝ := by
      simpa using (hU_self.isSymmetric (U.inverse x) y).symm
    _ = ⟪x, y⟫_ℝ := by
      simp [ContinuousLinearMap.IsInvertible.self_apply_inverse hU_inv]

/-- For a self-adjoint strongly monotone operator, applying its inverse and the operator to opposite
vector differences preserves their real inner product. -/
theorem inner_inverse_sub_map_sub
    (U : H →L[ℝ] H) (hU_self : IsSelfAdjoint U) {α : ℝ}
    (hU_strong : U.toLinearMap.IsStronglyMonotone α) (x y u v : H) :
    ⟪U.inverse (x - y), U u - U v⟫_ℝ = ⟪x - y, u - v⟫_ℝ := by
  simpa [map_sub] using
    inner_inverse_map
      U hU_self hU_strong (x - y) (u - v)

end ContinuousLinearMap
