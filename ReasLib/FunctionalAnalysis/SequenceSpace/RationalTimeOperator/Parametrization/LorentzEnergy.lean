/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.Analysis.Normed.LorentzCone.HilbertProd2
public import ReasLib.FunctionalAnalysis.SequenceSpace.C0.DualPairing
public import ReasLib.FunctionalAnalysis.SequenceSpace.RationalTimeOperator.Gram
public import ReasLib.FunctionalAnalysis.SequenceSpace.RationalTimeOperator.Parametrization.LorentzCoordinates
import Mathlib.Tactic.Linarith

/-!
# Parametrized Lorentz energy

This module evaluates the quadratic pairing in rational-time parameters and
in the intrinsic Lorentz coordinates of the parametrized subspace.
-/

public section

namespace Lorentz

/-- The quadratic pairing of a parametrized point is its representative-level
operator expression. -/
theorem quadraticPairing_parametrization (d : C0Seq) (a : L1Seq) (t : ℝ) :
    C0Seq.quadraticPairing (parametrization d (a, t)) =
      -(‖L1Seq.intervalCoordinateOperator a‖ ^ 2) + t * C0Seq.pairingL d a := by
  -- Expand the parametrization and distribute the dual pairing over its three terms.
  rw [parametrization_apply, C0Seq.quadraticPairing_apply]
  simp only [map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply, smul_eq_mul]
  -- Replace the positive-operator quadratic form by the squared interval norm.
  rw [L1Seq.positiveOperator_quadratic_eq_norm_sq]

/-- On a subspace parametrized by a nonzero vector, the quadratic pairing is
the Lorentz energy of the intrinsic coordinates. -/
theorem quadraticPairing_eq_energy (d : C0Seq) (hd : d ≠ 0)
    (z : parametrizedSubspace d) :
    C0Seq.quadraticPairing z =
      energy (positiveCoordinate d hd z, negativeCoordinate d hd z) := by
  -- Choose representative parameters for the point in the parametrized subspace.
  have hzmem := (mem_parametrizedSubspace d z.1).mp z.property
  rcases hzmem with ⟨a, t, hu⟩
  have hz : z = parametrizedPoint d a t := by
    apply Subtype.ext
    rw [parametrizedPoint_apply, parametrization_apply]
    exact hu
  subst z
  -- Rewrite all three quantities on the canonical representative and complete the square.
  rw [parametrizedPoint_apply, quadraticPairing_parametrization]
  rw [positiveCoordinate_apply, negativeCoordinate_apply]
  exact neg_norm_sq_add_mul_eq_energy (L1Seq.intervalCoordinateOperator a)
    (C0Seq.pairingL d a) t

/-- On a subspace parametrized by a nonzero vector, the quadratic pairing is
the square of the positive coordinate minus the squared norm of the negative
coordinate. -/
theorem quadraticIdentity (d : C0Seq) (hd : d ≠ 0) (z : parametrizedSubspace d) :
    C0Seq.quadraticPairing z =
      positiveCoordinate d hd z ^ 2 - ‖negativeCoordinate d hd z‖ ^ 2 := by
  -- Pass through Lorentz energy, whose definition is the required difference of squares.
  rw [quadraticPairing_eq_energy]
  rfl

/-- The quadratic pairing of the difference of two parametrized points with
the same positive coordinate is the negative squared distance between their
negative coordinates. -/
theorem quadraticPairing_sub_eq_neg_norm_sq_of_same_positive (d : C0Seq) (hd : d ≠ 0)
    (w mP : parametrizedSubspace d)
    (hP : positiveCoordinate d hd w = positiveCoordinate d hd mP) :
    C0Seq.quadraticPairing (w - mP) =
      -(‖negativeCoordinate d hd w - negativeCoordinate d hd mP‖ ^ 2) := by
  -- Identify subspace subtraction with subtraction in the ambient product.
  have hco : ((w - mP : parametrizedSubspace d) : C0Seq × L1Seq) =
      (w : C0Seq × L1Seq) - (mP : C0Seq × L1Seq) :=
    Submodule.coe_sub (parametrizedSubspace d) w mP
  rw [← hco, quadraticIdentity d hd]
  -- Linearity cancels the positive term and gives the negative-coordinate difference.
  simp only [map_sub, hP, sub_self, zero_pow (by decide : 2 ≠ 0), zero_sub]

/-- If two parametrized points have the same positive coordinate and the
quadratic pairing of their difference is nonnegative, then their negative
coordinates coincide. -/
theorem negativeCoordinate_eq_of_same_positive_of_nonneg (d : C0Seq) (hd : d ≠ 0)
    (w mP : parametrizedSubspace d)
    (hP : positiveCoordinate d hd w = positiveCoordinate d hd mP)
    (h_nonneg : 0 ≤ C0Seq.quadraticPairing (w - mP)) :
    negativeCoordinate d hd w = negativeCoordinate d hd mP := by
  -- The exact formula and nonnegativity force the squared norm to vanish.
  rw [quadraticPairing_sub_eq_neg_norm_sq_of_same_positive d hd w mP hP] at h_nonneg
  have hsq : ‖negativeCoordinate d hd w - negativeCoordinate d hd mP‖ ^ 2 = 0 :=
    le_antisymm (neg_nonneg.mp h_nonneg) (sq_nonneg _)
  -- A zero norm separates points, yielding equality of the two coordinates.
  have hnorm : ‖negativeCoordinate d hd w - negativeCoordinate d hd mP‖ = 0 := by
    nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end Lorentz
