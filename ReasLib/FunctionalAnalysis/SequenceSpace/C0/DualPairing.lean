/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.FunctionalAnalysis.SequenceSpace.C0.Dual
public import ReasLib.FunctionalAnalysis.DualPairing.Monotone

/-!
# Coordinate dual pairing

This module specializes the generic dual-pairing and monotone-polar API to
`C0Seq` and `L1Seq`.
-/

public section

namespace C0Seq

/-- The dual pairing between real `C0Seq` and real `L1Seq` induced by
coordinatewise summation, with separation in the `L1Seq` argument. -/
noncomputable def coordinateDualPairing : DualPairing C0Seq L1Seq :=
  ⟨l1ToDual.toContinuousLinearMap, l1ToDual.injective⟩

/-- The dual map of `coordinateDualPairing` is the coordinatewise `L1Seq` embedding. -/
@[simp]
theorem coordinateDualPairing_toDual :
    coordinateDualPairing.toDual = l1ToDual.toContinuousLinearMap := by
  -- The bundled pairing stores precisely the established coordinate embedding.
  rfl

/-- The strong-dual map of the coordinate pairing between real `C0Seq` and real
`L1Seq` is surjective. -/
theorem coordinateDualPairing_surjective :
    Function.Surjective coordinateDualPairing.toDual := by
  intro φ
  refine ⟨dualCoefficients φ, ?_⟩
  rw [coordinateDualPairing_toDual]
  exact l1ToDual_dualCoefficients φ

/-- The quadratic form on `C0Seq × L1Seq` induced by the coordinate dual pairing. -/
noncomputable def quadraticPairing : QuadraticForm ℝ (C0Seq × L1Seq) :=
  coordinateDualPairing.quadratic

/-- Evaluation of the quadratic pairing is the coordinatewise `C0Seq`–`L1Seq` pairing. -/
@[simp]
theorem quadraticPairing_apply (x : C0Seq) (a : L1Seq) :
    quadraticPairing (x, a) = pairingL x a := by
  -- First expose the generic quadratic evaluation through the bundled dual map.
  rw [quadraticPairing, DualPairing.quadratic_apply]
  -- Replace that dual map by the coordinatewise continuous pairing.
  rw [coordinateDualPairing_toDual, C0Seq.l1ToDual_toContinuousLinearMap]
  -- Its two evaluation rules now identify the result with `pairingL x a`.
  rw [C0Seq.pairingL_flip_apply, C0Seq.pairingL_apply]

/-- The coordinate quadratic form equals the quadratic form of the coordinate
dual pairing at every product point. -/
theorem quadraticPairing_eq_coordinateQuadratic (z : C0Seq × L1Seq) :
    quadraticPairing z = coordinateDualPairing.quadratic z := by
  rfl

/-- The symmetric bilinear form on `C0Seq × L1Seq` induced by the coordinate dual
pairing. -/
noncomputable def symmetricForm : LinearMap.BilinForm ℝ (C0Seq × L1Seq) :=
  coordinateDualPairing.symmetric

/-- Evaluation of the symmetric form is the sum of its two cross-pairings. -/
@[simp]
theorem symmetricForm_apply (x y : C0Seq) (a b : L1Seq) :
    symmetricForm (x, a) (y, b) = pairingL x b + pairingL y a := by
  -- Reduce the specialized form to the two generic cross-evaluations.
  rw [symmetricForm, DualPairing.symmetric_apply]
  -- Identify the bundled dual map with the coordinate pairing map.
  rw [coordinateDualPairing_toDual, C0Seq.l1ToDual_toContinuousLinearMap]
  -- Evaluate both cross-terms in the source-facing notation.
  simp only [C0Seq.pairingL_flip_apply, C0Seq.pairingL_apply]

/-- The quadratic pairing of a difference is the sum of the quadratic pairings minus
the symmetric cross term. -/
theorem quadraticPairing_sub (z w : C0Seq × L1Seq) :
    quadraticPairing (z - w) = quadraticPairing z + quadraticPairing w - symmetricForm z w := by
  -- Split the product points so subtraction is componentwise in the pairing formula.
  rcases z with ⟨x, a⟩
  rcases w with ⟨y, b⟩
  -- Evaluate the quadratic term of the difference through the coordinate pairing bridge.
  have hleft : quadraticPairing ((x, a) - (y, b)) = pairingL (x - y) (a - b) := by
    exact quadraticPairing_apply (x - y) (a - b)
  -- Rewrite every quadratic or symmetric term into its coordinatewise pairing expression.
  rw [hleft, quadraticPairing_apply, quadraticPairing_apply, symmetricForm_apply]
  -- Bilinearity expands the left side into four scalar terms.
  simp only [map_sub, sub_apply]
  -- The expanded cross terms cancel by commutative-ring normalization.
  ring

/-- The monotone polar on `C0Seq × L1Seq` associated with the coordinate dual pairing. -/
noncomputable def monotonePolar (S : Set (C0Seq × L1Seq)) : Set (C0Seq × L1Seq) :=
  coordinateDualPairing.monotonePolar S

/-- Membership in the coordinatewise monotone polar is nonnegativity of the quadratic
pairing against every point of the original set. -/
@[simp]
theorem mem_monotonePolar (S : Set (C0Seq × L1Seq)) (z : C0Seq × L1Seq) :
    z ∈ monotonePolar S ↔ ∀ s ∈ S, 0 ≤ quadraticPairing (z - s) := by
  simpa only [monotonePolar, quadraticPairing] using
    DualPairing.mem_monotonePolar coordinateDualPairing S z

/-- The coordinate monotone polar of a set is its monotone polar for the
coordinate dual pairing. -/
theorem monotonePolar_eq_coordinateDualPairing (S : Set (C0Seq × L1Seq)) :
    monotonePolar S = coordinateDualPairing.monotonePolar S := by
  rfl

/-- A subset of `C0Seq × L1Seq` that is monotone for the coordinate dual pairing and
contains a point with strictly negative quadratic pairing excludes the origin. -/
theorem zero_not_mem_of_quadratic_neg
    {S : Set (C0Seq × L1Seq)} {z : C0Seq × L1Seq}
    (hz : z ∈ S) (hz_neg : quadraticPairing z < 0)
    (hS : coordinateDualPairing.IsMonotone S) :
    (0, 0) ∉ S := by
  intro hzero
  have hzpolar : z ∈ coordinateDualPairing.monotonePolar S :=
    (DualPairing.isMonotone_iff_subset_polar coordinateDualPairing S).mp hS hz
  have hnonneg :=
    (DualPairing.mem_monotonePolar coordinateDualPairing S z).mp hzpolar (0, 0) hzero
  rw [← Prod.zero_eq_mk, sub_zero, ← quadraticPairing_eq_coordinateQuadratic] at hnonneg
  exact (not_lt_of_ge hnonneg) hz_neg

end C0Seq
