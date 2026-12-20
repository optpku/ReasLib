/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Matrix.Norm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.Normed.Group.Seminorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import ReasLib.Analysis.Normed.Ring.InverseBounds

/-!
# Matrix Neumann series and inverse perturbations

A submultiplicative matrix norm `N` with `N E < 1` makes the geometric
series in `E` sum to the inverse of `1 - E`. The normalization `N 1 = 1`
gives the additional bound `N ((1 - E)⁻¹) ≤ 1 / (1 - N E)`. For an invertible
matrix `A`, applying the series
to `1 - A⁻¹ * B` gives an invertibility criterion, a series for `B⁻¹`, and
an upper bound on its norm. The criterion also has a version using bounds on
`N A⁻¹` and `N (B - A)`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 1.
-/

public section

noncomputable section

open scoped BigOperators Matrix.Norms.Elementwise

namespace Matrix

variable {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ → ℝ}

/-- A lifted copy of the square real matrix space on which `N` serves as the ambient norm
when it satisfies the matrix norm axioms. -/
private def NeumannCarrier (n : ℕ) (_N : Matrix (Fin n) (Fin n) ℝ → ℝ) : Type :=
  ULift.{0} (Matrix (Fin n) (Fin n) ℝ)

/-- Places a square real matrix in the carrier for the chosen norm `N`. -/
private def wrapNeumannMatrix {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) : NeumannCarrier n N := ULift.up A

namespace NeumannCarrier

/-- Projects a lifted matrix to its underlying square real matrix. -/
private def val (A : NeumannCarrier n N) : Matrix (Fin n) (Fin n) ℝ :=
  ULift.down A

/-- Wrapping and unwrapping identify the carrier with the ordinary matrix space. -/
private def equiv (n : ℕ) (N : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    NeumannCarrier n N ≃ Matrix (Fin n) (Fin n) ℝ :=
  Equiv.ulift

/-- The additive group obtained by transporting matrix addition and negation. -/
private abbrev addCommGroup (n : ℕ) (N : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    AddCommGroup (NeumannCarrier n N) :=
  (equiv n N).addCommGroup

/-- Unwrapping identifies the transported additive group with the matrix additive group. -/
private abbrev addEquiv (n : ℕ) (N : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
  letI : AddCommGroup (NeumannCarrier n N) := addCommGroup n N
  { toEquiv := equiv n N, map_add' := fun _ _ => rfl :
    NeumannCarrier n N ≃+ Matrix (Fin n) (Fin n) ℝ }

/-- The real module obtained by transporting the ordinary matrix scalar action. -/
private abbrev realModule (n : ℕ) (N : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    @Module ℝ (NeumannCarrier n N) _ (addCommGroup n N).toAddCommMonoid :=
  by
    letI : AddCommGroup (NeumannCarrier n N) := addCommGroup n N
    exact (addEquiv n N).module ℝ

/-- The ring obtained by transporting square matrix multiplication and addition. -/
private abbrev ring (n : ℕ) (N : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    Ring (NeumannCarrier n N) :=
  { addCommGroup n N, (equiv n N).ring with }

/-- The transported zero projects to the zero matrix. -/
private theorem val_zero : (addCommGroup n N).zero.val = 0 := rfl

/-- The projection preserves transported addition. -/
private theorem val_add (A B : NeumannCarrier n N) :
    ((addCommGroup n N).add A B).val = A.val + B.val := rfl

/-- The projection preserves transported negation. -/
private theorem val_neg (A : NeumannCarrier n N) :
    ((addCommGroup n N).neg A).val = -A.val := rfl

/-- The projection preserves transported multiplication. -/
private theorem val_mul (A B : NeumannCarrier n N) :
    ((ring n N).mul A B).val = A.val * B.val := rfl

/-- The transported identity projects to the identity matrix. -/
private theorem val_one : (ring n N).one.val = 1 := rfl

/-- Unwrapping is a linear equivalence for the transported real module. -/
private def linearEquiv (n : ℕ) (N : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    @LinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _
      (NeumannCarrier n N) (Matrix (Fin n) (Fin n) ℝ)
      (addCommGroup n N).toAddCommMonoid _ (realModule n N) _ :=
  by
    letI : AddCommGroup (NeumannCarrier n N) := addCommGroup n N
    exact (addEquiv n N).linearEquiv ℝ

/-- The transported real module is finite-dimensional by linear equivalence with matrices. -/
private theorem finiteDimensional (n : ℕ) (N : Matrix (Fin n) (Fin n) ℝ → ℝ) :
    @FiniteDimensional ℝ (NeumannCarrier n N) _ (addCommGroup n N)
      (realModule n N) := by
  -- Local instance justification (defeq pin): the finite-dimensionality theorem uses the transported additive group.
  let : AddCommGroup (NeumannCarrier n N) := addCommGroup n N
  -- Local instance justification (defeq pin): the linear equivalence uses the transported scalar action.
  let : Module ℝ (NeumannCarrier n N) := realModule n N
  exact (linearEquiv n N).symm.finiteDimensional

/-- A matrix norm `N` induces the ambient norm `A ↦ N A.val` on the carrier. -/
private abbrev normedAddCommGroup (hNorm : IsMatrixNorm N) :
    NormedAddCommGroup (NeumannCarrier n N) := by
  -- Local instance justification (defeq pin): AddGroupNorm uses the transported additive group in its defining equations.
  letI : AddCommGroup (NeumannCarrier n N) := addCommGroup n N
  let p : AddGroupNorm (NeumannCarrier n N) :=
    { toFun := fun A ↦ N A.val
      map_zero' := by
        change N (addCommGroup n N).zero.val = 0
        rw [val_zero]
        exact (hNorm.eq_zero_iff 0).2 rfl
      add_le' := fun A B ↦ by
        change N ((addCommGroup n N).add A B).val ≤ N A.val + N B.val
        rw [val_add]
        exact hNorm.add_le A.val B.val
      neg' := fun A ↦ by
        change N ((addCommGroup n N).neg A).val = N A.val
        rw [val_neg]
        simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using
          hNorm.smul (-1) A.val
      eq_zero_of_map_eq_zero' := fun A hA ↦ by
        apply (equiv n N).injective
        change A.val = (addCommGroup n N).zero.val
        rw [val_zero]
        exact (hNorm.eq_zero_iff A.val).1 hA }
  exact AddGroupNorm.toNormedAddCommGroup p

/-- Absolute homogeneity of `N` makes the transported real module a normed space. -/
private abbrev normedSpace (hNorm : IsMatrixNorm N) :
    @NormedSpace ℝ (NeumannCarrier n N) _ (normedAddCommGroup hNorm).toSeminormedAddCommGroup := by
  refine @NormedSpace.mk ℝ (NeumannCarrier n N) _
    (normedAddCommGroup hNorm).toSeminormedAddCommGroup (realModule n N) (fun a A ↦ ?_)
  change N (a • A.val) ≤ |a| * N A.val
  exact le_of_eq (hNorm.smul a A.val)

/-- Submultiplicativity of `N` makes the transported ring a normed ring. -/
private abbrev normedRing (hNorm : IsMatrixNorm N) (hSub : MatrixNormSubmultiplicative N) :
    NormedRing (NeumannCarrier n N) where
  toRing := ring n N
  toNorm := (normedAddCommGroup hNorm).toNorm
  toMetricSpace := (normedAddCommGroup hNorm).toMetricSpace
  dist_eq := (normedAddCommGroup hNorm).dist_eq
  norm_mul_le := fun A B ↦ hSub.mul_le A.val B.val

end NeumannCarrier

/-- Transfer the geometric sum back to matrices once. Normalization at
the identity is needed only for the numerical inverse estimate. -/
private theorem oneSubGeometricCore
    (hNorm : IsMatrixNorm N) (hSub : MatrixNormSubmultiplicative N)
    (E : Matrix (Fin n) (Fin n) ℝ) (hE : N E < 1) :
    IsUnit (1 - E) ∧ HasSum (fun k : ℕ ↦ E ^ k) ((1 - E)⁻¹) ∧
      (N 1 ≤ 1 → N ((1 - E)⁻¹) ≤ 1 / (1 - N E)) := by
  -- Local instance justification (defeq pin): the geometric-series API uses the ring with ambient norm N, whose metric is also used for finite-dimensional transport.
  let : NormedRing (NeumannCarrier n N) := NeumannCarrier.normedRing hNorm hSub
  -- Local instance justification (defeq pin): continuity and completeness use the scalar action transported to this normed matrix space.
  let : NormedSpace ℝ (NeumannCarrier n N) := NeumannCarrier.normedSpace hNorm
  -- Local instance justification (defeq pin): the continuity and completeness theorems require finite dimensionality for the transported module.
  let : FiniteDimensional ℝ (NeumannCarrier n N) := NeumannCarrier.finiteDimensional n N
  -- Local instance justification (defeq pin): geometric-series summability requires completeness of the metric induced by N.
  let : CompleteSpace (NeumannCarrier n N) :=
    FiniteDimensional.complete ℝ (NeumannCarrier n N)
  let Ew : NeumannCarrier n N := wrapNeumannMatrix E
  let e := NeumannCarrier.linearEquiv (n := n) (N := N)
  -- Transport infinite sums through the linear equivalence between wrapped and
  -- ordinary matrices.
  have hcont_e : Continuous e := LinearMap.continuous_of_finiteDimensional e.toLinearMap
  have hEw : ‖Ew‖ < 1 := by
    change N Ew.val < 1
    simpa only [Ew, wrapNeumannMatrix, NeumannCarrier.val] using hE
  have hpow_apply : ∀ k : ℕ, e (Ew ^ k) = E ^ k := by
    intro k
    change (Ew ^ k).val = E ^ k
    induction k with
    | zero =>
        rw [_root_.pow_zero, _root_.pow_zero]
        exact NeumannCarrier.val_one
    | succ k hk =>
        rw [_root_.pow_succ, _root_.pow_succ]
        change ((NeumannCarrier.ring n N).mul (Ew ^ k) Ew).val = E ^ k * E
        rw [NeumannCarrier.val_mul, hk]
        rfl
  have hsum : HasSum (fun k : ℕ ↦ E ^ k) (∑' k : ℕ, Ew ^ k).val := by
    have h := (summable_geometric_of_norm_lt_one hEw).hasSum.map e hcont_e
    change HasSum (fun k : ℕ ↦ E ^ k) (e (∑' k : ℕ, Ew ^ k))
    simpa only [Function.comp_def, hpow_apply] using h
  have hright : (1 - E) * (∑' k : ℕ, Ew ^ k).val = 1 :=
    congrArg NeumannCarrier.val (mul_neg_geom_series Ew hEw)
  have hInv := Matrix.inv_eq_right_inv hright
  refine ⟨isUnit_iff_exists_inv.mpr ⟨_, hright⟩, hInv.symm ▸ hsum, fun h₁ => ?_⟩
  rw [hInv, one_div]
  change ‖∑' k : ℕ, Ew ^ k‖ ≤ (1 - ‖Ew‖)⁻¹
  rw [geom_series_eq_inverse _ hEw]
  exact Ring.norm_inverse_le_of_norm_sub_one_le h₁ hEw (by
    rw [sub_right_comm, sub_self, zero_sub, norm_neg])

/-- If `N` is a submultiplicative matrix norm and `N E < 1`, the geometric series
`∑ E^k` is summable in the ordinary matrix topology. -/
theorem summable_pow_of_matrixNorm_lt_one
    (hNorm : IsMatrixNorm N) (hSub : MatrixNormSubmultiplicative N)
    (E : Matrix (Fin n) (Fin n) ℝ) (hE : N E < 1) :
    Summable (fun k : ℕ ↦ E ^ k) := by
  exact (oneSubGeometricCore hNorm hSub E hE).2.1.summable

/-- For a nonsingular matrix `A`, the perturbation term `1 - A⁻¹ * B` is
the negation of `A⁻¹ * (B - A)`, so both expressions have the same `N`-norm. -/
private theorem perturbationErrorNorm_eq
    (hNorm : IsMatrixNorm N) (A B : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A) :
    N (1 - A⁻¹ * B) = N (A⁻¹ * (B - A)) := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hrewrite : 1 - A⁻¹ * B = -(A⁻¹ * (B - A)) := by
    -- Normalize the perturbation into the `1 - E` shape used by the
    -- Neumann-series core.
    calc
      1 - A⁻¹ * B = -(A⁻¹ * B - 1) := by
        simp [sub_eq_add_neg, add_comm]
      _ = -(A⁻¹ * (B - A)) := by
        rw [Matrix.mul_sub, Matrix.nonsing_inv_mul A hA_det]
  rw [hrewrite]
  simpa using hNorm.smul (-1) (A⁻¹ * (B - A))

/-- If `N` is a submultiplicative matrix norm on
`Matrix (Fin n) (Fin n) ℝ`, with `N E < 1`, then `1 - E` is
nonsingular. -/
theorem isUnit_one_sub_of_matrixNorm_lt_one
    (hNorm : IsMatrixNorm N) (hSub : MatrixNormSubmultiplicative N)
    (E : Matrix (Fin n) (Fin n) ℝ) (hE : N E < 1) :
    IsUnit (1 - E) := by
  -- Extract the invertibility component from the wrapped Neumann-series core.
  exact (oneSubGeometricCore hNorm hSub E hE).1

/-- If `N` is a submultiplicative matrix norm on
`Matrix (Fin n) (Fin n) ℝ`, with `N E < 1`, then
`(1 - E)⁻¹ = ∑' k : ℕ, E ^ k`. -/
theorem inv_one_sub_eq_tsum_pow
    (hNorm : IsMatrixNorm N) (hSub : MatrixNormSubmultiplicative N)
    (E : Matrix (Fin n) (Fin n) ℝ) (hE : N E < 1) :
    (1 - E)⁻¹ = ∑' k : ℕ, E ^ k := by
  exact (oneSubGeometricCore hNorm hSub E hE).2.1.tsum_eq.symm

/-- If `N` is a submultiplicative matrix norm on
`Matrix (Fin n) (Fin n) ℝ`, with `N 1 = 1` and `N E < 1`, then
`N ((1 - E)⁻¹) ≤ 1 / (1 - N E)`. -/
theorem matrixNorm_inv_one_sub_le
    (hNorm : IsMatrixNorm N) (hSub : MatrixNormSubmultiplicative N)
    (hN_one : N 1 = 1) (E : Matrix (Fin n) (Fin n) ℝ) (hE : N E < 1) :
    N ((1 - E)⁻¹) ≤ 1 / (1 - N E) := by
  exact (oneSubGeometricCore hNorm hSub E hE).2.2 hN_one.le

/-- If `N` is a submultiplicative matrix norm on
`Matrix (Fin n) (Fin n) ℝ`, if `A` is nonsingular, and if
`N (A⁻¹ * (B - A)) < 1`, then `B` is nonsingular. -/
theorem isUnit_of_matrixNorm_inv_mul_sub_lt_one
    (hNorm : IsMatrixNorm N) (hSub : MatrixNormSubmultiplicative N)
    (A B : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A) (hBA : N (A⁻¹ * (B - A)) < 1) :
    IsUnit B := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hE : N (1 - A⁻¹ * B) < 1 := by
    rwa [perturbationErrorNorm_eq hNorm A B hA]
  have hAinvB : IsUnit (A⁻¹ * B) := by
    -- Apply the Neumann lemma to the normalized perturbation `1 - A⁻¹ * B`.
    simpa using
      isUnit_one_sub_of_matrixNorm_lt_one hNorm hSub (1 - A⁻¹ * B) hE
  -- Reassemble `B` as `A * (A⁻¹ * B)` and multiply the two unit factors.
  simpa [Matrix.mul_nonsing_inv_cancel_left A B hA_det] using IsUnit.mul hA hAinvB

/-- If `N` is a submultiplicative matrix norm on
`Matrix (Fin n) (Fin n) ℝ`, if `A` is nonsingular, and if
`N (A⁻¹ * (B - A)) < 1`, then
`B⁻¹ = ∑' k : ℕ, (1 - A⁻¹ * B) ^ k * A⁻¹`. -/
theorem inv_eq_tsum_pow_mul_inv_of_perturbation
    (hNorm : IsMatrixNorm N) (hSub : MatrixNormSubmultiplicative N)
    (A B : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A) (hBA : N (A⁻¹ * (B - A)) < 1) :
    B⁻¹ = ∑' k : ℕ, (1 - A⁻¹ * B) ^ k * A⁻¹ := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hE : N (1 - A⁻¹ * B) < 1 := by
    rwa [perturbationErrorNorm_eq hNorm A B hA]
  have hAinvB_inv :
      (A⁻¹ * B)⁻¹ = ∑' k : ℕ, (1 - A⁻¹ * B) ^ k := by
    -- The normalized perturbation has the same inverse formula as the basic
    -- `1 - E` case.
    simpa using
      inv_one_sub_eq_tsum_pow hNorm hSub (1 - A⁻¹ * B) hE
  -- Rewrite `B` as `A * (A⁻¹ * B)` and pull the fixed right factor through the
  -- infinite sum.
  calc
    B⁻¹ = (A * (A⁻¹ * B))⁻¹ := by rw [Matrix.mul_nonsing_inv_cancel_left A B hA_det]
    _ = (A⁻¹ * B)⁻¹ * A⁻¹ := Matrix.mul_inv_rev A (A⁻¹ * B)
    _ = (∑' k : ℕ, (1 - A⁻¹ * B) ^ k) * A⁻¹ := by rw [hAinvB_inv]
    _ = ∑' k : ℕ, (1 - A⁻¹ * B) ^ k * A⁻¹ := by
      have hsummable :
          Summable (fun k : ℕ ↦ (1 - A⁻¹ * B) ^ k) :=
        summable_pow_of_matrixNorm_lt_one hNorm hSub (1 - A⁻¹ * B) hE
      exact (hsummable.tsum_mul_right A⁻¹).symm

/-- If `N` is a submultiplicative matrix norm on
`Matrix (Fin n) (Fin n) ℝ`, with `N 1 = 1`, if `A` is nonsingular, and if
`N (A⁻¹ * (B - A)) < 1`, then
`N B⁻¹ ≤ N A⁻¹ / (1 - N (A⁻¹ * (B - A)))`. -/
theorem matrixNorm_inv_le_of_perturbation
    (hNorm : IsMatrixNorm N) (hSub : MatrixNormSubmultiplicative N) (hN_one : N 1 = 1)
    (A B : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A) (hBA : N (A⁻¹ * (B - A)) < 1) :
    N B⁻¹ ≤ N A⁻¹ / (1 - N (A⁻¹ * (B - A))) := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hE : N (1 - A⁻¹ * B) < 1 := by
    rwa [perturbationErrorNorm_eq hNorm A B hA]
  have hAinvB_bound :
      N ((A⁻¹ * B)⁻¹) ≤ 1 / (1 - N (A⁻¹ * (B - A))) := by
    -- Reuse the basic inverse bound after normalizing the perturbation into
    -- `1 - A⁻¹ * B`.
    simpa [perturbationErrorNorm_eq hNorm A B hA] using
      matrixNorm_inv_one_sub_le
        hNorm hSub hN_one (1 - A⁻¹ * B) hE
  -- Factor `B⁻¹` as `(A⁻¹ * B)⁻¹ * A⁻¹` and apply submultiplicativity once.
  calc
    N B⁻¹ = N ((A⁻¹ * B)⁻¹ * A⁻¹) := by
      rw [← Matrix.mul_inv_rev A (A⁻¹ * B), Matrix.mul_nonsing_inv_cancel_left A B hA_det]
    _ ≤ N ((A⁻¹ * B)⁻¹) * N A⁻¹ := hSub.mul_le _ _
    _ ≤ (1 / (1 - N (A⁻¹ * (B - A)))) * N A⁻¹ := by
      exact mul_le_mul_of_nonneg_right hAinvB_bound (hNorm.nonneg _)
    _ = N A⁻¹ / (1 - N (A⁻¹ * (B - A))) := by
      simpa [div_eq_mul_inv] using
        (mul_comm ((1 - N (A⁻¹ * (B - A)))⁻¹) (N A⁻¹))

/-- If `N` is a submultiplicative matrix norm on
`Matrix (Fin n) (Fin n) ℝ`, with `N 1 = 1`, then the Neumann series gives the
inverse formula and inverse-norm bound for `1 - E` whenever `N E < 1`; moreover,
if `A` is nonsingular and `N (A⁻¹ * (B - A)) < 1`, then `B` is nonsingular with
the corresponding perturbation-series formula and norm bound for `B⁻¹`. -/
theorem neumannSeries_and_perturbation
    (hNorm : IsMatrixNorm N) (hSub : MatrixNormSubmultiplicative N)
    (hN_one : N 1 = 1) :
    (∀ E : Matrix (Fin n) (Fin n) ℝ, N E < 1 →
      IsUnit (1 - E) ∧
        (1 - E)⁻¹ = (∑' k : ℕ, E ^ k) ∧
        N ((1 - E)⁻¹) ≤ 1 / (1 - N E)) ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℝ, IsUnit A → N (A⁻¹ * (B - A)) < 1 →
      IsUnit B ∧
        B⁻¹ = (∑' k : ℕ, (1 - A⁻¹ * B) ^ k * A⁻¹) ∧
        N B⁻¹ ≤ N A⁻¹ / (1 - N (A⁻¹ * (B - A)))) := by
  constructor
  · intro E hE
    -- The basic Neumann-series conclusions are exactly the first three component theorems.
    exact ⟨
      isUnit_one_sub_of_matrixNorm_lt_one hNorm hSub E hE,
      inv_one_sub_eq_tsum_pow hNorm hSub E hE,
      matrixNorm_inv_one_sub_le hNorm hSub hN_one E hE⟩
  · intro A B hA hBA
    -- The perturbation conclusions are exactly the last three component theorems.
    exact ⟨
      isUnit_of_matrixNorm_inv_mul_sub_lt_one hNorm hSub A B hA hBA,
      inv_eq_tsum_pow_mul_inv_of_perturbation hNorm hSub A B hA hBA,
      matrixNorm_inv_le_of_perturbation hNorm hSub hN_one A B hA hBA⟩

/-- For a submultiplicative matrix norm `N`, the bounds `N A⁻¹ ≤ α` and
`N (A - B) ≤ β` imply `N (A⁻¹ * (B - A)) ≤ α * β`. -/
private theorem matrixNorm_inv_mul_sub_le_of_bounds
    (hNorm : IsMatrixNorm N) (hSub : MatrixNormSubmultiplicative N)
    {A B : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ}
    (hAinv : N A⁻¹ ≤ α) (hAB : N (A - B) ≤ β) :
    N (A⁻¹ * (B - A)) ≤ α * β := by
  have hBA : N (B - A) ≤ β := matrixNorm_sub_rev_le hNorm hAB
  have hα_nonneg : 0 ≤ α := (hNorm.nonneg A⁻¹).trans hAinv
  calc
    N (A⁻¹ * (B - A)) ≤ N A⁻¹ * N (B - A) := hSub.mul_le A⁻¹ (B - A)
    _ ≤ α * N (B - A) := mul_le_mul_of_nonneg_right hAinv (hNorm.nonneg (B - A))
    _ ≤ α * β := mul_le_mul_of_nonneg_left hBA hα_nonneg

/-- For a submultiplicative matrix norm `N`, bounds `N A⁻¹ ≤ α` and
`N (A - B) ≤ β` with `α * β < 1` give `N (A⁻¹ * (B - A)) < 1`. -/
theorem matrixNorm_inv_mul_sub_lt_one_of_bounds
    (hNorm : IsMatrixNorm N) (hSub : MatrixNormSubmultiplicative N)
    {A B : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ}
    (hAinv : N A⁻¹ ≤ α) (hAB : N (A - B) ≤ β) (hαβ : α * β < 1) :
    N (A⁻¹ * (B - A)) < 1 :=
  (matrixNorm_inv_mul_sub_le_of_bounds hNorm hSub hAinv hAB).trans_lt hαβ

/-- If `0 ≤ x ≤ α` and `e ≤ α * β < 1`, then
`x / (1 - e) ≤ α / (1 - α * β)`. -/
private theorem div_one_sub_le_of_perturbation_bounds
    {x e α β : ℝ} (hx_nonneg : 0 ≤ x) (hx : x ≤ α) (he : e ≤ α * β) (hαβ : α * β < 1) :
    x / (1 - e) ≤ α / (1 - α * β) :=
  div_le_div₀ (hx_nonneg.trans hx) hx (sub_pos.mpr hαβ) (sub_le_sub_left he 1)

/-- For a submultiplicative matrix norm `N` with `N 1 = 1`, if `A` is invertible,
`N A⁻¹ ≤ α`, `N (A - B) ≤ β`, and `α * β < 1`, then `B` is invertible and
`N B⁻¹ ≤ α / (1 - α * β)`. -/
theorem isUnit_and_matrixNorm_inv_le_of_sub_le
    (hNorm : IsMatrixNorm N) (hSub : MatrixNormSubmultiplicative N) (hN_one : N 1 = 1)
    {A B : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ}
    (hA : IsUnit A) (hAinv : N A⁻¹ ≤ α) (hAB : N (A - B) ≤ β) (hαβ : α * β < 1) :
    IsUnit B ∧ N B⁻¹ ≤ α / (1 - α * β) := by
  have hPert_le := matrixNorm_inv_mul_sub_le_of_bounds hNorm hSub hAinv hAB
  have hPert := hPert_le.trans_lt hαβ
  refine ⟨isUnit_of_matrixNorm_inv_mul_sub_lt_one hNorm hSub A B hA hPert, ?_⟩
  calc
    N B⁻¹ ≤ N A⁻¹ / (1 - N (A⁻¹ * (B - A))) :=
      matrixNorm_inv_le_of_perturbation hNorm hSub hN_one A B hA hPert
    _ ≤ α / (1 - α * β) :=
      div_one_sub_le_of_perturbation_bounds (hNorm.nonneg A⁻¹) hAinv hPert_le hαβ

/-- For a submultiplicative matrix norm `N` a perturbation `B`
of an invertible `A` is invertible if `N A⁻¹ ≤ α`, `N (A - B) ≤ β`, and `α * β < 1`. -/
theorem isUnit_of_matrixNorm_sub_le
    (hNorm : IsMatrixNorm N) (hSub : MatrixNormSubmultiplicative N)
    {A B : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ}
    (hA : IsUnit A) (hAinv : N A⁻¹ ≤ α) (hAB : N (A - B) ≤ β) (hαβ : α * β < 1) :
    IsUnit B :=
  isUnit_of_matrixNorm_inv_mul_sub_lt_one hNorm hSub A B hA
    (matrixNorm_inv_mul_sub_lt_one_of_bounds hNorm hSub hAinv hAB hαβ)

/-- For a submultiplicative matrix norm `N` with `N 1 = 1`, the inverse of a perturbation
`B` of an invertible `A` satisfies `N B⁻¹ ≤ α / (1 - α * β)` if `N A⁻¹ ≤ α`,
`N (A - B) ≤ β`, and `α * β < 1`. -/
theorem matrixNorm_inv_le_of_sub_le
    (hNorm : IsMatrixNorm N) (hSub : MatrixNormSubmultiplicative N) (hN_one : N 1 = 1)
    {A B : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ}
    (hA : IsUnit A) (hAinv : N A⁻¹ ≤ α) (hAB : N (A - B) ≤ β) (hαβ : α * β < 1) :
    N B⁻¹ ≤ α / (1 - α * β) :=
  (isUnit_and_matrixNorm_inv_le_of_sub_le hNorm hSub hN_one hA hAinv hAB hαβ).2

end Matrix
