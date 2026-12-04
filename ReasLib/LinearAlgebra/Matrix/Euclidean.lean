/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Pi

/-!
# Matrix rows as Euclidean normals

A real matrix row defines a Euclidean normal by applying the adjoint of the
matrix map to a standard basis vector. Its inner product with an input
vector is the corresponding coordinate of the matrix-vector product.

The transpose map sends standard basis vectors to these row normals and
general vectors to linear combinations of them. For coefficients supported
on a finite subset of rows, the full transpose action agrees with the linear
combination over that subset.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming*, Chapter 8, for the application to linear inequalities.
-/

@[expose] public section

noncomputable section

open EuclideanSpace
open scoped BigOperators

namespace Matrix

variable {m n : ℕ}

/-- The rows of `A`, viewed as the half-space normals that cut out the system `Ax ≤ 0`. -/
abbrev euclideanRow (A : Matrix (Fin m) (Fin n) ℝ) : Fin m → EuclideanSpace ℝ (Fin n) :=
  fun i ↦ A.toEuclideanLin.adjoint (EuclideanSpace.basisFun (Fin m) ℝ i)

/-- Evaluating the `i`-th matrix-row normal against `x` recovers the `i`-th coordinate of `Ax`. -/
theorem inner_euclideanRow_eq_apply
    (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    inner ℝ x (euclideanRow A i) = A.toEuclideanLin x i := by
  have hbasis :
      inner ℝ (A.toEuclideanLin x) (EuclideanSpace.basisFun (Fin m) ℝ i) =
        A.toEuclideanLin x i := by
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    simp
  simpa [euclideanRow] using
    (LinearMap.adjoint_inner_right A.toEuclideanLin x
      (EuclideanSpace.basisFun (Fin m) ℝ i)).trans hbasis

/-- The transpose action of `A` on coordinate vectors in `ℝ^m`, transported into the Euclidean
model used for the primal space. -/
abbrev transposeToEuclidean (A : Matrix (Fin m) (Fin n) ℝ) :
    (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  Aᵀ.toEuclideanLin.comp (equiv (Fin m) ℝ).symm.toLinearMap

/-- The transpose action applies the Euclidean linear map of the transposed matrix to the
Euclidean vector with coordinates `y`. -/
@[simp] theorem transposeToEuclidean_apply
    (A : Matrix (Fin m) (Fin n) ℝ) (y : (Fin m → ℝ)) :
    transposeToEuclidean A y =
      Aᵀ.toEuclideanLin ((equiv (Fin m) ℝ).symm y) :=
  rfl

/-- The transpose action sends the `i`-th standard coordinate vector to the `i`-th row normal. -/
theorem transposeToEuclidean_basisFun
    (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    transposeToEuclidean A (EuclideanSpace.basisFun (Fin m) ℝ i) = euclideanRow A i := by
  -- Expand the coordinate equivalence on the standard basis vector before comparing the two
  -- adjoint descriptions of the same row normal.
  have hAdj : Aᵀ.toEuclideanLin = A.toEuclideanLin.adjoint := by
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A)
  have hBasis :
      (equiv (Fin m) ℝ).symm (EuclideanSpace.basisFun (Fin m) ℝ i) =
        EuclideanSpace.basisFun (Fin m) ℝ i := by
    ext j
    simp [EuclideanSpace.basisFun_apply]
  calc
    transposeToEuclidean A (EuclideanSpace.basisFun (Fin m) ℝ i)
        = Aᵀ.toEuclideanLin ((equiv (Fin m) ℝ).symm (EuclideanSpace.basisFun (Fin m) ℝ i)) := by
            rfl
    _ = Aᵀ.toEuclideanLin (EuclideanSpace.basisFun (Fin m) ℝ i) := by
          exact congrArg Aᵀ.toEuclideanLin hBasis
    _ = euclideanRow A i := by
          simpa [euclideanRow] using
            congrArg
              (fun f : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) ↦
                f (EuclideanSpace.basisFun (Fin m) ℝ i))
              hAdj

/-- The transpose action on `y` is the finite linear combination of row normals with
coefficients `y i`. -/
theorem transposeToEuclidean_eq_sum_rows
    (A : Matrix (Fin m) (Fin n) ℝ) (y : (Fin m → ℝ)) :
    transposeToEuclidean A y = ∑ i : Fin m, y i • euclideanRow A i := by
  -- Expand `y` in the standard basis of `ℝ^m`, then transport each basis vector through the
  -- transpose-coordinate map.
  have hy_repr0 : y = ∑ i : Fin m, Pi.single i (y i) := by
    simpa using (LinearMap.sum_single_apply (ι := Fin m) (v := y)).symm
  rw [hy_repr0, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hsingle :
      (Pi.single i (y i) : (Fin m → ℝ)) = y i • EuclideanSpace.basisFun (Fin m) ℝ i := by
    ext j
    by_cases h : j = i
    · subst h
      simp [EuclideanSpace.basisFun_apply]
    · simp [EuclideanSpace.basisFun_apply, h]
  have hyi : (∑ j : Fin m, Pi.single j (y j)) i = y i := by
    exact congrArg (fun v : (Fin m → ℝ) => v i) hy_repr0.symm
  rw [hsingle, map_smul, transposeToEuclidean_basisFun, hyi]

/-- The linear combination of the rows in `s` with coefficients `g` equals the full transpose
action on the zero extension of `g`. -/
lemma transposeToEuclidean_extendByZero
    (A : Matrix (Fin m) (Fin n) ℝ) (s : Finset (Fin m)) (g : s → ℝ) :
    Fintype.linearCombination ℝ (fun i : s ↦ euclideanRow A i) g =
      transposeToEuclidean A (Function.ExtendByZero.linearMap ℝ (Subtype.val : s → Fin m) g) := by
  classical
  rw [transposeToEuclidean_eq_sum_rows, Fintype.linearCombination_apply]
  let e := Function.ExtendByZero.linearMap ℝ (Subtype.val : s → Fin m)
  change (∑ i : s, g i • euclideanRow A i) = ∑ i : Fin m, e g i • euclideanRow A i
  have hsum : (∑ i ∈ s, e g i • euclideanRow A i) =
      ∑ i : Fin m, e g i • euclideanRow A i := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro i _ hi
    have hnone : ¬ ∃ j : s, (j : Fin m) = i := by
      rintro ⟨j, rfl⟩
      exact hi j.property
    change Function.extend (Subtype.val : s → Fin m) g 0 i • euclideanRow A i = 0
    rw [Function.extend_apply' _ _ _ hnone, Pi.zero_apply, zero_smul]
  rw [← hsum, ← Finset.sum_attach s, ← Finset.univ_eq_attach]
  apply Finset.sum_congr rfl
  intro i _
  change g i • euclideanRow A i =
    Function.extend (Subtype.val : s → Fin m) g 0 i.val • euclideanRow A i
  rw [Subtype.val_injective.extend_apply]

/-- If `y` vanishes outside `s`, the combination of the rows in `s` with the restricted
coefficients equals the full transpose action on `y`. -/
lemma transposeToEuclidean_eq_subset_of_zero_outside
    (A : Matrix (Fin m) (Fin n) ℝ) (s : Finset (Fin m)) (y : (Fin m → ℝ))
    (hy : ∀ i, i ∉ s → y i = 0) :
    Fintype.linearCombination ℝ (fun i : s ↦ euclideanRow A i) (fun i : s ↦ y i) =
      transposeToEuclidean A y := by
  rw [transposeToEuclidean_extendByZero]
  congr 1
  funext i
  change Function.extend (Subtype.val : s → Fin m) (fun j : s ↦ y j) 0 i = y i
  by_cases hi : i ∈ s
  · exact Subtype.val_injective.extend_apply _ _ (⟨i, hi⟩ : s)
  · have hnone : ¬ ∃ j : s, (j : Fin m) = i := by
      rintro ⟨j, rfl⟩
      exact hi j.property
    rw [Function.extend_apply' _ _ _ hnone, Pi.zero_apply, hy i hi]

end Matrix
