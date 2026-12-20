/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Analysis.Calculus.FDeriv.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Triangular transformations of Euclidean space

A triangular transformation fixes the first coordinate and adds to each later
coordinate a differentiable function of the preceding coordinates. The
resulting map is differentiable. Its Jacobian is lower triangular with ones
on the diagonal, so its determinant is one at every point.
-/

@[expose] public section

noncomputable section

namespace EuclideanSpace

namespace TriangularTransformation

/-- The higher coordinates of `ℝⁿ⁺¹`, i.e. all coordinates except the first one. -/
abbrev HigherCoord (n : ℕ) := { i : Fin n.succ // i ≠ 0 }

end TriangularTransformation

/-- A triangular transformation of `ℝⁿ⁺¹` is determined by differentiable
coordinate-correction maps for the higher coordinates, where the correction at coordinate `i`
depends only on the strictly earlier coordinates `0, …, i - 1`. The associated map
`u : ℝⁿ⁺¹ → ℝⁿ⁺¹` is given by `toFun`. -/
structure TriangularTransformation (n : ℕ) where
  /-- The correction term for the higher coordinate `i`, depending only on the earlier
  coordinates. -/
  correction (i : TriangularTransformation.HigherCoord n) : EuclideanSpace ℝ (Fin i.1) → ℝ
  /-- Each coordinate-correction map is differentiable on its natural Euclidean domain. -/
  differentiable_correction (i : TriangularTransformation.HigherCoord n) :
    Differentiable ℝ (correction i)

namespace TriangularTransformation

/-- The vector of the coordinates of `x` strictly preceding the higher coordinate `i`. -/
def previousCoordinates {n : ℕ} (x : EuclideanSpace ℝ (Fin n.succ)) (i : HigherCoord n) :
    EuclideanSpace ℝ (Fin i.1) :=
  (EuclideanSpace.equiv (Fin i.1) ℝ).symm fun j ↦
    x (Fin.castLT j (lt_trans j.2 i.1.2))

/-- Evaluating `previousCoordinates x i` at `j` returns the `j`-th coordinate of `x`. -/
@[simp] theorem previousCoordinates_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n.succ))
    (i : HigherCoord n) (j : Fin i.1) :
    previousCoordinates x i j = x (Fin.castLT j (lt_trans j.2 i.1.2)) := by
  rfl

/-- The continuous linear map keeping only the coordinates strictly before `i`. -/
def previousCoordinatesCLM {n : ℕ} (i : HigherCoord n) :
    EuclideanSpace ℝ (Fin n.succ) →L[ℝ] EuclideanSpace ℝ (Fin i.1) :=
  ((EuclideanSpace.equiv (Fin i.1) ℝ).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun j : Fin i.1 ↦
      EuclideanSpace.proj (Fin.castLT j (lt_trans j.2 i.1.2)))

/-- Applying the continuous linear prefix projection returns the coordinates before `i`. -/
@[simp] theorem previousCoordinatesCLM_apply {n : ℕ} (i : HigherCoord n)
    (x : EuclideanSpace ℝ (Fin n.succ)) :
    previousCoordinatesCLM i x = previousCoordinates x i := by
  rfl

/-- The coordinate tuple defining the triangular transformation before identifying it with
`EuclideanSpace`. -/
def toCoordinates {n : ℕ} (u : TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)) :
    Fin n.succ → ℝ :=
  Fin.cons (x 0) fun i ↦
    x i.succ +
      u.correction ⟨i.succ, Fin.succ_ne_zero i⟩
        (previousCoordinates x ⟨i.succ, Fin.succ_ne_zero i⟩)

/-- The triangular transformation acts on `x : ℝⁿ⁺¹` by leaving the first coordinate fixed and
adding to each higher coordinate a correction depending only on the earlier coordinates. -/
def toFun {n : ℕ} (u : TriangularTransformation n) :
    EuclideanSpace ℝ (Fin n.succ) → EuclideanSpace ℝ (Fin n.succ) :=
  fun x ↦
    (EuclideanSpace.equiv (Fin n.succ) ℝ).symm <|
      Fin.cons (x 0) fun i ↦
        x i.succ +
          u.correction ⟨i.succ, Fin.succ_ne_zero i⟩
            (previousCoordinates x ⟨i.succ, Fin.succ_ne_zero i⟩)

/-- The first coordinate of a triangular transformation is unchanged. -/
@[simp] theorem toFun_apply_zero {n : ℕ} (u : TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)) :
    u.toFun x 0 = x 0 := by
  simp only [toFun, PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply, Fin.cons_zero]

/-- At a higher coordinate `i`, evaluating a triangular transformation adds the corresponding
correction term depending only on the earlier coordinates. -/
@[simp] theorem toFun_apply_higherCoord {n : ℕ} (u : TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)) (i : HigherCoord n) :
    u.toFun x i.1 = x i.1 + u.correction i (previousCoordinates x i) := by
  rcases i with ⟨i, hi⟩
  cases i using Fin.cases with
  | zero => cases (hi rfl)
  | succ i =>
      simp only [toFun, PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply, Fin.cons_succ]

/-- At the higher coordinate `i.succ`, evaluating a triangular transformation adds the
corresponding correction term depending only on the earlier coordinates `0, …, i`. -/
@[simp] theorem toFun_apply_succ {n : ℕ} (u : TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)) (i : Fin n) :
    u.toFun x i.succ = x i.succ +
      u.correction ⟨i.succ, Fin.succ_ne_zero i⟩
        (previousCoordinates x ⟨i.succ, Fin.succ_ne_zero i⟩) := by
  exact toFun_apply_higherCoord u x ⟨i.succ, Fin.succ_ne_zero i⟩

/-- A triangular transformation is differentiable: each output coordinate is either a
coordinate projection or the sum of a projection and a differentiable correction composed with
the prefix projection. -/
theorem differentiable {n : ℕ} (u : TriangularTransformation n) :
    Differentiable ℝ u.toFun := by
  have hcoords : Differentiable ℝ u.toCoordinates := by
    refine differentiable_pi.mpr ?_
    intro i
    cases i using Fin.cases with
    | zero =>
        simp only [toCoordinates, Fin.cons_zero]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n.succ)).differentiable
    | succ i =>
        let k : HigherCoord n := ⟨i.succ, Fin.succ_ne_zero i⟩
        have hcorr := (u.differentiable_correction k).comp
          (previousCoordinatesCLM k).differentiable
        simp only [Function.comp_def, previousCoordinatesCLM_apply] at hcorr
        simp only [toCoordinates, Fin.cons_succ]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i.succ).differentiable.add hcorr
  exact (EuclideanSpace.equiv (Fin n.succ) ℝ).symm.differentiable.comp hcoords

private theorem fderivMatrix_eq_toMatrix {n : ℕ} (u : TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)) :
    EuclideanSpace.fderivMatrix u.toFun x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n.succ) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n.succ) ℝ).toBasis (fderiv ℝ u.toFun x).toLinearMap := by
  have h := congrArg ContinuousLinearMap.toLinearMap
    ((Matrix.toEuclideanCLM (n := Fin n.succ) (𝕜 := ℝ)).apply_symm_apply (fderiv ℝ u.toFun x))
  change _ = (fderiv ℝ u.toFun x).toLinearMap at h
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal] at h
  rw [← h, LinearMap.toMatrix_toLin]

/-- Perturbing `x` in a coordinate `j` which is not strictly earlier
than `i` leaves the prefix coordinates before `i` unchanged. -/
lemma previousCoordinates_add_basis_of_not_lt {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n.succ)) (i : HigherCoord n)
    (j : Fin n.succ) (t : ℝ) (hji : ¬ j < i.1) :
    previousCoordinates
        (x + t • (EuclideanSpace.basisFun (Fin n.succ) ℝ j)) i =
      previousCoordinates x i := by
  ext k
  -- The perturbed basis vector has zero contribution on coordinates strictly before `i`.
  have hneq : Fin.castLT k (lt_trans k.2 i.1.2) ≠ j := by
    intro hEq
    apply hji
    rw [← hEq]
    exact k.2
  simp [EuclideanSpace.basisFun_apply, Ne.symm hneq]

/-- Differentiating the `i`-th output coordinate along the `j`-th
standard basis direction reads off the `(i,j)` Jacobian entry. -/
private theorem jacobian_entry_hasDerivAt {n : ℕ} (u : TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)) (i j : Fin n.succ) :
    HasDerivAt
      (fun t : ℝ ↦
        u.toFun (x + t • (EuclideanSpace.basisFun (Fin n.succ) ℝ j)) i)
      (EuclideanSpace.fderivMatrix u.toFun x i j) 0 := by
  let e := EuclideanSpace.basisFun (Fin n.succ) ℝ j
  have hu := (u.differentiable x).hasFDerivAt
  have hcoord := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e (0 : ℝ) := by
    simpa only [id, one_smul] using
      HasDerivAt.const_add x ((hasDerivAt_id (0 : ℝ)).smul_const e)
  have hslice := HasFDerivAt.comp_hasDerivAt_of_eq 0 hcoord hline (by simp)
  rw [fderivMatrix_eq_toMatrix, LinearMap.toMatrix_apply]
  exact hslice

/-- Jacobian entries above the diagonal vanish, so the standard
matrix of the derivative is triangular in the `toMatrix` convention. -/
lemma fderivMatrix_apply_eq_zero_of_lt {n : ℕ} (u : TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)) {i j : Fin n.succ} (hij : i < j) :
    EuclideanSpace.fderivMatrix u.toFun x i j = 0 := by
  have hslice := jacobian_entry_hasDerivAt (u := u) (x := x) i j
  cases i using Fin.cases with
  | zero =>
      -- The first coordinate is fixed, so varying any later coordinate leaves it constant.
      have hconst : HasDerivAt
          (fun t : ℝ ↦
            u.toFun (x + t • (EuclideanSpace.basisFun (Fin n.succ) ℝ j)) 0)
          0 0 := by
        have hfun :
            (fun t : ℝ ↦
              u.toFun (x + t • (EuclideanSpace.basisFun (Fin n.succ) ℝ j)) 0) =
            fun _ : ℝ ↦ x 0 := by
          funext t
          have hne : j ≠ (0 : Fin n.succ) := ne_of_gt hij
          simp [EuclideanSpace.basisFun_apply, hne]
        rw [hfun]
        simpa using (hasDerivAt_const (0 : ℝ) (x 0))
      exact hslice.unique hconst
  | succ k =>
      -- Later-coordinate perturbations do not affect the correction term at coordinate `k.succ`.
      have hnot : ¬ j < k.succ := not_lt_of_ge (le_of_lt hij)
      have hconst : HasDerivAt
          (fun t : ℝ ↦
            u.toFun (x + t • (EuclideanSpace.basisFun (Fin n.succ) ℝ j)) k.succ)
          0 0 := by
        have hfun :
            (fun t : ℝ ↦
              u.toFun (x + t • (EuclideanSpace.basisFun (Fin n.succ) ℝ j)) k.succ) =
            fun _ : ℝ ↦ u.toFun x k.succ := by
          funext t
          have hprev := previousCoordinates_add_basis_of_not_lt
            (x := x) (i := ⟨k.succ, Fin.succ_ne_zero k⟩) (j := j) (t := t) hnot
          have hcoord :
              (x + t • (EuclideanSpace.basisFun (Fin n.succ) ℝ j)) k.succ = x k.succ := by
            simp [EuclideanSpace.basisFun_apply, ne_of_gt hij]
          rw [toFun_apply_succ, toFun_apply_succ]
          rw [hprev, hcoord]
        rw [hfun]
        simpa using (hasDerivAt_const (0 : ℝ) (u.toFun x k.succ))
      exact hslice.unique hconst

/-- Each diagonal Jacobian entry equals `1` because the
corresponding output coordinate depends affinely on its own input coordinate with slope `1`. -/
lemma fderivMatrix_apply_self {n : ℕ} (u : TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)) (i : Fin n.succ) :
    EuclideanSpace.fderivMatrix u.toFun x i i = 1 := by
  have hslice := jacobian_entry_hasDerivAt (u := u) (x := x) i i
  cases i using Fin.cases with
  | zero =>
      -- Along the first coordinate, the map is exactly `t ↦ u.toFun x 0 + t`.
      have haffine : HasDerivAt
          (fun t : ℝ ↦
            u.toFun (x + t • (EuclideanSpace.basisFun (Fin n.succ) ℝ 0)) 0)
          1 0 := by
        have hfun :
            (fun t : ℝ ↦
              u.toFun (x + t • (EuclideanSpace.basisFun (Fin n.succ) ℝ 0)) 0) =
            fun t : ℝ ↦ u.toFun x 0 + t := by
          funext t
          simp [EuclideanSpace.basisFun_apply]
        rw [hfun]
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (u.toFun x 0)
      exact hslice.unique haffine
  | succ k =>
      -- At coordinate `k.succ`, the prefix term is unchanged by perturbing the same coordinate.
      have haffine : HasDerivAt
          (fun t : ℝ ↦
            u.toFun (x + t • (EuclideanSpace.basisFun (Fin n.succ) ℝ k.succ)) k.succ)
          1 0 := by
        have hprev := fun t : ℝ ↦ previousCoordinates_add_basis_of_not_lt
          (x := x) (i := ⟨k.succ, Fin.succ_ne_zero k⟩) (j := k.succ) (t := t)
          (by simp)
        have hfun :
            (fun t : ℝ ↦
              u.toFun (x + t • (EuclideanSpace.basisFun (Fin n.succ) ℝ k.succ)) k.succ) =
            fun t : ℝ ↦ u.toFun x k.succ + t := by
          funext t
          rw [toFun_apply_succ, toFun_apply_succ]
          have hcoord :
              (x + t • (EuclideanSpace.basisFun (Fin n.succ) ℝ k.succ)) k.succ =
                x k.succ + t := by
            simp [EuclideanSpace.basisFun_apply]
          rw [hprev t, hcoord]
          ac_rfl
        rw [hfun]
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (u.toFun x k.succ)
      exact hslice.unique haffine

/-- In the standard basis, the Jacobian is
lower triangular, i.e. entries with `i < j` vanish. -/
lemma fderivMatrix_blockTriangular {n : ℕ} (u : TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)) :
    (EuclideanSpace.fderivMatrix u.toFun x).BlockTriangular OrderDual.toDual := by
  intro i j hij
  -- `OrderDual.toDual j < OrderDual.toDual i` is exactly `i < j`.
  exact fderivMatrix_apply_eq_zero_of_lt (u := u) (x := x) (by simpa using hij)

/-- The derivative of a triangular transformation has determinant `1` at every point,
since its standard-basis matrix is lower triangular with unit diagonal. -/
theorem fderiv_det_eq_one {n : ℕ} (u : TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)) :
    LinearMap.det (fderiv ℝ u.toFun x).toLinearMap = 1 := by
  let J := EuclideanSpace.fderivMatrix u.toFun x
  have htri : J.BlockTriangular OrderDual.toDual := by
    simpa [J] using fderivMatrix_blockTriangular (u := u) (x := x)
  have hdiag : ∀ i : Fin n.succ, J i i = 1 := by
    intro i
    simpa [J] using fderivMatrix_apply_self (u := u) (x := x) i
  -- The entrywise lemmas turn the determinant into the product of the diagonal entries.
  calc
    LinearMap.det (fderiv ℝ u.toFun x).toLinearMap = J.det := by
      change _ = (EuclideanSpace.fderivMatrix u.toFun x).det
      rw [fderivMatrix_eq_toMatrix, LinearMap.det_toMatrix]
    _ = ∏ i, J i i := by
      exact Matrix.det_of_isLowerTriangular J htri
    _ = ∏ _ : Fin n.succ, (1 : ℝ) := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      simp [hdiag i]
    _ = 1 := by
      simp

/-- The derivative of a triangular transformation has nonzero determinant at every point. -/
theorem fderiv_det_ne_zero {n : ℕ} (u : TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)) :
    LinearMap.det (fderiv ℝ u.toFun x).toLinearMap ≠ 0 := by
  rw [fderiv_det_eq_one]
  exact one_ne_zero

end TriangularTransformation

end EuclideanSpace
