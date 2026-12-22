/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.FinCases
/-!
# Rotations of the Euclidean plane

The standard orientation gives the area form `x₀ * y₁ - x₁ * y₀` and the
counterclockwise quarter-turn `(x₀, x₁) ↦ (-x₁, x₀)`. As a continuous linear
operator, the quarter-turn has adjoint equal to its negative and square equal
to the negative identity.

The module identifies rotation through an oriented angle with its sine and
cosine matrix of determinant one. The frame with columns `e` and its
positive perpendicular belongs to the special orthogonal group exactly when
`e` is a unit vector. It then represents rotation from the first standard
basis vector to `e`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 20, for the quarter-turn operator.
-/

public section

noncomputable section

open scoped EuclideanSpace Matrix

namespace EuclideanPlane

/-- The orientation of the Euclidean plane determined by its standard orthonormal basis. -/
@[expose] def orientation : Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

/-- Counterclockwise right-angle rotation in standard Euclidean coordinates. -/
@[expose] def perp : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  orientation.rightAngleRotation

/-- The coordinate matrix of counterclockwise rotation through `π / 2` in the Euclidean plane. -/
@[expose] def quarterTurnMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; 1, 0]

private theorem quarterTurnMatrix_transpose :
    quarterTurnMatrix.transpose = -quarterTurnMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarterTurnMatrix]

private theorem quarterTurnMatrix_sq : quarterTurnMatrix * quarterTurnMatrix = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarterTurnMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The bounded endomorphism of the Euclidean plane induced by the counterclockwise
quarter-turn matrix `[[0, -1], [1, 0]]`. -/
@[expose] def quarterTurnOperator :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) quarterTurnMatrix

/-- The adjoint of the counterclockwise quarter-turn is its negative. -/
theorem quarterTurnOperator_adjoint_eq_neg :
    quarterTurnOperator.adjoint = -quarterTurnOperator := by
  rw [quarterTurnOperator, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    quarterTurnMatrix_transpose, map_neg]

/-- The square of the bounded quarter-turn endomorphism is the negative identity. -/
theorem quarterTurnOperator_sq : quarterTurnOperator ^ 2 = -1 := by
  rw [pow_two, quarterTurnOperator, ← map_mul, quarterTurnMatrix_sq, map_neg, map_one]

/-- The standard orientation's volume form is the determinant in the standard orthonormal basis. -/
private lemma volumeForm_eq_standardBasisDet :
    orientation.volumeForm = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det := by
  -- The chosen orientation is definitionally the orientation of this basis.
  exact orientation.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) rfl

/-- The standard oriented area form is the usual coordinate determinant. -/
theorem standardAreaForm_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    orientation.areaForm x y = x 0 * y 1 - x 1 * y 0 := by
  -- Pass through the volume form and evaluate its determinant in standard coordinates.
  simp only [Orientation.areaForm_to_volumeForm, volumeForm_eq_standardBasisDet,
    Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The right-angle operator sends `(x₁, x₂)` to `(-x₂, x₁)`. -/
theorem perp_apply (x : EuclideanSpace ℝ (Fin 2)) :
    perp x = !₂[-x 1, x 0] := by
  -- Compare the two vectors coordinatewise against the standard orthonormal basis.
  ext i
  fin_cases i
  · -- The area determinant against the first basis vector gives the first coordinate.
    calc
      (perp x) 0 = inner ℝ (perp x) (EuclideanSpace.basisFun (Fin 2) ℝ 0) :=
        (EuclideanSpace.inner_basisFun_real (Fin 2) (perp x) 0).symm
      _ = orientation.areaForm x (EuclideanSpace.basisFun (Fin 2) ℝ 0) :=
        orientation.inner_rightAngleRotation_left x (EuclideanSpace.basisFun (Fin 2) ℝ 0)
      _ = -x 1 := by simp [standardAreaForm_apply]
  · -- The area determinant against the second basis vector gives the second coordinate.
    calc
      (perp x) 1 = inner ℝ (perp x) (EuclideanSpace.basisFun (Fin 2) ℝ 1) :=
        (EuclideanSpace.inner_basisFun_real (Fin 2) (perp x) 1).symm
      _ = orientation.areaForm x (EuclideanSpace.basisFun (Fin 2) ℝ 1) :=
        orientation.inner_rightAngleRotation_left x (EuclideanSpace.basisFun (Fin 2) ℝ 1)
      _ = x 0 := by simp [standardAreaForm_apply]

/-- The quarter-turn matrix acts as the positively oriented right-angle rotation. -/
theorem quarterTurnMatrix_toEuclideanLin (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanLin quarterTurnMatrix x = perp x := by
  -- Rewrite the geometric quarter-turn in coordinates, then evaluate each matrix row.
  rw [perp_apply]
  ext i
  fin_cases i
  · simp [Matrix.toLpLin_apply, quarterTurnMatrix, dotProduct, Fin.sum_univ_two]
  · simp [Matrix.toLpLin_apply, quarterTurnMatrix, dotProduct, Fin.sum_univ_two]

/-- Rotation of the standard Euclidean plane by an oriented angle. -/
@[expose] def rotation (theta : Real.Angle) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  orientation.rotation theta

/-- Rotation in the standard Euclidean plane is the cosine-sine combination of a vector and
its positively oriented perpendicular. -/
theorem rotation_apply (theta : Real.Angle) (x : EuclideanSpace ℝ (Fin 2)) :
    rotation theta x = theta.cos • x + theta.sin • perp x := by
  rfl

/-- The standard-coordinate matrix of rotation by `theta`. -/
@[expose] def rotationMatrix (theta : Real.Angle) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![theta.cos, -theta.sin; theta.sin, theta.cos]

/-- The matrix of the bundled rotation in the standard Euclidean basis is `rotationMatrix`. -/
theorem toMatrix_rotation (theta : Real.Angle) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (rotation theta).toLinearMap =
        rotationMatrix theta := by
  have hperpZero :
      orientation.rightAngleRotation
          (EuclideanSpace.single (0 : Fin 2) 1) =
        (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) := by
    rw [← perp]
    simpa using perp_apply (EuclideanSpace.single (0 : Fin 2) 1)
  have hperpOne :
      orientation.rightAngleRotation
          (EuclideanSpace.single (1 : Fin 2) 1) =
        (!₂[-(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) := by
    rw [← perp]
    simpa using perp_apply (EuclideanSpace.single (1 : Fin 2) 1)
  -- Evaluate the rotation on each standard basis vector and read off its coordinates.
  ext i j
  fin_cases i
  · fin_cases j
    · simp [LinearMap.toMatrix_apply, rotation, Orientation.rotation_apply,
        rotationMatrix, hperpZero]
    · simp [LinearMap.toMatrix_apply, rotation, Orientation.rotation_apply,
        rotationMatrix, hperpOne]
  · fin_cases j
    · simp [LinearMap.toMatrix_apply, rotation, Orientation.rotation_apply,
        rotationMatrix, hperpZero]
    · simp [LinearMap.toMatrix_apply, rotation, Orientation.rotation_apply,
        rotationMatrix, hperpOne]

/-- Matrix-vector multiplication by `rotationMatrix` agrees with the bundled rotation. -/
theorem rotationMatrix_mulVec (theta : Real.Angle) (x : EuclideanSpace ℝ (Fin 2)) :
    rotationMatrix theta *ᵥ EuclideanSpace.equiv (Fin 2) ℝ x =
      EuclideanSpace.equiv (Fin 2) ℝ (rotation theta x) := by
  -- Matrix multiplication is the coordinate form of applying the represented linear map.
  rw [← toMatrix_rotation]
  exact LinearMap.toMatrix_mulVec_repr
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (rotation theta).toLinearMap x

/-- The explicit rotation matrix has determinant one. -/
theorem det_rotationMatrix (theta : Real.Angle) :
    (rotationMatrix theta).det = 1 := by
  -- Determinants agree with those of the represented rotation.
  rw [← toMatrix_rotation, LinearMap.det_toMatrix]
  exact orientation.det_rotation theta

/-- The matrix whose columns are a vector and its positively oriented perpendicular. -/
@[expose] def frame (e : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i ↦ ![e i, perp e i]

/-- The first column of the canonical oriented frame is its defining vector. -/
theorem frame_apply_zero (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    frame u i 0 = u i := rfl

/-- The second column of the canonical oriented frame is the positive perpendicular. -/
theorem frame_apply_one (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    frame u i 1 = perp u i := rfl

/-- Frame coordinates reconstruct the corresponding linear combination of `e` and `perp e`. -/
theorem frame_mulVec (e : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    frame e *ᵥ ![a, b] =
      EuclideanSpace.equiv (Fin 2) ℝ (a • e + b • perp e) := by
  -- Expand the two rows of the frame and the two coordinates of the vector sum.
  ext i
  fin_cases i
  · simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_two, perp_apply]
    ring
  · simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_two, perp_apply]
    ring

/-- The frame `(e, perp e)` is positively oriented orthonormal exactly when
`e` is a unit vector. -/
theorem frame_mem_specialOrthogonalGroup_iff (e : EuclideanSpace ℝ (Fin 2)) :
    frame e ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ↔ ‖e‖ = 1 := by
  have hnorm := EuclideanSpace.real_norm_sq_eq e
  rw [Fin.sum_univ_two] at hnorm
  have hcoord : e 0 ^ 2 + e 1 ^ 2 = 1 ↔ ‖e‖ = 1 := by
    constructor
    · intro h
      nlinarith [norm_nonneg e]
    · intro h
      rw [h] at hnorm
      nlinarith
  -- The two-dimensional criterion reduces membership to the squared coordinate norm.
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  simpa [frame, perp_apply] using hcoord

/-- A unit frame is the rotation matrix of the oriented angle from the first
standard basis vector. -/
theorem frame_eq_rotationMatrix_oangle (e : EuclideanSpace ℝ (Fin 2)) (he : ‖e‖ = 1) :
    frame e = rotationMatrix
      (orientation.oangle (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) e) := by
  -- The oriented-angle rotation carries the first standard unit vector to `e`.
  have hnorm :
      ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = ‖e‖ := by
    rw [he]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have hrotation :
      rotation (orientation.oangle (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) e)
          (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = e :=
    (orientation.rotation_oangle_eq_iff_norm_eq
      (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) e).2 hnorm
  have hperp :
      orientation.rightAngleRotation
          (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) =
        (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) := by
    rw [← perp]
    simpa using perp_apply (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
  have hzero := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hrotation
  have hone := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hrotation
  simp [rotation, Orientation.rotation_apply, hperp] at hzero hone
  -- These two coordinate identities identify all four matrix entries.
  ext i j
  fin_cases i
  · fin_cases j
    · simpa [frame, rotationMatrix] using hzero.symm
    · simpa [frame, rotationMatrix, perp_apply] using congrArg Neg.neg hone.symm
  · fin_cases j
    · simpa [frame, rotationMatrix] using hone.symm
    · simpa [frame, rotationMatrix, perp_apply] using hzero.symm

open scoped BigOperators

/-- The counterclockwise quarter-turn sends planar coordinates `(x₀, x₁)` to `(-x₁, x₀)`. -/
@[expose] def quarterTurnCoords : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun x => ![-x 1, x 0]

/-- The planar quarter-turn distributes over vector addition. -/
lemma quarterTurnCoords_add
    (x y : Fin 2 → ℝ) :
    quarterTurnCoords (x + y) =
      quarterTurnCoords x + quarterTurnCoords y := by
  -- Expanding both coordinates shows that the quarter-turn distributes over vector addition.
  ext i
  fin_cases i
  · simp [quarterTurnCoords]
    ring
  · simp [quarterTurnCoords]

/-- The planar quarter-turn commutes with scalar multiplication. -/
lemma quarterTurnCoords_smul
    (c : ℝ) (x : Fin 2 → ℝ) :
    quarterTurnCoords (c • x) =
      c • quarterTurnCoords x := by
  -- Coordinatewise expansion reduces the claim to elementary real algebra.
  ext i
  fin_cases i
  · simp [quarterTurnCoords, smul_eq_mul]
  · simp [quarterTurnCoords, smul_eq_mul]

/-- The quarter-turn packaged as a linear map on `R^2`. -/
@[expose] def quarterTurnLinearMap : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  quarterTurnMatrix.mulVecLin

/-- The coordinate linear map of the quarter-turn matrix acts by `(x₀, x₁) ↦ (-x₁, x₀)`. -/
theorem quarterTurnLinearMap_apply (x : Fin 2 → ℝ) :
    quarterTurnLinearMap x = quarterTurnCoords x := by
  rw [quarterTurnLinearMap, Matrix.mulVecLin_apply]
  ext i
  fin_cases i <;> simp [quarterTurnCoords, quarterTurnMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- The quarter-turn is skew with respect to the Euclidean dot product,
so every vector is orthogonal to its image. -/
lemma dotProduct_quarterTurnCoords_self
    (x : Fin 2 → ℝ) :
    dotProduct x (quarterTurnCoords x) = 0 := by
  -- Expanding the two coordinates leaves the alternating bilinear form `-x0*x1 + x1*x0`.
  simp [quarterTurnCoords, dotProduct]
  ring

/-- Project a vector in `R^(2+m)` onto its first two coordinates. -/
private def frontCoordinates (m : ℕ) :
    (Fin (2 + m) → ℝ) → (Fin 2 → ℝ) :=
  fun x i => x (Fin.castAdd m i)

/-- Embed a vector in `R^2` into `R^(2+m)` by zero-extension. -/
private def extendByZero (m : ℕ) :
    (Fin 2 → ℝ) → (Fin (2 + m) → ℝ) :=
  fun x => Fin.append x 0

/-- Projecting after zero-extension recovers the original planar vector.
-/
private lemma frontCoordinates_extendByZero
    (m : ℕ) (x : Fin 2 → ℝ) :
    frontCoordinates m
        (extendByZero m x) = x := by
  -- The first two coordinates of the appended vector are exactly the original entries.
  ext i
  simp [frontCoordinates, extendByZero]

/-- Rotate the first two coordinates and kill the remaining ones. -/
def stabilizedQuarterTurn (m : ℕ) :
    (Fin (2 + m) → ℝ) → (Fin (2 + m) → ℝ) :=
  fun x =>
    extendByZero m
      (quarterTurnCoords
        (frontCoordinates m x))

/-- The stabilized quarter-turn agrees with zero-extension of the
planar quarter-turn on vectors supported in the first two coordinates. -/
lemma stabilizedQuarterTurn_appendZero
    (m : ℕ) (x : Fin 2 → ℝ) :
    stabilizedQuarterTurn m
        (Fin.append x (0 : Fin m → ℝ)) =
      Fin.append (quarterTurnCoords x) (0 : Fin m → ℝ) := by
  -- The front projection removes the zero tail, so only the original planar vector remains.
  change extendByZero m (quarterTurnCoords (frontCoordinates m (extendByZero m x))) = _
  rw [frontCoordinates_extendByZero, extendByZero]

/-- The stabilized quarter-turn is additive in every ambient dimension.
-/
lemma stabilizedQuarterTurn_add
    (m : ℕ) (x y : Fin (2 + m) → ℝ) :
    stabilizedQuarterTurn m (x + y) =
      stabilizedQuarterTurn m x +
        stabilizedQuarterTurn m y := by
  -- The first two coordinates behave like the planar quarter-turn, and the tail stays zero.
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    fin_cases j
    · simp [stabilizedQuarterTurn,
        extendByZero, frontCoordinates,
        quarterTurnCoords]
      ring
    · simp [stabilizedQuarterTurn,
        extendByZero, frontCoordinates,
        quarterTurnCoords]
  · intro j
    simp [stabilizedQuarterTurn,
      extendByZero]

/-- The stabilized quarter-turn commutes with scalar multiplication. -/
lemma stabilizedQuarterTurn_smul
    (m : ℕ) (c : ℝ) (x : Fin (2 + m) → ℝ) :
    stabilizedQuarterTurn m (c • x) =
      c • stabilizedQuarterTurn m x := by
  -- Again only the planar block is active; the appended coordinates remain zero.
  ext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    fin_cases j
    · simp [stabilizedQuarterTurn,
        extendByZero, frontCoordinates,
        quarterTurnCoords, smul_eq_mul]
    · simp [stabilizedQuarterTurn,
        extendByZero, frontCoordinates,
        quarterTurnCoords, smul_eq_mul]
  · intro j
    simp [stabilizedQuarterTurn,
      extendByZero, smul_eq_mul]

/-- The stabilized quarter-turn packaged as a linear map on `R^(2+m)`.
-/
@[expose] def stabilizedQuarterTurnLinearMap (m : ℕ) :
    (Fin (2 + m) → ℝ) →ₗ[ℝ] (Fin (2 + m) → ℝ) :=
  { toFun := stabilizedQuarterTurn m
    map_add' := stabilizedQuarterTurn_add m
    map_smul' := stabilizedQuarterTurn_smul m }

/-- The stabilized linear endomorphism rotates the first two coordinates and appends a zero tail. -/
theorem stabilizedQuarterTurnLinearMap_apply (m : ℕ) (x : Fin (2 + m) → ℝ) :
    stabilizedQuarterTurnLinearMap m x =
      Fin.append (quarterTurnCoords (fun i => x (Fin.castAdd m i))) (0 : Fin m → ℝ) := by
  unfold stabilizedQuarterTurnLinearMap stabilizedQuarterTurn extendByZero frontCoordinates
  rfl

/-- The stabilized quarter-turn remains additive with respect to
subtraction. -/
lemma stabilizedQuarterTurn_sub
    (m : ℕ) (x y : Fin (2 + m) → ℝ) :
    stabilizedQuarterTurn m (x - y) =
      stabilizedQuarterTurn m x -
        stabilizedQuarterTurn m y := by
  exact map_sub (stabilizedQuarterTurnLinearMap m) x y

/-- Every vector is orthogonal to its stabilized quarter-turn image in
`R^(2+m)`. -/
lemma dotProduct_stabilizedQuarterTurn_self
    (m : ℕ) (x : Fin (2 + m) → ℝ) :
    dotProduct x (stabilizedQuarterTurn m x) = 0 := by
  -- Decompose the ambient dot product into the first two coordinates and the vanishing tail.
  rw [dotProduct, Fin.sum_univ_add]
  have hfront :
      (∑ i : Fin 2,
          x (Fin.castAdd m i) *
            stabilizedQuarterTurn m x (Fin.castAdd m i)) =
        dotProduct (frontCoordinates m x)
          (quarterTurnCoords
            (frontCoordinates m x)) := by
    -- On the planar block this is exactly the original quarter-turn pairing.
    simp [stabilizedQuarterTurn,
      extendByZero, frontCoordinates, dotProduct]
  have htail :
      (∑ i : Fin m,
          x (Fin.natAdd 2 i) *
            stabilizedQuarterTurn m x (Fin.natAdd 2 i)) = 0 := by
    -- All tail coordinates of the stabilized quarter-turn vanish by construction.
    simp [stabilizedQuarterTurn,
      extendByZero]
  rw [hfront, htail, add_zero]
  exact
    dotProduct_quarterTurnCoords_self
      (frontCoordinates m x)

end EuclideanPlane
