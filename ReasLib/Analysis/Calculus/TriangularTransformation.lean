module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Fin.Tuple.Basic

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

end TriangularTransformation

end EuclideanSpace
