/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Determinant
public import ReasLib.LinearAlgebra.Matrix.BlockTriangular

/-! # Determinants on products of finite free modules -/

public section

namespace LinearMap

open Module

/-- If the first coordinate factors through the first projection, the determinant
is the product of the determinant there and the determinant on its kernel. -/
theorem det_prod_of_fst {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    [AddCommGroup W] [Module R W] [Module.Free R W] [Module.Finite R W]
    {T : End R (V × W)} (A : End R V) (h : ∀ v, (T v).1 = A v.1) :
    T.det = A.det * (snd R V W ∘ₗ T ∘ₗ inr R V W).det := by
  classical
  let b := Free.chooseBasis R V
  let c := Free.chooseBasis R W
  rw [← det_toMatrix (b.prod c), ← det_toMatrix b, ← det_toMatrix c]
  apply Matrix.det_of_block_triangular _ (Equiv.refl _)
  · intro i j
    simp [toMatrix_apply, h]
  · intro i j
    simp [toMatrix_apply, h]
  · intro i j
    simp [toMatrix_apply]

end LinearMap
