/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.InnerProductSpace.OrientationPath
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Paths between matrices of positive determinant

Pass through the continuous linear maps on Euclidean space. The comparison
of determinants works over either the real or the complex numbers.
-/

public section

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

theorem det_toEuclideanCLM_symm (A : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι) :
    ((toEuclideanCLM (n := ι) (𝕜 := 𝕜)).symm A).det = A.det := by
  rw [ContinuousLinearMap.det]
  change (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun ι 𝕜) A.toLinearMap).det = _
  rw [LinearMap.toMatrixOrthonormal_apply]
  exact LinearMap.det_toMatrix _ _

theorem det_toEuclideanCLM (A : Matrix ι ι 𝕜) : ((toEuclideanCLM (n := ι) (𝕜 := 𝕜)) A).det = A.det := by
  rw [← det_toEuclideanCLM_symm, StarAlgEquiv.symm_apply_apply]

theorem joinedIn_det_pos {A B : Matrix ι ι ℝ} (ha : 0 < A.det) (hb : 0 < B.det) :
    JoinedIn {M : Matrix ι ι ℝ | 0 < M.det} A B := by
  let e := toEuclideanCLM (n := ι) (𝕜 := ℝ)
  have hc : Continuous e.symm := e.symm.toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have h := ContinuousLinearMap.joinedIn_det_pos
    (show 0 < (e A).det from (det_toEuclideanCLM A).symm ▸ ha)
    (show 0 < (e B).det from (det_toEuclideanCLM B).symm ▸ hb)
  rw [← e.symm_apply_apply A, ← e.symm_apply_apply B]
  refine (h.map hc.continuousOn).mono ?_
  rintro _ ⟨L, hL, rfl⟩
  exact (show 0 < L.det from hL).trans_eq (det_toEuclideanCLM_symm L).symm

theorem isPathConnected_det_pos :
    IsPathConnected {A : Matrix ι ι ℝ | 0 < A.det} :=
  ⟨1, by simp, fun _ h => joinedIn_det_pos (by simp) h⟩

end Matrix
