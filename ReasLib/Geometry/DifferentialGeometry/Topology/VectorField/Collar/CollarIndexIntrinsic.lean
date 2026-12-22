/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.VectorField.Collar.CollarIndex
import ReasLib.Geometry.DifferentialGeometry.Topology.VectorField.IndexModel

set_option autoImplicit false
open scoped Manifold
noncomputable section
namespace DifferentialGeometry.VectorField
variable {d : ℕ}

theorem HasContinuousIsolatedZero.euclideanCollarExtension
    {T : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {b : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} {t : ℝ}
    (hT : HasContinuousIsolatedZero 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) T x)
    (hb : ContDiffAt ℝ 1 b x) (hb0 : b x ≠ 0)
    (hz : collarExtension (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))))
      T b collarTransition (x, t) = 0) :
    HasContinuousIsolatedZero 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 2)))
      (euclideanCollarExtension T b collarTransition)
      (DifferentialGeometry.LocalDegree.euclideanProductPoint d x t) :=
  hasContinuousIsolatedZero_modelSpace_iff.mpr
    (isolatedZero_euclideanCollarExtension (hasContinuousIsolatedZero_modelSpace_iff.mp hT) hb hb0 hz)

theorem index_euclideanCollarExtension
    {T : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1))}
    {b : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} {t : ℝ}
    (hT : HasContinuousIsolatedZero 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) T x)
    (hb : ContDiffAt ℝ 1 b x) (hb0 : b x ≠ 0)
    (hz : collarExtension (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))))
      T b collarTransition (x, t) = 0) :
    index 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 2)))
        (euclideanCollarExtension T b collarTransition)
        (DifferentialGeometry.LocalDegree.euclideanProductPoint d x t)
        (hT.euclideanCollarExtension hb hb0 hz) =
      index 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) T x hT := by
  rw [index_model_eq_localDegree, index_model_eq_localDegree]
  exact euclideanLocalDegree_collarExtension (hasContinuousIsolatedZero_modelSpace_iff.mp hT) hb hb0 hz

end DifferentialGeometry.VectorField
