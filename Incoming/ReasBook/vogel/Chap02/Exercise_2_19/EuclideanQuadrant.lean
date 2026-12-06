/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Geometry.Manifold.Instances.Real
public import ReasLib.Analysis.Order.NonnegativeOrthant

/- vogel | Chap02.Exercise_2_19 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Exercise_2_19.EuclideanQuadrant
The nonnegative orthant in `EuclideanSpace ℝ (Fin n)` is closed.
-/
#check (EuclideanQuadrant.isClosed_nonnegativeOrthant :
  ∀ n : ℕ, IsClosed {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 ≤ x i})
