/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# A Gauss–Newton Hessian approximation

At a fixed parameter, each direction acts on the solved state through the
operator-valued derivative. The Hessian approximation is a bilinear form that pairs
these state-space actions with a supplied linear weight, which can represent the
inverse square of the state operator. The matrix formula evaluates these pairings
on the standard Euclidean basis.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 6.
-/

@[expose] public section

noncomputable section

namespace GaussNewton

universe u

variable {n : ℕ}
variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The continuous linear directional action `v ↦ ((dA q) v) (solve q)` evaluates
the supplied operator-valued parameter derivative at the solved state `solve q`. -/
def directionalAction (solve : EuclideanSpace ℝ (Fin n) → U)
    (dA : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] U →L[ℝ] U)
    (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] U :=
  (ContinuousLinearMap.apply ℝ U (solve q)).comp (dA q)

/-- In direction `v`, the directional action applies the operator `(dA q) v`
to the solved state `solve q`. -/
@[simp] theorem directionalAction_apply (solve : EuclideanSpace ℝ (Fin n) → U)
    (dA : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] U →L[ℝ] U)
    (q v : EuclideanSpace ℝ (Fin n)) :
    directionalAction solve dA q v = ((dA q) v) (solve q) := by
  simp [directionalAction]

/-- The Gauss-Newton Hessian approximation pairs the directional action on the
second argument with the weighted directional action on the first. The input
endomorphism `AinvSq q` is the weight, used to represent the inverse-square
action `A(q)⁻²` in applications. The construction accepts any such endomorphism. -/
def hessianBilin (solve : EuclideanSpace ℝ (Fin n) → U)
    (dA : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] U →L[ℝ] U)
    (AinvSq : EuclideanSpace ℝ (Fin n) → U →L[ℝ] U)
    (q : EuclideanSpace ℝ (Fin n)) :
    LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) :=
  (innerₛₗ ℝ).flip.compl₁₂
    ((AinvSq q).comp (directionalAction solve dA q)).toLinearMap
    (directionalAction solve dA q).toLinearMap

/-- On parameter directions `v` and `w`, the Gauss-Newton bilinear form is the
state-space inner product of `((dA q) w) (solve q)` with the image of
`((dA q) v) (solve q)` under the supplied weight `AinvSq q`. -/
theorem hessianBilin_apply (solve : EuclideanSpace ℝ (Fin n) → U)
    (dA : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] U →L[ℝ] U)
    (AinvSq : EuclideanSpace ℝ (Fin n) → U →L[ℝ] U)
    (q v w : EuclideanSpace ℝ (Fin n)) :
    hessianBilin solve dA AinvSq q v w =
      inner ℝ (((dA q) w) (solve q)) ((AinvSq q) (((dA q) v) (solve q))) := by
  simp [hessianBilin]

/-- In the standard Euclidean basis, the `(i, j)` entry of the Gauss-Newton
Hessian approximation pairs the state action in direction `e_j` with the
state action in direction `e_i` weighted by `AinvSq q`. -/
theorem hessianBilin_toMatrix_apply (solve : EuclideanSpace ℝ (Fin n) → U)
    (dA : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] U →L[ℝ] U)
    (AinvSq : EuclideanSpace ℝ (Fin n) → U →L[ℝ] U)
    (q : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    LinearMap.BilinForm.toMatrix ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
        (hessianBilin solve dA AinvSq q) i j =
      inner ℝ (((dA q) (EuclideanSpace.single j (1 : ℝ))) (solve q))
        ((AinvSq q) (((dA q) (EuclideanSpace.single i (1 : ℝ))) (solve q))) := by
  rw [LinearMap.BilinForm.toMatrix_apply, hessianBilin_apply]
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

end GaussNewton
