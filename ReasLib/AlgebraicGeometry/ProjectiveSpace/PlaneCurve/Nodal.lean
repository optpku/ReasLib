/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.PlaneCurve.CanonicalDivisor
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.FieldPoint
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying

/-!
# Split nodes on normalized plane curves

The standard split-node expansion determines two valuation-characterized branches
on the normalization. The canonical differential has simple poles on these
branches, yielding the nodal canonical-divisor degree and genus formulas.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
open MvPolynomial

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.PlaneCurve

/-- Homogeneous coordinates `(1 : 0 : 0)` of the node in `P^2`. -/
def nodeCoords (k : Type u) [Field k] : Fin 3 → k := ![1, 0, 0]

/-- `nodeCoords k` is the coordinate tuple `![1, 0, 0]`. -/
theorem nodeCoords_spec (k : Type u) [Field k] : nodeCoords k = ![1, 0, 0] := rfl

/-- The node coordinate tuple is nonzero. -/
theorem nodeCoords_ne_zero (k : Type u) [Field k] : nodeCoords k ≠ 0 := by
  intro h
  exact one_ne_zero (congrFun h 0)

/-- The point `P = (1 : 0 : 0)` of `P^2`, as the image of the closed point of `Spec k`. -/
def planeNodePoint (k : Type u) [Field k] : ProjectiveSpace.scheme k 2 :=
  (ProjectiveSpace.homOf (RingHom.id k)
      (mt (congrArg (fun v : Fin 3 → k ↦ v 0)) one_ne_zero :
        nodeCoords k ≠ 0)).base
    (IsLocalRing.closedPoint k)

/-- `planeNodePoint k` is the image of the closed point of `Spec k` under the morphism
attached to `nodeCoords k`. -/
theorem planeNodePoint_spec (k : Type u) [Field k] :
    planeNodePoint k =
      (ProjectiveSpace.homOf (RingHom.id k) (nodeCoords_ne_zero k)).base
        (IsLocalRing.closedPoint k) := rfl

/-- The affine expansion `f = xy +` higher-order terms at the origin of the `X 0 ≠ 0`
chart: vanishing of degrees `0` and `1`, with quadratic part `X 0 * X 1`. -/
def IsNodeExpansion {k : Type u} [Field k] (F : MvPolynomial (Fin 3) k) : Prop :=
  homogeneousComponent 0 (affineEquation F) = 0 ∧
    homogeneousComponent 1 (affineEquation F) = 0 ∧
    homogeneousComponent 2 (affineEquation F) = X (0 : Fin 2) * X 1

/-- Unfold `IsNodeExpansion` into the three homogeneous-component identities. -/
theorem isNodeExpansion_iff {k : Type u} [Field k] (F : MvPolynomial (Fin 3) k) :
    IsNodeExpansion F ↔
      homogeneousComponent 0 (affineEquation F) = 0 ∧
        homogeneousComponent 1 (affineEquation F) = 0 ∧
        homogeneousComponent 2 (affineEquation F) = X (0 : Fin 2) * X 1 := Iff.rfl

end AlgebraicGeometry.ProjectiveSpace.PlaneCurve
