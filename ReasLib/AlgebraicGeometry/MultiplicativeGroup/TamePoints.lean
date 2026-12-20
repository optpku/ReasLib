/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup.TameFiber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Point
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Group.Conj

/-! Actual positive-degree closed points and geometric Frobenius on their tame fibers. -/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
noncomputable section
universe u

namespace MultiplicativeGroupTame
variable (k : Type u) [Field k]

def overField : SchemeOverField k := Over.mk (structureMap k)

/-- These are the actual closed points, indexed by their residue-field degree. -/
def points (d : ℕ+) :=
  {x : closedPoints (overField k).left // (overField k).hom.residueDegree x.val = d.val}

/-- The canonical geometric point at x comes from its own residue field. -/
def pointOver (x : closedPoints (overField k).left) : GeometricPoint (space k) :=
  let fromResidueField (X : Scheme.{u}) (y : X) : GeometricPoint X :=
    GeometricPoint.of (AlgebraicClosure (X.residueField y))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (X.residueField y) (AlgebraicClosure (X.residueField y)))) ≫
        X.fromSpecResidueField y)
  fromResidueField (space k) x.val

variable [Finite k]

end MultiplicativeGroupTame
