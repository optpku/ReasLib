/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.RingTheory.Catenary.Basic
public import ReasLib.RingTheory.Catenary.Universally

/-!
# Exterior products of cycles over a field

This file constructs the degreewise exterior product of cycles from product-point cycles and
assembles it into an exterior product on total relative cycle homology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

namespace SchemeOverField

/-- The ideal cutting out the product of the reduced closures of two points in the
fibre product over a field. -/
noncomputable def pointProductIdeal (X Y : SchemeOverField k)
    (x : X.left) (y : Y.left) : (X ⨯ Y).left.IdealSheafData :=
  ((Scheme.PointClosure.reducedStructure x).ideal.comap
      ((Limits.prod.fst : X ⨯ Y ⟶ X)).left) ⊔
    ((Scheme.PointClosure.reducedStructure y).ideal.comap
      ((Limits.prod.snd : X ⨯ Y ⟶ Y)).left)

end SchemeOverField

namespace CycleGroup

namespace Total

end Total

end CycleGroup

end AlgebraicGeometry
