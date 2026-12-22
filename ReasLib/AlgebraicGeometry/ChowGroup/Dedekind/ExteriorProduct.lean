/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.Topology.Specialization.Dimension
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.LocalRingProperty.Basic

/-!
# Exterior products over locally Dedekind schemes

This file constructs the pointwise, cycle-level, degreewise Chow, and total exterior
products over a locally Dedekind base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Set

noncomputable section

universe u

namespace AlgebraicGeometry

namespace CycleGroup.Dedekind.ExteriorProduct

/-- The ideal cutting out the product of the reduced closures of two points over a
locally Dedekind base. -/
noncomputable def pointProductIdeal
    {S : Scheme.{u}} (X Y : Over S) (x : X.left) (y : Y.left) :
    (X ⨯ Y).left.IdealSheafData :=
  ((Scheme.PointClosure.reducedStructure x).ideal.comap
      ((Limits.prod.fst : X ⨯ Y ⟶ X)).left) ⊔
    ((Scheme.PointClosure.reducedStructure y).ideal.comap
      ((Limits.prod.snd : X ⨯ Y ⟶ Y)).left)

/-- The product-point ideal is the sum of the pullbacks of the two reduced
point-closure ideals. -/
theorem pointProductIdeal_def
    {S : Scheme.{u}} (X Y : Over S) (x : X.left) (y : Y.left) :
    pointProductIdeal X Y x y =
      ((Scheme.PointClosure.reducedStructure x).ideal.comap
          ((Limits.prod.fst : X ⨯ Y ⟶ X)).left) ⊔
        ((Scheme.PointClosure.reducedStructure y).ideal.comap
          ((Limits.prod.snd : X ⨯ Y ⟶ Y)).left) := rfl

end CycleGroup.Dedekind.ExteriorProduct

namespace ChowGroup.Dedekind.ExteriorProduct

end ChowGroup.Dedekind.ExteriorProduct

namespace ChowGroup.Dedekind

namespace Total

end Total

end ChowGroup.Dedekind

end AlgebraicGeometry
