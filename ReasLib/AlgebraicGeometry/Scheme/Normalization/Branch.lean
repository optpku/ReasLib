/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.ENat
public import ReasLib.AlgebraicGeometry.Scheme.Branch
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Coproduct.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PointsOver

/-!
# Branch numbers through normalization fibers

This leaf relates branch counts at a scheme point to the point fiber of its
generic-point normalization.  The general point-fiber and residue-field API
is owned by `Scheme.Hom.PointsOver`.
-/

@[expose] public section

open AlgebraicGeometry
open scoped BigOperators

universe u v

noncomputable section

namespace AlgebraicGeometry.Scheme.Normalization

variable {X : Scheme.{u}} [HasFiniteIrreducibleComponentsOnCompactOpens X]

end AlgebraicGeometry.Scheme.Normalization
