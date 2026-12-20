/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.PointwiseRegular
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PointsOver
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.Closure
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.GenericPoints

/-!
# Geometric reducedness from normalization fibers

This leaf packages the separability condition on the residue fields in a
normalization fiber and its dimension-one geometric reducedness consequences.
The condition is independent of a particular curve or delta-invariant
application.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField.Normalization

variable {k : Type u} [Field k]

namespace FiberResidues

/-- The residue fields in the normalization fiber above `x` are separable over
the base field. -/
def separableAt
    (X : SchemeOverField k) [LocallyAlgebraic X] (x : X.left) : Prop :=
  ∀ xν : X.left.normalizationTo.pointsOver x,
    Scheme.Hom.ResidueField.IsSeparableOverSpec
      (X.left.normalizationTo ≫ X.hom) xν

end FiberResidues

end AlgebraicGeometry.SchemeOverField.Normalization
