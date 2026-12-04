/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.Nodal
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Branch
public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.Stalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Conormal
public import ReasLib.FieldTheory.Separable.Generated
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Local algebra for nodal schemes over a field

This module brings together the definitions of nodes and ordinary double points
with tools for normalization and branches after field extension. It re-exports
Fitting ideals of stalks, relative differentials, depth, and the map from the
symmetric algebra of a conormal module to the associated graded ring.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open IsLocalRing
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
