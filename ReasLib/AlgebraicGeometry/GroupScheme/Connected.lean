/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Group.ResidueField
public import ReasLib.AlgebraicGeometry.GroupScheme.IrreducibleComponent.Subgroup
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Jacobson
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Connected
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Connected.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.RationalPoint
public import ReasLib.FieldTheory.IsAlgClosed.Cardinality

/-!
# Connected group schemes over fields

This file relates connectedness, geometric connectedness, and irreducibility for group schemes
over fields.
-/

@[expose] public section

open CategoryTheory
open MonoidalCategory MonObj CartesianMonoidalCategory

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k]

end AlgebraicGeometry.GroupScheme
