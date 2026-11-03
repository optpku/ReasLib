/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.IsAlgClosed.Embeddings
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.Field
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField.RationalPoint

/-!
# Field-valued points of restricted groupoid schemes

This module lifts arrow points of a groupoid scheme after restriction to an algebraically closed
field extension.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.GroupoidScheme

open Scheme.Hom.ResidueField

end AlgebraicGeometry.GroupoidScheme
