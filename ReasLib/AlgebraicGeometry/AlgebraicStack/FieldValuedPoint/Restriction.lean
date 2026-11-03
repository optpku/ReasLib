/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.FieldValuedPoint
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Restriction of field-valued points along field extensions

A field extension induces a morphism of spectra over the base scheme and a
field-valued point obtained by precomposition. The induced point factors
through the original point and remains locally of finite type for a finite
extension of a field locally of finite type over the base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.FieldValuedPoint

variable {S : Scheme.{u}} {X : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack.FieldValuedPoint

