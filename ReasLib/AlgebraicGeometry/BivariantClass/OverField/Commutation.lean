/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.OverField
public import ReasLib.AlgebraicGeometry.BivariantClass.Commutation

/-!
# Bivariant class imports over a field

This module re-exports the field-specific setting for bivariant classes and the
general bivariant commutation interface. The field-specific imports cover
cartesian squares over a field, fundamental classes in Chow groups, and exterior
products.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

end AlgebraicGeometry.BivariantClass
