/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.OverField.Commutation
public import ReasLib.AlgebraicGeometry.Scheme.OverField.ProductMap

/-!
# Background for cap products on exterior products over a field

This module brings together bivariant commutation for schemes over a field
and maps between their products. These imports give the setting for
comparing cap operations on a product with operations on its factors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

variable {k : Type u} [Field k]

end AlgebraicGeometry.ChowGroup
