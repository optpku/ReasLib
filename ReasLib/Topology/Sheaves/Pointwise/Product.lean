/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Sheaves.SheafOfFunctions
public import ReasLib.CategoryTheory.Functor.Algebraic.Basic
public import ReasLib.Topology.Category.TopCat.Concrete

/-!
# Pointwise product presheaves

This file constructs the `C`-valued presheaf whose sections over an open `U` are the categorical
product of a family `A : X → C` over the points of `U`. For a category of algebraic structures,
its underlying type-valued presheaf is the usual dependent-function sheaf.

## API under `TopCat.Presheaf.PointwiseProduct`

- `presheaf A` — the product presheaf
- `forgetComponentIso` — identifies underlying type with dependent functions
- `forgetIso` — identifies underlying presheaf with `presheafToTypes`
- `isSheaf` — the product presheaf is a sheaf
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u v w

namespace TopCat.Presheaf.PointwiseProduct

section Core

variable {X : TopCat.{u}} {C : Type v} [Category.{w} C] [HasProducts.{u} C]

end Core

section Forget

variable {X : TopCat.{w}} {C : Type v} [Category.{w} C]
variable (F : C ⥤ Type w) [IsAlgebraicStructure C F]

end Forget

section TopCat

variable {X : TopCat.{u}}

end TopCat

end TopCat.Presheaf.PointwiseProduct

end

end
