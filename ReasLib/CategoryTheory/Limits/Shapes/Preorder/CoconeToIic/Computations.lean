/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.Shapes.Preorder.CoconeToIic.Basic
public import ReasLib.Order.Interval.Set.IioIic

/-!
# Computations for closed preorder cocone extensions

This file exposes object, morphism, and strict-restriction comparisons for
`Limits.Cocone.toIic`.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Limits.Cocone

open Category

variable {C : Type u} [Category.{v} C]
variable {I : Type w} [Preorder I]
variable {j : I} {F : Set.Iio j ⥤ C}

namespace toIic

namespace objIso

end objIso

namespace restriction

end restriction

namespace restrictionIso

end restrictionIso

namespace restrictionIso

end restrictionIso

end toIic

end CategoryTheory.Limits.Cocone
