/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Fibered.Closure
public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Bilimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-fibre products of fibred categories over a base

This leaf owns the application-facing carrier, projections, comparison isomorphism, and
pseudo-pullback cone.  The generic `LocallyInduced.TwoFibreProduct` construction remains the
underlying data owner.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.TwoFibreProduct

variable {X Y S :
  FiberedCategoryOver.{u, v, max w (max u (max v vB)), max v vB} C}

end FiberedCategoryOver.TwoFibreProduct

end CategoryTheory
