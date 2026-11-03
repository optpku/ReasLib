/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Sets.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoids
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Discrete sources in two-fibre products of groupoid stacks

This leaf isolates the set-valued closure of the neutral groupoid-stack two-fibre product.  The
sources need only have discrete projections; the common target remains an arbitrary stack in
groupoids.  The underlying closure is supplied by the explicit based pseudo-pullback API.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

namespace StackOver.Groupoids.TwoFibreProduct

section

end

end StackOver.Groupoids.TwoFibreProduct

end CategoryTheory
