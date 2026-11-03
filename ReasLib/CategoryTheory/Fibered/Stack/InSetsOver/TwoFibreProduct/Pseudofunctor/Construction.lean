/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver.TwoFibreProduct.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.TwoFibreProduct.Pseudofunctor.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-fibre products as a pseudofunctor on stacks in sets

The construction forgets a bundled cospan componentwise to stacks in setoids, applies their
canonical two-fibre-product pseudofunctor, and lifts the result through the full subbicategory
selected by strict discrete fibrations.
-/

@[expose] public section

noncomputable section

universe u v w vB

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Sets.TwoFibreProduct

variable (J : GrothendieckTopology C)

end StackOver.Sets.TwoFibreProduct

end CategoryTheory
