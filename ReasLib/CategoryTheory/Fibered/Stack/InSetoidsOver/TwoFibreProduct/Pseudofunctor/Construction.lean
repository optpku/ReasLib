/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.TwoFibreProduct.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.TwoFibreProduct.Pseudofunctor.Construction
import Mathlib.Tactic.CrossRefAttribute
/-!
# Two-fibre products as a pseudofunctor on stacks in setoids

The construction forgets a bundled cospan of setoid stacks componentwise to groupoid stacks,
applies the existing groupoid-stack two-fibre-product pseudofunctor, and lifts the result through
the full subbicategory selected by the thin-fibre condition. Thus all action and coherence data
ultimately come from the neutral locally induced two-fibre-product pseudofunctor.
-/

@[expose] public section

noncomputable section

universe u v w vB

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Setoids.TwoFibreProduct

variable (J : GrothendieckTopology C)

end StackOver.Setoids.TwoFibreProduct

end CategoryTheory
