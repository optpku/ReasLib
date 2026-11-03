/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.Setoids.ToSetoidsFiber
public import ReasLib.CategoryTheory.Fibered.Stack.InSetoidsOver.Basic
import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Restriction

/-!
# Stacks in sets over a site

This file defines the bundled object layer for stacks in sets: the full-subcategory owner, its
canonical forgetful views, and constructors from set-fibred categories and projections.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Sets

variable {J : GrothendieckTopology C}

namespace mk

end mk

namespace ofProjection

end ofProjection

end StackOver.Sets

end CategoryTheory
