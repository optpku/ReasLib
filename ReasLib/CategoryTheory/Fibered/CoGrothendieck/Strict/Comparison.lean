/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Strict.SplitCleavage
public import ReasLib.CategoryTheory.Fibered.Split.Transport
import Mathlib.Tactic.CrossRefAttribute

/-!
# Strict co-Grothendieck comparison

This leaf constructs the strict comparison from explicit `SplitCleavage` data, its inverse, and
the stable object/map computation API in the total category and over the base.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

namespace Functor.SplitCleavage

variable {p : S ⥤ C}

section ComparisonImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

end Implementation

end ComparisonImplementation

end Functor.SplitCleavage

end CategoryTheory
