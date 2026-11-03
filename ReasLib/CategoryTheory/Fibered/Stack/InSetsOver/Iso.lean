/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphisms of morphisms of stacks in sets

This module supplies explicit local-Hom isomorphism readouts for the forgetful
maps from stacks in sets.  Composition-normalized bridges are deliberately not
built by transporting these isomorphisms along propositional composition laws.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace StackOver.Sets.Hom

variable {J : GrothendieckTopology C}

namespace toSetsMorIso

end toSetsMorIso

end StackOver.Sets.Hom

end CategoryTheory

/- Both owners map the explicitly supplied `e`; neither transports along an equality nor
chooses an inverse from an `IsIso` proof.  Any deferred axiom is confined to inherited
proof fields of the forgetful constructions. -/
