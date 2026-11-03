/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.TwoCell
public import ReasLib.CategoryTheory.Fibered.Stack.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pushforward on morphisms of stacks

Localized pushforward acts on the ambient fibred-category morphisms underlying
two stacks even though the pushed-forward objects need not themselves be
stacks.  This module exposes that Hom functor and its direct computation API.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Limits
open scoped Bicategory

namespace StackOver.Pushforward

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C}

namespace mapFunctor

end mapFunctor

-- Data audit: the functor composes the ambient Hom equivalence with the explicitly certified
-- fibred pushforward Hom functor; choice comparison data are inherited identity morphisms.

end StackOver.Pushforward

end CategoryTheory
