/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Types

/-!
# The site of types

This module re-exports the Grothendieck topology on types in which covering sieves
are jointly surjective, together with its identification as the canonical topology.
It also exports the Yoneda equivalence between types and sheaves of types on this
site, whose inverse evaluates a sheaf at the singleton type.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u

@[expose] public section

namespace CategoryTheory.TypesFullSubsite

end CategoryTheory.TypesFullSubsite
