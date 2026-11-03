/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import ReasLib.CategoryTheory.MorphismProperty.OrdinalSmall

/-!
# Ordinal-small objects in Grothendieck abelian categories

This file relates the cardinality of the subobject lattice of an object to its ordinal
smallness relative to monomorphisms. The canonical statement uses `HasCardinalLT`, so the
Grothendieck and ordinal universes need not be tied to the object universe.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.MorphismProperty.IsOrdinalSmall

end CategoryTheory.MorphismProperty.IsOrdinalSmall
