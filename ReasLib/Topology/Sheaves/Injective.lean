/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.Flasque
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Flasque sheaves and injective objects

This module re-exports the Mathlib theory of flasque sheaves, whose restriction maps are
epimorphisms. It also re-exports the basic theory of injective objects, which admit extensions
of morphisms along monomorphisms, and of categories with enough injectives.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace Opposite

universe u

namespace TopCat.Sheaf

end TopCat.Sheaf

end
