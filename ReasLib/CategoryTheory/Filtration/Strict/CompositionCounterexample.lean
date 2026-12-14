/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Strict.Abelian
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Failure of Closure of Strict Morphisms under Composition

Strict filtered morphisms are not closed under composition without an additional hypothesis.
Positive closure results, for a monomorphic second map or an epimorphic first map, are provided
by `ReasLib.CategoryTheory.Filtration.Strict.Composition`.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory.DecreasingFilteredObject.Hom

end CategoryTheory.DecreasingFilteredObject.Hom
