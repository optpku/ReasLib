/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.SheafOfTypes

/-!
# Separated presheaves on a site

This module re-exports Mathlib's theory of separated presheaves and sheaves of types on a
Grothendieck topology. Separatedness gives uniqueness of amalgamations over covering sieves,
while the sheaf condition also requires existence for every compatible family. The exports
include tests for the sheaf condition on a generating pretopology and formulations using
equalizers and the Yoneda embedding.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace CategoryTheory.Presieve

end CategoryTheory.Presieve
