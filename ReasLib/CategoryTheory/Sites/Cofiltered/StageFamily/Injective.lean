/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cofiltered.StageFamily
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stagewise injective enlargements of compatible sheaf families

This leaf records the stagewise injective-enlargement property for a compatible family on a
cofiltered diagram of sites.  The predicates are coefficient-independent; the existence theorem
uses the canonical Grothendieck structure on abelian sheaves.
-/

@[expose] public section

open CategoryTheory

universe uI uC vC w

namespace CategoryTheory.CofilteredSiteDiagram.StageFamily

end CategoryTheory.CofilteredSiteDiagram.StageFamily
