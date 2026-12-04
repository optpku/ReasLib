/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.Algebra.Category.ModuleCat.Grothendieck
public import ReasLib.CategoryTheory.Sites.ModuleSheafification
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf

/-!
# Grothendieck axioms for sheaves of modules

This module brings together the Grothendieck axioms for categories of modules and
the corresponding results for sheaf categories. It also re-exports the material
used in module sheafification, including limits and filtered colimits of modules
and left exactness of sheafification.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u v r w
namespace CategoryTheory.ModuleSheaf

end CategoryTheory.ModuleSheaf
