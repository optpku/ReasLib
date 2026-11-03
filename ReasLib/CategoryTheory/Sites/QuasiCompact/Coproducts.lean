/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Sites.QuasiCompact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Coproducts of sheaves over quasi-compact site objects

Quasi-compactness of an object of a site is precisely the finiteness input needed for its
set-valued sections functor to commute with arbitrary coproducts.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

universe s w v u

namespace CategoryTheory.GrothendieckTopology.QuasiCompactObject

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {W : C}

end CategoryTheory.GrothendieckTopology.QuasiCompactObject

namespace CategoryTheory.Coverage.QuasiCompactObject

variable {C : Type u} [Category.{v} C] {K : Coverage C} {W : C}

end CategoryTheory.Coverage.QuasiCompactObject
