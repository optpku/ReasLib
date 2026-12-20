/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Opposites
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Size of a topological-space-valued presheaf

The size of a presheaf of topological spaces is the supremum of the cardinalities
of its values.
-/

@[expose] public section

universe u v

open CategoryTheory Opposite
open scoped Cardinal

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C]

/-- The size of a `TopCat`-valued presheaf is the supremum of the cardinalities of
its underlying spaces. -/
noncomputable def topCatSize (F : Cᵒᵖ ⥤ TopCat.{max u v}) : Cardinal.{max u v} :=
  ⨆ U : C, #(F.obj (op U))

end CategoryTheory.Presheaf
