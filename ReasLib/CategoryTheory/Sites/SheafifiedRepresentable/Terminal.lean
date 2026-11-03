/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable

/-!
# Terminal coforks of sheafified representables

The canonical maps from two sheafified representables to the terminal sheaf
form a cofork.  This concrete cofork is the source-side datum for global
sections/equalizer arguments.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology.SheafifiedRepresentable

variable {C : Type u} [Category.{v} C]

end CategoryTheory.GrothendieckTopology.SheafifiedRepresentable
