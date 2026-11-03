/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.EnoughObjects
public import ReasLib.CategoryTheory.Sites.Sheaf.Types.Colimits
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable
import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Cover
import Mathlib.Tactic.CrossRefAttribute

/-!
# Presentations by sheafified representables

This module turns a cover-by-property hypothesis into the standard coequalizer presentation of a
sheaf by coproducts of sheafified representables.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Sheaf
open Opposite

noncomputable section

universe w u v

namespace CategoryTheory.GrothendieckTopology.HasEnoughObjectsWithProperty

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

end CategoryTheory.GrothendieckTopology.HasEnoughObjectsWithProperty

namespace CategoryTheory.Coverage.HasEnoughObjectsWithProperty

variable {C : Type u} [Category.{v} C] {K : Coverage C}

end CategoryTheory.Coverage.HasEnoughObjectsWithProperty
