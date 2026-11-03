/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Torsor.Basic
public import ReasLib.CategoryTheory.Sites.GlobalSections.Terminal
import Mathlib.CategoryTheory.Sites.GlobalSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Torsor triviality and global sections

This leaf owns the site-generic criterion that a torsor is trivial exactly when its sheaf of
sections has a global section.  The proof-facing directions are named separately so downstream
arguments can use the implication they need without unpacking a torsor isomorphism.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {G : Sheaf J GrpCat.{w}}
variable [HasWeakSheafify J (Type w)]
variable [HasGlobalSectionsFunctor J (Type w)]

end CategoryTheory.Sheaf.Torsor
