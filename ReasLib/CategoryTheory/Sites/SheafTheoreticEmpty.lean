/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.SheafTheoreticEmpty.Sections
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable
public import Mathlib.Data.List.TFAE

/-!
# Sheaf-theoretically empty objects

An object of a site is sheaf-theoretically empty when its sheafified representable is initial.
-/

@[expose] public section

open CategoryTheory Opposite Limits

universe u v

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C]

open scoped SheafifiedRepresentable

/-- The sheafification of the initial `Type (max u v)`-valued presheaf.

It is the canonical test object for the bottom-sieve criterion. -/
noncomputable abbrev sheafifyInitial (J : GrothendieckTopology C) :
    Cᵒᵖ ⥤ Type (max u v) :=
  J.sheafify (⊥_ (Cᵒᵖ ⥤ Type (max u v)))

namespace IsSheafTheoreticallyEmpty

end IsSheafTheoreticallyEmpty

end CategoryTheory.GrothendieckTopology
