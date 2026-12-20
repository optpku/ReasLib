/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Sites.Over

/-!
# The structure presheaf on schemes over a scheme

This module defines the commutative-ring-valued presheaf of global sections on
the category of schemes over a fixed scheme.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- The structure presheaf on the category of schemes over `S`, obtained by
taking global sections of the underlying scheme. -/
abbrev overStructurePresheaf (S : Scheme.{u}) :
    (Over S)ᵒᵖ ⥤ CommRingCat.{u} :=
  (Over.forget S).op ⋙ Scheme.Γ

end AlgebraicGeometry.Scheme
