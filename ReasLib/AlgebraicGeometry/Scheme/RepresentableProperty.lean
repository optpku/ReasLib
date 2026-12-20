/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# Representable morphism properties over a scheme

For a scheme `S` and a property `P` of scheme morphisms,
`representableMorphismProperty S P` is a property of maps between presheaves on
schemes over `S`. Pulling such a map back along any section of its target over
an `S`-scheme must give a representable presheaf, and the induced morphism from
the representing scheme to that `S`-scheme must satisfy `P`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- A morphism of presheaves on schemes over `S` has the representable morphism
property induced by `P` if it is representable and every represented pullback
over a target section has underlying scheme morphism satisfying `P`. -/
abbrev representableMorphismProperty (S : Scheme.{u}) (P : MorphismProperty Scheme.{u}) :
    MorphismProperty ((Over S)ᵒᵖ ⥤ Type u) :=
  (MorphismProperty.over P).presheaf

namespace representableMorphismProperty

end representableMorphismProperty

end AlgebraicGeometry.Scheme
