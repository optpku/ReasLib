/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage
public import stacks_project.Chap67.Definition_67_13_2_InverseImage

/-!
# Scheme-theoretic images of morphisms of algebraic spaces

A closed immersion `ι : Z ⟶ Y` is a scheme-theoretic image of `f : X ⟶ Y` via
`toImage : X ⟶ Z` when `f` factors through `ι` and `ι` is least among closed
immersions with that property. Functoriality of this factorization along a
commutative square is stated at the existence/universal-property layer: there is
no chosen `Hom.image` carrier.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.AlgebraicSpace

#check (IsSchemeTheoreticImage :
  ∀ {S : Scheme.{u}} {X Y Z : AlgebraicSpace S},
    (X ⟶ Y) → (X ⟶ Z) → (Z ⟶ Y) → Prop)

end AlgebraicGeometry.AlgebraicSpace
