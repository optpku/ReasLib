/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Types.Basic
public import stacks_project.Chap97.«97_10_0_2_Morphism»

/-!
# Relative-Hom functor of algebraic spaces

The functor `Mor_B(Z, X)` on `(Sch/S)^opp`, sending a scheme `T` over `S` to
the type of pairs `(a, b)` with `a : ofOver T ⟶ B` and `b` a morphism over
`ofOver T` between the fibre products with `Z` and `X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat
open AlgebraicGeometry.AlgebraicSpace.RelativeHom

noncomputable section

universe u

namespace StacksProject.Chap97.RelativeHom

end StacksProject.Chap97.RelativeHom
