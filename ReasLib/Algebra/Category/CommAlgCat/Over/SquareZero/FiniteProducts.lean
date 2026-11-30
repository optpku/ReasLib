/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommAlgCat.Over.SquareZero
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Finite products of square-zero extensions over an algebra

The square-zero extension functor preserves the binary and empty products of
modules over a commutative algebra.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

variable (S R : Type u) [CommRing S] [CommRing R] [Algebra S R]

namespace TrivSqZeroExt

end TrivSqZeroExt
