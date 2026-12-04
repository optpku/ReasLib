/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# Binary products and relative representability

This module re-exports the theory of binary products and coproducts, including
their projections, injections, and universal properties. It also re-exports
relative representability with respect to a functor, including the construction
of represented pullbacks and its specialization to presheaf morphisms via
the Yoneda embedding.
-/

@[expose] public section

namespace CategoryTheory.MorphismProperty

open Limits

universe u v

end CategoryTheory.MorphismProperty
