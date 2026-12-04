/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.SerreFunctor.Uniqueness
public import ReasLib.CategoryTheory.Pretriangulated.Functor.TriangulatedStructure

/-!
# Imports for Serre functors on triangulated categories

This module re-exports compatibility of natural isomorphisms with the
Hom-duality pairings of Serre functors. It also exports predicates for a functor
to be triangulated with a specified comparison isomorphism for shifts, or to
admit such a comparison.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.SerreFunctor

variable {T : Type u} [Category.{v} T] [Preadditive T]

end CategoryTheory.SerreFunctor

end
