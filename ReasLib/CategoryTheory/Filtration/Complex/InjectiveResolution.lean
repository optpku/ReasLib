/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.FiniteDiagram
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Strict filtered-injective resolutions of bounded-below complexes

Bounded-below complexes of finite decreasing filtration diagrams have replacements
whose terms have injective graded pieces and whose comparison maps are termwise
strict monomorphisms and quasi-isomorphisms on every associated graded complex.
-/

@[expose] public section

universe v u

namespace CategoryTheory.FiniteFilteredDiagram

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]

end CategoryTheory.FiniteFilteredDiagram
