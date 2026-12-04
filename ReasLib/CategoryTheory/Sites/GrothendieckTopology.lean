/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Grothendieck

/-!
# Grothendieck topologies

This module re-exports Mathlib's definition of a Grothendieck topology, which assigns covering
sieves to each object of a category subject to maximality, pullback stability, and transitivity.
It also exports the arrow-wise formulation of coverage, the complete lattice of Grothendieck
topologies, and the dense and atomic topologies.
-/

@[expose] public section

universe u v

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C]

end CategoryTheory.GrothendieckTopology
