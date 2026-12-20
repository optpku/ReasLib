/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.Directed
public import ReasLib.RingTheory.Topology.WeaklyAdmissible

/-!
# Weak ideals of definition ordered by reverse inclusion

Weak ideals of definition index quotient spectra, with reverse inclusion giving
the direction of their transition morphisms.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

/-- Weak ideals of definition ordered by reverse inclusion of ideals. -/
abbrev WeakIdealOfDefinition (A : Type u) [CommRing A] [TopologicalSpace A] :=
  OrderDual {I : Ideal A // TopologicalRing.Ideal.IsWeakIdealOfDefinition I}

/-- The underlying ideal of a weak ideal of definition. -/
def WeakIdealOfDefinition.ideal {A : Type u} [CommRing A] [TopologicalSpace A]
    (I : WeakIdealOfDefinition A) : Ideal A :=
  I.val

/-- An ideal with its weak-ideal property defines a reverse-inclusion index. -/
def WeakIdealOfDefinition.of {A : Type u} [CommRing A] [TopologicalSpace A] (I : Ideal A)
    (hI : TopologicalRing.Ideal.IsWeakIdealOfDefinition I) : WeakIdealOfDefinition A :=
  ⟨I, hI⟩

variable {A : Type u} [CommRing A] [TopologicalSpace A]

end AlgebraicGeometry.AffineFormalAlgebraicSpace
