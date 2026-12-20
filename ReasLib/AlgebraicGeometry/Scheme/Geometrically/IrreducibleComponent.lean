/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Topology.Connected.Clopen
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.Topology.ConnectedComponents.Finite

/-!
# Geometric irreducibility of irreducible components

This leaf records the property that every irreducible component, equipped with
its canonical reduced induced closed-subscheme structure, is geometrically
irreducible over a field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat

universe u

namespace AlgebraicGeometry

namespace GeometricallyIrreducible.Components

/-- Every irreducible component of the source, with its reduced induced closed-subscheme
structure, is geometrically irreducible over the base field. -/
def all
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ Z : irreducibleComponents X,
    GeometricallyIrreducible (X.irreducibleComponentSubschemeι Z ≫ f)

end GeometricallyIrreducible.Components

end AlgebraicGeometry
