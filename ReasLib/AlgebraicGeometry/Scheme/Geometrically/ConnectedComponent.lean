/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleComponent
public import ReasLib.Topology.ConnectedComponents.Set

/-!
# Geometric connectedness of canonical connected components

This leaf records the componentwise consequence of geometric irreducibility for a scheme with
finitely many irreducible components.  It is stated for a direct structure morphism so it can be
used without rebuilding an `Over` wrapper.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat

universe u

namespace AlgebraicGeometry

namespace GeometricallyConnected.Components

/-- A connected component has a unique flat ideal-sheaf presentation, and every such
presentation is geometrically connected over the base field. -/
@[stacks 054S]
def isConnected
    {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (C : _root_.ConnectedComponents X) : Prop :=
  (∃! I : X.IdealSheafData,
      Flat I.subschemeι ∧ (I.support : Set X) = C.set) ∧
    ∀ I : X.IdealSheafData,
      Flat I.subschemeι ∧ (I.support : Set X) = C.set →
        GeometricallyConnected (I.subschemeι ≫ f)

end GeometricallyConnected.Components

end AlgebraicGeometry
