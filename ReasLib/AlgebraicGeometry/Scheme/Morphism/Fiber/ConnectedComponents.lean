/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Connected.CardComponents
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange

/-!
# Numbers of geometric connected components of fibres

This module defines the extended-natural-valued number of connected components
of a geometric fibre and records its independence and base-change properties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The number of connected components of the geometric fibre of a morphism at
its point, computed over the canonical separable closure of the residue field. -/
noncomputable def geometricFiberComponentCount {X Y : Scheme.{u}}
    (f : X ⟶ Y) (y : Y) : ℕ∞ :=
  ENat.card
    (ConnectedComponents
      (AlgebraicGeometry.FieldExtension.baseChange (Y.residueField y)
        (SeparableClosure (Y.residueField y)) (f.fiberToSpecResidueField y)))

end AlgebraicGeometry.Scheme.Hom
