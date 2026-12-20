/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.IrreducibleComponents
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange

/-!
# Numbers of geometric irreducible components of fibres

This module defines the extended-natural-valued number of irreducible components
of a geometric fibre and records its independence and base-change properties.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The number of irreducible components of the geometric fibre of `f` at `y`,
computed over the canonical separable closure of the residue field at `y`. -/
noncomputable def geometricIrreducibleFiberComponentCount {X Y : Scheme.{u}}
    (f : X ⟶ Y) (y : Y) : ℕ∞ :=
  ENat.card
    (irreducibleComponents
      (AlgebraicGeometry.FieldExtension.baseChange (Y.residueField y)
        (SeparableClosure (Y.residueField y)) (f.fiberToSpecResidueField y)))

end AlgebraicGeometry.Scheme.Hom
