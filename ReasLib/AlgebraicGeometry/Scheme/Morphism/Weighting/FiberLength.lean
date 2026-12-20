/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.RingTheory.Length
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Weighting

/-!
# Fibre-length weightings

This module defines the pointwise weight obtained from the length of a local
closed fibre and the inseparable degree of the corresponding residue-field
extension.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The fibre weight at `x` is the length of the local closed fibre at `x`, multiplied by
the finite inseparable degree of `κ(x)` over `κ(f x)`. -/
noncomputable def fiberWeight {X Y : Scheme.{u}} (f : X ⟶ Y) : X → ℤ :=
  fun x ↦
    ((Module.length (X.presheaf.stalk x)
          ((X.presheaf.stalk x) ⧸
            (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom)).toNat *
        Field.finInsepDegree (Y.residueField (f x)) (X.residueField x) : ℕ)

end AlgebraicGeometry.Scheme.Hom
