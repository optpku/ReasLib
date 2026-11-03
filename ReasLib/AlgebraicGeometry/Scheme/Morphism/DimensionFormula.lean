/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Dimension.Stalk

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField

/-!
# Dimension formula for scheme morphisms

This file records local and global dimension formulas for scheme morphisms.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Hom

namespace DimensionFormula

/-- The supremum of the residue-field transcendence degrees at the generic points of the
irreducible components of the source of a locally finite-type morphism. -/
noncomputable def genericComponentTrdeg
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] : ℕ∞ :=
  ⨆ Z : irreducibleComponents X,
    (f.residueFieldTrdegAt (genericPoints.ofComponent Z) : ℕ∞)

end DimensionFormula

end AlgebraicGeometry.Scheme.Hom
