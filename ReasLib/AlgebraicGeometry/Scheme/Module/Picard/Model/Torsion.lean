/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Thickening.Torsion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Model.Numerical
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Model.TrivialPower
public import ReasLib.Algebra.Group.Torsion.Map
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Imports for Picard torsion of models

This module re-exports material on Picard groups of thickenings, numerical classes,
and powers of line bundles. It also brings together torsion subgroups and their maps
with the geometry of curves and smooth or proper morphisms over discrete valuation rings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AddSubgroup
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
