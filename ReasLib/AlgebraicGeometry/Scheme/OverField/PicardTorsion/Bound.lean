/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GeometricGenus
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.FieldRamification

/-!
# Picard groups, genus, and ramification

This module re-exports Picard groups, module torsion, and geometric genus
for the study of torsion in Picard groups. It also exposes Krull dimension,
the module structure of sheaf cohomology over the ring of global sections,
and ramification for field extensions of the fraction field of a discrete
valuation ring.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
