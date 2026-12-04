/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompactDuality
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Cohomology
public import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# Inputs for duality of discrete and compact representations

Re-exports compact characters and change of scalars through the compact duality
interface. On the discrete side it exposes the cohomological setup for modules
with open stabilizers, including Ext and injective constructions, together with
Mathlib’s transfer of abelian category structure.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat Opposite
noncomputable section
universe u

namespace NoncommRepresentationDuality
variable (R G : Type u) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end NoncommRepresentationDuality
