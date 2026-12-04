/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Deformation

/-!
# Sheaf imports for local deformations

This module re-exports the sheaf framework on topological spaces and the
restriction of a candidate local deformation along an inclusion of open
subschemes. Together these imports provide the setting for comparing lifts on
overlaps.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Deformation

variable {S X X' Y Y' : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom.Deformation
