/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Determinant.AffineRestriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections

/-!
# Section constructions for determinants of perfect complexes

This module re-exports restriction of module sections along inclusions of
opens, with scalars restricted along the corresponding structure sheaf map.
It also provides the ringed-space API that identifies compatible global
sections with values on the whole space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

noncomputable section

universe u

namespace ActualGlobalDeterminant

open ActualAffineRestriction

variable (X : Scheme.{u})

end ActualGlobalDeterminant
