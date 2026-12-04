/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Branch
public import ReasLib.AlgebraicGeometry.Scheme.Modification.Elementary
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Multicross
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.Regular

/-!
# Criteria for multicross singularities

This module collects the imports for studying multicross singularities on schemes
over a field. Its exports include branch counts, normalization invariants,
regularity, smoothness, and the list-based formulation of equivalent conditions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField

end
