/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.OverField.SplitNode
public import ReasLib.AlgebraicGeometry.Scheme.NodalLocalRing.TrivialQuadraticExtension
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Normalization.GenericPoints

/-!
# Imports for split-node criteria

This module gathers the imports for nodal schemes and trivial quadratic
extensions of nodal local rings. It also re-exports results on generic points
used in normalization over a field and the list-based framework for stating
equivalent conditions.
-/

@[expose] public section

open AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.Scheme.Hom.PointsOver
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
