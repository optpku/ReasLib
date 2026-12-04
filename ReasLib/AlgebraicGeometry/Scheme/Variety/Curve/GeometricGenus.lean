/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Order.Lattice.Nat
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Genus
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.SmoothModels

/-!
# Genus and smooth models of curves

This module collects the cohomological setting for genus, measured by the
dimension of the first cohomology of the structure sheaf of a smooth projective
curve. It also re-exports the material on nonsingular projective models,
normalization, and base change used in the study of geometric genus.
-/

@[expose] public section

open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.NonsingularProjectiveModel.WithIso

end AlgebraicGeometry.NonsingularProjectiveModel.WithIso

namespace AlgebraicGeometry.Curve

end AlgebraicGeometry.Curve
