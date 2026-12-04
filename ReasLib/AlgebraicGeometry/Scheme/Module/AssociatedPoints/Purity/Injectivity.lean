/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Purity
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Relative.FiberSpecialization
public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Injectivity
public import ReasLib.AlgebraicGeometry.Scheme.Module.WeaklyAssociatedPoints.Relative.TensorPullback

/-!
# Purity and injectivity at weakly associated points

This module collects affine schemes, purity of module sheaves, and fibre
specialization. It also re-exports the weakly associated point contexts for
testing injectivity on stalks and for studying tensor products with fibre
pullbacks.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.IsPureAlong

end AlgebraicGeometry.Scheme.Modules.IsPureAlong
