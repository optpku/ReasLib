/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.Relative
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RelativeRestriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Local

/-!
# Tor dimension on affine schemes

This module re-exports the sheaf associated to a module on an affine scheme and the tools
for expressing relative Tor bounds in algebra and geometry. The algebraic interface uses
derived restriction of scalars along a ring map, while the ringed-space interfaces use
restriction to the inverse-image structure sheaf and restriction along open covers.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.tilde

end AlgebraicGeometry.tilde
