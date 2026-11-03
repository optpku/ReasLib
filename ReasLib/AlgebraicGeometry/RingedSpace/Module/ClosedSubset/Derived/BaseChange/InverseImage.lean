/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Sheafification
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition

@[expose] public section

/-!
# Derived base change for inverse-image closed subsets

This module constructs derived pullback between closed-subset module categories and the canonical
base-change mate for the cartesian square formed by a closed-subspace inclusion and its inverse
image.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset.InverseImage

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ClosedSubset.InverseImage
