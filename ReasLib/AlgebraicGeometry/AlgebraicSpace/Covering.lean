/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Hypercover.Zero
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Standard
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Syntomic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtalePrecoverage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fppf

/-!
# Standard precoverages of algebraic spaces

This module packages `0`-hypercover covers of algebraic spaces and the five
standard topologies as precoverages on `AlgebraicSpace S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A cover of an algebraic space in a precoverage is a `0`-hypercover. -/
abbrev Cover {S : Scheme.{u}} (K : Precoverage (AlgebraicSpace S)) :=
  Precoverage.ZeroHypercover.{u} K

end AlgebraicGeometry.AlgebraicSpace
