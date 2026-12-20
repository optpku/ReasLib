/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AffineOver
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Affine.Cover.Small

/-!
# Enough points for scheme sites

This module records enough-points results for the standard small, big, and
affine-over sites associated with a scheme.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- The small étale site of a scheme has enough points. -/
theorem hasEnoughPoints_smallEtale (S : Scheme.{u}) :
    GrothendieckTopology.HasEnoughPoints.{u} (smallEtaleTopology S) :=
  inferInstance

end AlgebraicGeometry.Scheme
