/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.AffineCoverBasis
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.FppfComparison
public import Mathlib.CategoryTheory.Sites.Sheaf

/-! # Small matching-family quotients for the fppf topology -/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace.Fppf.AffineCoverBasis

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Fppf.SmallCoefficients

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Fppf.SmallCoefficients
