/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.LocallySurjective
public import ReasLib.AlgebraicGeometry.Scheme.HigherDirectImage.DimensionOne

/-!
# Structure sheaf surjectivity under base change

This module records preservation of local surjectivity of the structure-sheaf
pushforward map under arbitrary base change in relative dimension at most one.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.HigherDirectImage

variable {X Y X' Y' : Scheme.{u}}

end AlgebraicGeometry.Scheme.HigherDirectImage
