/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction

/-!
# Relative Chow groups and dimension functions

This module re-exports Chow groups modulo rational equivalence and the
dimension functions induced by locally finite type morphisms. The relative
grading assigns to a point the base dimension at its image plus the
transcendence degree of the residue field extension.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
