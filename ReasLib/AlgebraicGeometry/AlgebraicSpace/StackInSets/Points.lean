/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StackInSets
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor

/-!
# Scheme-valued points as fibre objects

A morphism from a scheme to an algebraic space determines an object of its stack of points
in the fibre over that scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace stackInSets

end stackInSets

end AlgebraicGeometry.AlgebraicSpace
