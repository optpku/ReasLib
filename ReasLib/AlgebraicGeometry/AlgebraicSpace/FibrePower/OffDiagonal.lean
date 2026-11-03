/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.ULift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FibrePower
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.FiniteIntersection
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.ClosedImmersion.ComplementLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.OpenImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FreeQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective

/-! # Off-diagonal fibre products and their permutation actions -/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace
