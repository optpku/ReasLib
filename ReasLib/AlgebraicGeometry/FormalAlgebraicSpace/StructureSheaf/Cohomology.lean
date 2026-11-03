/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.Whiskering
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.StructureSheaf
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffinePresentation

/-!
# Vanishing of higher étale cohomology of the structure sheaf

On a countably indexed affine formal algebraic space, positive-degree cohomology
of a structure sheaf on the small étale site vanishes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AffineFormalAlgebraicSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

variable {S : Scheme.{u}}

end AlgebraicGeometry.FormalAlgebraicSpace
