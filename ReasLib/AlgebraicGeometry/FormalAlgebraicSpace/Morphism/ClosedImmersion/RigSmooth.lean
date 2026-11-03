/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.AffineKernelCotangent
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.ClosedImmersion
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigSmooth
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigEtale
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.Data.List.TFAE

/-!
# Closed immersions that are rig-smooth

A closed immersion of locally Noetherian formal algebraic spaces is
rig-smooth if and only if it is rig-étale, if and only if every étale test
map from an affine formal algebraic space has base change corresponding to a
surjection of adic Noetherian rings whose kernel cotangent is annihilated by
some ideal of definition.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry FormalAlgebraicSpace
  AffineFormalAlgebraicSpace CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace.ClosedImmersion

end AlgebraicGeometry.FormalAlgebraicSpace.ClosedImmersion
