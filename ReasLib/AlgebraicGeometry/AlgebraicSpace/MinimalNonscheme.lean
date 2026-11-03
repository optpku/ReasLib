/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Absolute
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Irreducible

/-!
# Minimal nonscheme algebraic spaces

An algebraic space is a minimal nonscheme when it is not a scheme, but every
closed subspace whose inclusion is not an isomorphism is a scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space is a minimal nonscheme if it is not a scheme, while every
closed subspace whose inclusion is not an isomorphism is a scheme. -/
def IsMinimalNonscheme {S : Scheme.{u}} (X : AlgebraicSpace S) : Prop :=
  ¬ IsScheme X ∧ ∀ Z : ClosedSubspace X, ¬ IsIso Z.ι → IsScheme Z.X

end AlgebraicGeometry.AlgebraicSpace
