/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Hypercover.Subcanonical

/-!
# Isomorphisms are fpqc-local on the target

A morphism of schemes is an isomorphism if its pullbacks to the members of an
fpqc cover of the target are isomorphisms. The locality instance uses
subcanonicity of the fpqc topology, which gives descent for maps into a fixed
scheme.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Isomorphisms

/-- Isomorphisms of schemes are local on the target for the fpqc precoverage. -/
instance isLocalAtTargetFpqc :
    CategoryTheory.MorphismProperty.IsLocalAtTarget
      (CategoryTheory.MorphismProperty.isomorphisms AlgebraicGeometry.Scheme.{u})
      AlgebraicGeometry.Scheme.fpqcPrecoverage :=
  CategoryTheory.Precoverage.ZeroHypercover.instIsLocalAtTargetIsomorphisms

end AlgebraicGeometry.Isomorphisms
