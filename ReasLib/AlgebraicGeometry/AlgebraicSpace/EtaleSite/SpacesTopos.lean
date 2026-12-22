/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Whiskering
public import ReasLib.CategoryTheory.Adjunction.LeftExact
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.CategoryTheory.Sites.Topos.Morphism
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.CategoryTheory.Sites.MorphismOfSites

/-!
# Morphisms of étale topoi of algebraic spaces

The morphism of sites `spacesEtalePullback f` induces a morphism of topoi of étale
sheaves of algebraic spaces. Transport along the restriction-extension equivalence yields the
associated morphism of small étale topoi.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- Sheaves of types in universe `u + 1` on the small étale site of `X` admit weak
sheafification. -/
instance hasWeakSheafify_smallEtaleTopology (X : AlgebraicSpace S) :
    HasWeakSheafify (smallEtaleTopology X) (Type (u + 1)) :=
  (plusPlusAdjunction (smallEtaleTopology X) (Type (u + 1))).isRightAdjoint

end AlgebraicGeometry.AlgebraicSpace
