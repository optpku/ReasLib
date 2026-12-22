/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.CatCommSq
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.Basic
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.Comparison
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import ReasLib.CategoryTheory.Limits.Over.FiniteConnected
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Situation

/-!
# Slice functors for comparing the ph and étale sites

For a scheme `X` over `S`, the functor `piSiteFunctor` sends an étale scheme
over the domain of `X` to its corresponding object in the slice of `Over S`
over `X`. The module also equips the property of being a proper morphism
in `Over S` with the pullback instance.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open CategoryTheory.Sheaf
open scoped MorphismOfTopoiIn

noncomputable section

universe u i

namespace AlgebraicGeometry.Scheme.PhComparison

/-- Proper morphisms in the slice category `Over S`. -/
abbrev properOver (S : Scheme.{u}) : MorphismProperty (Over S) :=
  MorphismProperty.over (@IsProper : MorphismProperty Scheme.{u})

/-- Proper morphisms in `Over S` admit pullbacks. -/
instance properOver_hasPullbacks (S : Scheme.{u}) :
    (properOver S).HasPullbacks := inferInstance

/-- The site functor `π_X` from the small étale site of `X` to the iterated étale
slice `(Sch/S)_étale / X`. -/
abbrev piSiteFunctor {S : Scheme.{u}} (X : Over S) : X.left.Etale ⥤ Over X :=
  relocalizationFunctor (𝟙 X.left) ⋙ X.iteratedSliceBackward

end AlgebraicGeometry.Scheme.PhComparison

end

end
