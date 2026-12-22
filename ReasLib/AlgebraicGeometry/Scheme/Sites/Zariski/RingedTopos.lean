/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Zariski.Small
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Limits.Over.FiniteConnected
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.SheafEquivalence
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Sites.LiftedStructureSheaf
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose

/-!
# The small-to-big Zariski morphism of ringed topoi

This module equips Zariski relocalization with its canonical map on structure sheaves and
constructs the resulting morphism of ringed topoi.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

namespace AlgebraicGeometry.Scheme.Zariski.SmallToBig

universe u

variable {S T : Scheme.{u}}

/-- The realization of a small Zariski object is canonically unchanged when it is viewed over
`S` by relocalization along `f`. -/
noncomputable def realizationIso (f : T ⟶ S) :
    Scheme.smallZariskiToScheme T ≅ relocalizationFunctor f ⋙ Over.forget S :=
  Functor.isoWhiskerLeft (Scheme.smallZariskiForget T) (Over.mapForget f).symm

end AlgebraicGeometry.Scheme.Zariski.SmallToBig
