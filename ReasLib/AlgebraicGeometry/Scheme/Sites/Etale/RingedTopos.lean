/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.Algebra.Category.Ring.Sheaf.Internal
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.LiftedStructureSheaf
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose

/-!
# The small-to-big étale morphism of ringed topoi

This module equips étale relocalization with its canonical map on structure sheaves and
constructs the resulting morphism of ringed topoi.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig

universe u

variable {S T : Scheme.{u}}

/-- The realization of a small étale object is canonically unchanged when it is viewed over
`S` by relocalization along `f`. -/
noncomputable def realizationIso (f : T ⟶ S) :
    Scheme.smallEtaleToScheme T ≅ relocalizationFunctor f ⋙ Over.forget S :=
  Functor.isoWhiskerLeft (MorphismProperty.Over.forget @Etale ⊤ T)
    (Over.mapForget f).symm

end AlgebraicGeometry.Scheme.Etale.SmallToBig
