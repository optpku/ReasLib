/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.PullbackSections
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Affine
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Pullback

/-!
# Pullback sections on standard scheme sites

This file identifies inverse images of modules along the standard restriction
morphisms with sheafifications of their pullback-sections presheaves.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.SiteRestriction

/-- The identity of `T`, viewed as the terminal object of its small Zariski site. -/
def smallZariskiTerminal (T : Scheme.{u}) : T.smallZariskiSite :=
  MorphismProperty.Over.mk _ (𝟙 T) inferInstance

/-- The topology on the small étale category induced by the big Zariski topology. -/
def smallEtaleZariskiTopology (S : Scheme.{u}) : GrothendieckTopology S.Etale :=
  (Scheme.Etale.forget S).inducedTopology
    (StandardTopology.zariski.overTopology S)

end AlgebraicGeometry.Scheme.SiteRestriction

namespace AlgebraicGeometry.Scheme.Etale.Modules.PullbackSections

end AlgebraicGeometry.Scheme.Etale.Modules.PullbackSections

namespace AlgebraicGeometry.Scheme.SiteRestriction

end AlgebraicGeometry.Scheme.SiteRestriction

namespace AlgebraicGeometry.Scheme.Etale.Modules.PullbackSections

end AlgebraicGeometry.Scheme.Etale.Modules.PullbackSections
