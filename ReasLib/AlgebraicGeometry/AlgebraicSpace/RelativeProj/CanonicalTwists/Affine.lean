/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.AffineModel
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AffineStructureSheaf
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections

/-! # Affine Serre models and their restrictions -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace Opposite
open SheafOfModules.RingedSite

open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

-- Local declaration justification (localized automation): the projective and fraction constructors use the already typed graded morphism; expanding its sectionwise Kan-extension implementation repeats geometric reduction without changing either constructor.

end AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists
