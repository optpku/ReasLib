/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Basic
public import ReasLib.CategoryTheory.Sites.Ringed.Map

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.RingedSite.Localization

/-!
# Scheme charts and localization of étale ringed sites

This module re-exports the functor from schemes over the base to algebraic spaces
and restriction of small étale sheaves along étale morphisms. It also brings together
the small étale ringed site of an algebraic space, maps of ringed sites, and localization
of sites to the slice over an object.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

variable {Y : AlgebraicSpace S} {U : Over S}

end AlgebraicGeometry.AlgebraicSpace
