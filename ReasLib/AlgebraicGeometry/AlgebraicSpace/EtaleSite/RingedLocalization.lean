/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Localization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.PresentationRestriction

/-!
# Étale localization of spaces-étale ringed sites

An étale morphism of algebraic spaces identifies the spaces-étale ringed site of its domain
with the slice ringed site of its codomain, including the restricted structure sheaf.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace
