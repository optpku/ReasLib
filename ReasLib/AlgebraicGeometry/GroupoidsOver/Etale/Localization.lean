/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SmallEtaleComparison
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.RepresentedSections
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Sheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Arbitrary

/-!
# Étale localization for categories fibered in groupoids

This module collects the small étale comparison for a representing algebraic space,
represented sections, and étale sheafification. It also re-exports étale morphisms
and inverse images of modules on algebraic spaces, together with two-morphisms
of ringed topoi.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor
open scoped Bicategory

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}
variable {X Y : GroupoidsOver S} {F G : AlgebraicSpace S}
variable   (f : X ⟶ Y)
variable [HasSheafify (AlgebraicSpace.smallEtaleTopology F) (Type u)]
variable [HasSheafify (AlgebraicSpace.smallEtaleTopology G) (Type u)]

end AlgebraicGeometry.GroupoidsOver
