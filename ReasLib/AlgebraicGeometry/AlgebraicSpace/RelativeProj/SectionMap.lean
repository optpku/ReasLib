/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.BaseChangeComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Psi
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OfRepresentable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Correspondence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.DirectImage
public import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Invertible maps into relative Proj of algebraic spaces

A graded map from a pulled-back quasi-coherent algebra into the tensor powers of an
invertible module determines an open domain in the source, a morphism from that domain
into relative Proj, and a degreewise comparison of Serre twists with those powers.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

variable {S : Scheme.{u}} {Y X : AlgebraicSpace S} (f : X ⟶ Y)

namespace GradedMapToPowers

end GradedMapToPowers

namespace TwistComparison

variable  (U : OpenSubspace X)

end TwistComparison

variable {S : Scheme.{u}} {Y X : AlgebraicSpace S} (f : X ⟶ Y)

end AlgebraicGeometry.AlgebraicSpace.RelativeProj
