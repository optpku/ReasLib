/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import Mathlib.CategoryTheory.Sites.Point.Map
public import Mathlib.CategoryTheory.Sites.Point.Conservative

/-!
# The geometric-point family of the small étale site

For a scheme, each geometric point gives a point of its small étale site.
The property `geometricPointFamily` specifies the site points in this
family, which is the family used to formulate detection of isomorphisms
by geometric stalks.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.GeometricPoint

/-- The family of small étale site points associated to all geometric points
of a scheme. -/
def geometricPointFamily (S : Scheme.{u}) :
    ObjectProperty (GrothendieckTopology.Point.{u} (smallEtaleTopology S)) :=
  ObjectProperty.ofObj fun s : GeometricPoint S ↦ toSmallEtalePoint s

end AlgebraicGeometry.Scheme.GeometricPoint

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale
