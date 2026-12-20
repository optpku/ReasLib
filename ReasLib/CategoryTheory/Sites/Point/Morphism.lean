/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Point.Category

/-!
# Morphisms of points of a site

This module provides `Point.Morphism` as an abbreviation for the hom type in the category of
points of a Grothendieck site. A morphism from one point to another is given by a natural
transformation from the target point's fiber functor on the site to the source point's fiber
functor. Composition of point morphisms therefore reverses the order of composition of the
underlying natural transformations.

## References

* Alexander Grothendieck and Jean-Louis Verdier, *Théorie des topos et cohomologie étale des
  schémas* (SGA 4), Exposé IV.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A morphism from a source point to a target point is a natural transformation
from the target point's fiber functor to the source point's fiber functor. -/
abbrev Morphism (sourcePoint targetPoint : Point.{w} J) :=
  Hom sourcePoint targetPoint

end CategoryTheory.GrothendieckTopology.Point
