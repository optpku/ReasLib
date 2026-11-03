/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing
public import Mathlib.CategoryTheory.Yoneda
public import stacks_project.Chap59.Definition_59_33_2_EtaleLocalRing
public import stacks_project.Chap66.Definition_66_22_2_Point
public import stacks_project.Chap66.Definition_66_29_1_RingedSite

/-!
# Étale local rings of algebraic spaces

The étale local ring of an algebraic space at a geometric point is the stalk of the
structure sheaf on the small étale site at the associated site point.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Recover the morphism in `Over S` underlying a morphism of represented algebraic spaces. -/
def toOverHom {S : Scheme.{u}} {U V : Over S} (φ : ofOver U ⟶ ofOver V) : U ⟶ V :=
  Yoneda.fullyFaithful.preimage (φ : yoneda.obj U ⟶ yoneda.obj V)

end AlgebraicGeometry.AlgebraicSpace
