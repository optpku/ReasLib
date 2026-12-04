/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.InducedTopology

/-!
# Small étale sites and localization

This module re-exports the small étale site of an algebraic space, étale
morphisms of algebraic spaces, and the structure presheaf assigning global
sections to scheme charts. It also provides access to Mathlib's constructions
of Grothendieck topologies on over categories and topologies induced along
functors.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale

variable {S : Scheme.{u}} {Y : AlgebraicSpace S} {U : Over S}
  (f : ofOver U ⟶ Y) [Etale f]

end AlgebraicGeometry.AlgebraicSpace.SmallEtale
