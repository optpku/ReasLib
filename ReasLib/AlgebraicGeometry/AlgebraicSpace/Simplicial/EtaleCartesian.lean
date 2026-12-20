/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleSite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesTopos
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.Whiskering

/-! # Cartesian sheaves on simplicial étale sites -/

set_option backward.privateInPublic true

@[expose] public section

universe u

open CategoryTheory CategoryTheory.SimplicialSites AlgebraicGeometry

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleCartesian

/-- The inverse-image transition is the adjunction mate of the pushforward transition. -/
private noncomputable def inverseTransition
    {C : SimplexCategory → Type (u + 1)} [∀ n, Category.{u + 1} (C n)]
    {J : ∀ n, GrothendieckTopology (C n)}
    {fHom : ∀ {m n : SimplexCategory}, (m ⟶ n) → MorphismOfTopoiIn (J m) (J n)}
    {h : HasPushforwardFunctoriality J fHom}
    (F : @SheafSystem.Obj _ _ J fHom h) {m n : SimplexCategory} (φ : m ⟶ n) :=
  @SheafSystem.mapInverseImage _ _ _ _ h F m n φ

variable {S : Scheme.{u}} (U : SimplicialObject (AlgebraicSpace S))

end AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleCartesian
