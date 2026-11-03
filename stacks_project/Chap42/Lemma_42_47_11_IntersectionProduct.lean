/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Intersection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

#check (AlgebraicGeometry.BivariantClass.instIsClosedImmersionHomMk :
  ∀ {S : Scheme.{u}} {X : Over S} {Z : Scheme.{u}}
    (i : Z ⟶ X.left) [IsClosedImmersion i],
    IsClosedImmersion
      (Over.homMk i : Over.mk (i ≫ X.hom) ⟶ X).left)

end AlgebraicGeometry.BivariantClass
