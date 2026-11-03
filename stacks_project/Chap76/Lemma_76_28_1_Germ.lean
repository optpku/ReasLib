/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections.Germ

/-! # Global functions and their étale germs -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.GeometricPoint

universe u

#check (AlgebraicGeometry.AlgebraicSpace.globalSectionsConstPresheaf :
  ∀ {S : Scheme.{u}} (X : AlgebraicSpace S),
    (smallEtaleSite X)ᵒᵖ ⥤ RingCat.{u})

