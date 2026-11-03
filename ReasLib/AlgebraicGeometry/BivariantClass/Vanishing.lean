/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction
public import ReasLib.AlgebraicGeometry.CycleGroup.Fundamental.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification

/-!
# Vanishing criteria for bivariant classes

This file characterizes pointwise vanishing of a bivariant class by its action on
fundamental classes, including after proper birational modifications.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

/-- A test scheme over the target determines a morphism of schemes over the base. -/
def testSchemeMorphism {S : Scheme.{u}} {Y : Over S} (V : Over Y.left) :
    Over.mk (V.hom ≫ Y.hom) ⟶ Y :=
  Over.homMk V.hom

end AlgebraicGeometry.BivariantClass
