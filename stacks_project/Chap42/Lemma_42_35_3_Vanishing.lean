/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap42.Remark_42_33_5_Bivariant
public import ReasLib.AlgebraicGeometry.BivariantClass.Additive
public import stacks_project.Chap42.«42_37_1_1_FundamentalCycle»
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

namespace ChowGroup

end ChowGroup

namespace BivariantClass

/-- The structure map of a test scheme over `Y` defines the corresponding morphism of
schemes over the base. -/
def testSchemeToTarget
    {S : Scheme.{u}} {Y : Over S} (V : Over Y.left) :
    Over.mk (V.hom ≫ Y.hom) ⟶ Y :=
  Over.homMk V.hom

end BivariantClass

end AlgebraicGeometry
