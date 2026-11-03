/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.PreRelation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Invariant
public import stacks_project.Chap94.Definition_94_16_5_Quotient
public import stacks_project.Chap94.«94_8_2_1_FullyFaithful»

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.SmallInvariant

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

#check (AlgebraicGeometry.GroupoidAlgebraicSpace.IsInvariantHom :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S}
    (G : GroupoidAlgebraicSpace B) {Y : AlgebraicSpace S}
    (φ : G.U.left ⟶ Y), Prop)

end AlgebraicGeometry.GroupoidAlgebraicSpace
