/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.FinitePart
public import stacks_project.Chap78.Definition_78_11_1_Groupoid
public import stacks_project.Chap79.Lemma_79_14_1_Section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

#check (AlgebraicGeometry.GroupoidAlgebraicSpace.Hom.map_s :
  ∀ {S : Scheme.{u}} {B : AlgebraicSpace S} {G H : GroupoidAlgebraicSpace B}
    (f : Hom G H), G.s ≫ f.obj = f.arrow ≫ H.s)

end AlgebraicGeometry.GroupoidAlgebraicSpace
