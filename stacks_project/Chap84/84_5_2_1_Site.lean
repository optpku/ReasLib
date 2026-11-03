/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Continuous
public import stacks_project.Chap66.Lemma_66_29_2_Pullback
public import stacks_project.Chap84.Lemma_84_5_2_Relocalization

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallToBig

/-!
# Small-to-big étale restriction of algebraic spaces

The big étale topology compatibility name and the canonical restriction API.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace

namespace AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

open AlgebraicGeometry.AlgebraicSpace

#check (spacesEtaleToBig : ∀ {S : Scheme.{u}} (X : AlgebraicSpace S),
    spacesEtaleSite X ⥤ Over X)

end AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

end
