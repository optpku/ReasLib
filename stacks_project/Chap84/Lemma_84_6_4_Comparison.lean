/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import stacks_project.Chap73.Lemma_73_7_8_Big
public import stacks_project.Chap84.Lemma_84_8_4_Comparison

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fppf.Comparison

/-! # Compatibility checks for fppf and étale comparison morphisms -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Fppf
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open scoped MorphismOfTopoiIn

noncomputable section

universe u

#check (AlgebraicGeometry.AlgebraicSpace.Fppf.epsilon_op_hasLeftKanExtension :
  ∀ {S : Scheme.{u}} (X : AlgebraicSpace S)
    (P : (Over X)ᵒᵖ ⥤ Type (u + 1)),
    (𝟭 (Over X)).op.HasLeftKanExtension P)

namespace AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

variable {S : Scheme.{u}}

variable {X Y : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

end

end
