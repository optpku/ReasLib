/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import stacks_project.Chap103.Lemma_103_8_3_LiftedRestriction
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.ExactSquare
public import ReasLib.CategoryTheory.Fibered.Groupoids.UnderlyingFunctorIso
public import stacks_project.Chap96.«96_10_3_1_Comparison»
public import stacks_project.Chap103.Definition_103_7_1_FlatBaseChange
public import stacks_project.Chap101.Definition_101_7_2_QuasiCompact
public import stacks_project.Chap101.Definition_101_4_1_Separation

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.GroupoidsOver FiberedCategoryOver.Groupoids
open scoped Bicategory
noncomputable section
universe u
namespace AlgebraicGeometry.GroupoidsOver.HigherDirectImageComparison
variable {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) (y : Y.total)
variable (U : AlgebraicSpace S) (fU : U ⟶ AlgebraicSpace.ofOver (Y.p.obj y))

/-- Package a section-wise function as a morphism of lifted modules. -/
def moduleCatHomOfFun {R : Type (u + 1)} [Ring R]
    (src tgt : ModuleCat.{u + 1} R) (toFun : src → tgt)
    (map_add' : ∀ x x', toFun (x + x') = toFun x + toFun x')
    (map_smul' : ∀ (r : R) (x : src), toFun (r • x) = r • toFun x) : src ⟶ tgt :=
  ModuleCat.ofHom
    { toFun := toFun
      map_add' := map_add'
      map_smul' := map_smul' }

end AlgebraicGeometry.GroupoidsOver.HigherDirectImageComparison
