/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Localization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesTopos
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver

/-!
# The kernel pair of an atlas

For a map `U ⟶ X` from a scheme to an algebraic space, the kernel pair
`R = U ×_X U` has target and source given by the first and second projections.
When the map is an atlas, these are the arrows of the groupoid used for atlas
descent. The module defines composition on the pullback of composable arrows
by pairing the target of the first arrow with the source of the second.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} {U : Over S}

/-- The first kernel-pair projection `t = pr0 : U ×_X U ⟶ U`. -/
abbrev relationT (φ : ofOver U ⟶ X) : pullback φ φ ⟶ ofOver U :=
  pullback.fst φ φ

/-- The second kernel-pair projection `s = pr1 : U ×_X U ⟶ U`. -/
abbrev relationS (φ : ofOver U ⟶ X) : pullback φ φ ⟶ ofOver U :=
  pullback.snd φ φ

/-- The first projection `pr0` of the composable-arrow pullback `R ×_{s,t} R`. -/
abbrev relationPr0 (φ : ofOver U ⟶ X) :
    pullback (relationS φ) (relationT φ) ⟶ pullback φ φ :=
  pullback.fst (relationS φ) (relationT φ)

/-- The second projection `pr1` of the composable-arrow pullback `R ×_{s,t} R`. -/
abbrev relationPr1 (φ : ofOver U ⟶ X) :
    pullback (relationS φ) (relationT φ) ⟶ pullback φ φ :=
  pullback.snd (relationS φ) (relationT φ)

/-- The groupoid composition `c : R ×_{s,t} R ⟶ R` of an atlas, as a morphism of
algebraic spaces on the kernel pair. -/
def relationC (φ : ofOver U ⟶ X) :
    pullback (relationS φ) (relationT φ) ⟶ pullback φ φ :=
  pullback.lift (relationPr0 φ ≫ relationT φ) (relationPr1 φ ≫ relationS φ)
    (((Category.assoc (relationPr0 φ) (relationT φ) φ).trans
        (congrArg (fun k ↦ relationPr0 φ ≫ k)
          (pullback.condition : relationT φ ≫ φ = relationS φ ≫ φ))).trans
      ((Category.assoc (relationPr0 φ) (relationS φ) φ).symm.trans
        ((congrArg (fun k ↦ k ≫ φ)
            (pullback.condition :
              relationPr0 φ ≫ relationS φ = relationPr1 φ ≫ relationT φ)).trans
          ((Category.assoc (relationPr1 φ) (relationT φ) φ).trans
            ((congrArg (fun k ↦ relationPr1 φ ≫ k)
                (pullback.condition : relationT φ ≫ φ = relationS φ ≫ φ)).trans
              (Category.assoc (relationPr1 φ) (relationS φ) φ).symm)))))

end AlgebraicGeometry.AlgebraicSpace
