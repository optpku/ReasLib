/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Limits.ChosenPullback.Canonical
public import ReasLib.CategoryTheory.Sites.Family

/-!
# Pairwise overlaps of fixed-target families

This file owns the chosen pairwise overlaps of a fixed-target family independently of descent
data.  It provides the overlap object, its projections and common target map, the pullback
universal property, and the canonical diagonal and symmetry maps.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open Limits

namespace SemiRepresentableFamily.Over

variable {C : Type u} [Category.{v} C]
variable {U : C} (𝒰 : SemiRepresentableFamily.Over.{w} U)
variable [𝒰.toPresieve.HasPairwisePullbacks]

/-- The chosen pairwise overlap of two members of a fixed-target family. -/
@[stacks 026B "chosen pairwise overlap", stacks 026D "canonical overlap owner"]
noncomputable abbrev chosenOverlap (i j : 𝒰.index) :
    ChosenPullback (𝒰.obj i).hom (𝒰.obj j).hom :=
  ChosenPullback.ofHasPullbackProof
    (Presieve.HasPairwisePullbacks.has_pullbacks
      (R := 𝒰.toPresieve) (Presieve.ofArrows.mk i) (Presieve.ofArrows.mk j))

/-- The pairwise overlap `Uᵢ ×[U] Uⱼ`. -/
@[stacks 026B "pairwise overlap object", stacks 026D "canonical overlap object"]
abbrev Overlap (i j : 𝒰.index) : C := (𝒰.chosenOverlap i j).pullback

/-- First projection `Uᵢ ×[U] Uⱼ ⟶ Uᵢ`. -/
@[stacks 026B "first overlap projection", stacks 026D "canonical overlap first projection"]
abbrev fst (i j : 𝒰.index) : 𝒰.Overlap i j ⟶ (𝒰.obj i).left :=
  (𝒰.chosenOverlap i j).p₁

/-- Second projection `Uᵢ ×[U] Uⱼ ⟶ Uⱼ`. -/
@[stacks 026B "second overlap projection", stacks 026D "canonical overlap second projection"]
abbrev snd (i j : 𝒰.index) : 𝒰.Overlap i j ⟶ (𝒰.obj j).left :=
  (𝒰.chosenOverlap i j).p₂

/-- The common composite from a pairwise overlap to the target of the family. -/
@[stacks 026B "overlap target map", stacks 026D "canonical overlap target map"]
abbrev overlapMap (i j : 𝒰.index) : 𝒰.Overlap i j ⟶ U :=
  (𝒰.chosenOverlap i j).p

/-- The universal morphism to an overlap induced by two compatible component morphisms. -/
@[stacks 026B "overlap universal lift"]
noncomputable def Overlap.lift {Z : C} (i j : 𝒰.index)
    (g₁ : Z ⟶ (𝒰.obj i).left) (g₂ : Z ⟶ (𝒰.obj j).left)
    (h : g₁ ≫ (𝒰.obj i).hom = g₂ ≫ (𝒰.obj j).hom) :
    Z ⟶ 𝒰.Overlap i j :=
  (𝒰.chosenOverlap i j).isPullback.lift g₁ g₂ h

/-- The symmetry morphism `Uᵢ ×[U] Uⱼ ⟶ Uⱼ ×[U] Uᵢ`. -/
@[stacks 026B "overlap symmetry"]
def swap (i j : 𝒰.index) : 𝒰.Overlap i j ⟶ 𝒰.Overlap j i :=
  (𝒰.chosenOverlap j i).isPullback.lift (𝒰.snd i j) (𝒰.fst i j)
    (𝒰.chosenOverlap i j).condition.symm

end SemiRepresentableFamily.Over

end CategoryTheory
