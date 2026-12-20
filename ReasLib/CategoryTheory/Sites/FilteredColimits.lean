/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Sites.FiniteRefinement

/-!
# Filtered colimits of sheaves on a site

This module packages the finite-overlap hypotheses on a site object and the resulting comparison
between filtered colimits of sheaf sections and sections of the colimit sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SemiRepresentableFamily.Over

universe z w v u

noncomputable section

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {U : C}

/-- A covering family has quasi-compact pairwise overlaps when every pullback of two of its
members is quasi-compact. -/
@[stacks 00YQ "quasi-compact pairwise overlaps"]
def pairwiseOverlaps (J : GrothendieckTopology C)
    {U : C} (𝒰 : SemiRepresentableFamily.Over.{max u v} U)
    [𝒰.toPresieve.HasPairwisePullbacks] : Prop :=
  ∀ i j : 𝒰.index,
    J.QuasiCompactObject (Limits.pullback (𝒰.obj i).hom (𝒰.obj j).hom)

/-- Every covering family admits a finite refinement with quasi-compact pairwise overlaps. -/
@[stacks 00YQ "finite cofinal refinement with quasi-compact overlaps"]
class HasCofinalRefinement (J : GrothendieckTopology C) (U : C) : Prop where
  /-- Every covering family admits a finite covering refinement whose pairwise pullbacks are
  available and quasi-compact. -/
  finite_refinement
    (𝒰 : SemiRepresentableFamily.Over.{max u v} U)
    (h_cover : 𝒰.toSieve ∈ J U) :
    ∃ (𝒱 : SemiRepresentableFamily.Over.{max u v} U) (_ : Finite 𝒱.index)
      (_ : 𝒱 ⟶ 𝒰) (_ : 𝒱.toPresieve.HasPairwisePullbacks),
      𝒱.toSieve ∈ J U ∧ pairwiseOverlaps J 𝒱

end CategoryTheory.GrothendieckTopology

namespace CategoryTheory

namespace Sites.FilteredColimitSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {I : Type w} [Category I]

/-- The canonical comparison from the colimit of sections of a sheaf diagram to the sections of
its colimit. This is `colimit.post` for the sheaf-sections functor, named here so that results
about filtered colimits of sheaves do not need to expose its implementation. -/
noncomputable abbrev comparison {A : Type z} [Category A]
    (F : I ⥤ Sheaf J A) (U : C)
    [HasColimit F]
    [HasColimit (F ⋙ (sheafSections J A).obj (op U))] :=
  colimit.post F ((sheafSections J A).obj (op U))

variable [HasWeakSheafify J (Type (max u v z))]
variable [Small.{max u v z} I]
variable [IsFiltered I]

end Sites.FilteredColimitSections

end CategoryTheory

end
