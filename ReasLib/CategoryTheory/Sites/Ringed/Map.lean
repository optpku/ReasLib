/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import ReasLib.CategoryTheory.Sites.MorphismOfSites

/-!
# Explicit maps of ringed sites

Ringed-site maps have contravariant base functors and adjoint structure-sheaf maps.
The sites and their ring sheaves are supplied explicitly.
-/

@[expose] public section

noncomputable section

universe uC vC uD vD uE vE w

namespace CategoryTheory

namespace RingedSiteMap

/-- Pushforward of ring sheaves along a functor with explicit site-morphism evidence. -/
def pushforward {C : Type uC} [Category.{vC} C]
    {D : Type uD} [Category.{vD} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) (h : IsMorphismOfSites J K F) :
    Sheaf K RingCat.{w} ⥤ Sheaf J RingCat.{w} :=
  @Functor.sheafPushforwardContinuous _ _ _ _ F RingCat.{w} _ J K h.toIsContinuous

end RingedSiteMap

/-- A map of ringed sites consists of a contravariant site functor and an adjoint map
from the target ring sheaf to the pushforward of the source ring sheaf. -/
structure RingedSiteMap {C : Type uC} [Category.{vC} C]
    (J : GrothendieckTopology C) (O : Sheaf J RingCat.{w})
    {D : Type uD} [Category.{vD} D]
    (K : GrothendieckTopology D) (P : Sheaf K RingCat.{w}) where
  base : D ⥤ C
  isMorphismOfSites : IsMorphismOfSites K J base := by infer_instance
  structureSheafMap : P ⟶ (RingedSiteMap.pushforward base isMorphismOfSites).obj O

namespace RingedSiteMap

variable {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] {E : Type uE} [Category.{vE} E]
  {J : GrothendieckTopology C} {O : Sheaf J RingCat.{w}}
  {K : GrothendieckTopology D} {P : Sheaf K RingCat.{w}}
  {L : GrothendieckTopology E} {Q : Sheaf L RingCat.{w}}

end RingedSiteMap

end CategoryTheory
