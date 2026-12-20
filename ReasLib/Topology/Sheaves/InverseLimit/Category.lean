/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Category.Cat
public import ReasLib.Topology.Sheaves.InverseLimit.System
public import ReasLib.Topology.Sheaves.Pushforward.SectionFamilies

/-!
# Morphisms of compatible sheaf systems

This module equips compatible inverse-limit sheaf systems with their stagewise morphisms and
category structure, together with the compatible section-family view of a transition map.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open TopCat.Sheaf

noncomputable section

universe u v w

namespace TopCat.Sheaf.InverseLimit

variable {C : Type (w + 1)} [Category.{w} C]
variable {I : Type u} [Category.{v} I] {F : I ⥤ TopCat.{w}}

namespace SheafSystem

/-- A morphism of compatible sheaf systems is a family of stagewise sheaf morphisms commuting with
the transition morphisms. -/
structure Hom (S T : SheafSystem (C := C) F) where
  /-- The component sheaf morphism at each stage. -/
  app : ∀ i : I, S.stageSheaf i ⟶ T.stageSheaf i
  /-- Naturality with respect to the transition morphisms. -/
  naturality : ∀ {j i : I} (a : j ⟶ i),
    S.stageMap a ≫ (TopCat.Sheaf.pushforward C (F.map a)).map (app j) = app i ≫ T.stageMap a

/-- Build a morphism of compatible sheaf systems from stagewise maps satisfying naturality. -/
def homMk {S T : SheafSystem (C := C) F} (app : ∀ i : I, S.stageSheaf i ⟶ T.stageSheaf i)
    (naturality : ∀ {j i : I} (a : j ⟶ i),
      S.stageMap a ≫ (TopCat.Sheaf.pushforward C (F.map a)).map (app j) = app i ≫ T.stageMap a) :
    Hom S T where
  app := app
  naturality := naturality

end SheafSystem

end TopCat.Sheaf.InverseLimit
