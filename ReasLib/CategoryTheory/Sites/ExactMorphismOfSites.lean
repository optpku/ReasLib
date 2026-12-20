/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# Exact morphisms of sites

For a continuous functor between sites, `IsExactMorphismOfSites` requires the
induced pullback on sheaves of types to preserve finite limits. The pullback is
defined using left Kan extension along the opposite functor followed by
sheafification on the target site. The instance `IsExactMorphismOfSites.mk'`
packages continuity and finite-limit preservation into this class.
-/

@[expose] public section

universe u₁ u₂ u₃ v₁ v₂ v₃ w

namespace CategoryTheory

open Limits

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- A continuous functor whose sheaf pullback preserves finite limits is an exact morphism of
sites.
-/
class IsExactMorphismOfSites (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ D) [HasWeakSheafify K (Type w)]
    [∀ P : Cᵒᵖ ⥤ Type w, u.op.HasLeftKanExtension P] : Prop
    extends u.IsContinuous J K where
  /-- The sheaf pullback preserves finite limits. -/
  [preservesFiniteLimits_sheafPullback :
    PreservesFiniteLimits (u.sheafPullback (Type w) J K)]

/-- A continuous functor with finite-limit-preserving sheaf pullback is an exact morphism of sites.
-/
instance IsExactMorphismOfSites.mk' (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ D) [HasWeakSheafify K (Type w)]
    [∀ P : Cᵒᵖ ⥤ Type w, u.op.HasLeftKanExtension P]
    [u.IsContinuous J K] [PreservesFiniteLimits (u.sheafPullback (Type w) J K)] :
    IsExactMorphismOfSites J K u where

end CategoryTheory
