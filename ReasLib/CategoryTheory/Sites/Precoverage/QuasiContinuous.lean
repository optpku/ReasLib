/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.CategoryTheory.Sites.Family.Covering
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.PrecoverageStability

/-!
# Quasi-continuous functors of selected-cover sites

The conditions in this file are formulated for explicit precoverages, not for
their saturated Grothendieck topologies. This retains the finite-family and
chosen-pullback data that the source definition requires.
-/

@[expose] public section

universe u₁ u₂ v₁ v₂

namespace CategoryTheory.Functor.Precoverage

open Limits SemiRepresentableFamily.Over

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- The componentwise image of a fixed-target family along a functor. -/
def imageFamily (u : C ⥤ D) {V : C} (S : SemiRepresentableFamily.Over V) :
    SemiRepresentableFamily.Over (u.obj V) where
  index := S.index
  obj := fun i ↦ (Over.post u).obj (S.obj i)

/-- Remark 7.13.6 (00WZ): a functor is quasi-continuous for selected
precoverages when image covers are tautologically represented by selected
covers and the corresponding pullback comparisons are invertible. -/
@[stacks 00WZ]
class IsQuasiContinuous (u : C ⥤ D) (P : _root_.CategoryTheory.Precoverage C)
    (Q : _root_.CategoryTheory.Precoverage D) : Prop where
  /-- Every selected source cover has a tautologically equivalent selected image cover. -/
  image_cover_tautologicallyEquivalent :
    ∀ {V : C} (S : SemiRepresentableFamily.Over.{max (max u₁ v₁) (max u₂ v₂)} V),
      IsCovering P S →
      ∃ T : SemiRepresentableFamily.Over.{max (max u₁ v₁) (max u₂ v₂)} (u.obj V),
        IsCovering Q T ∧ TautologicallyEquivalent (imageFamily u S) T
  /-- Pullback comparison is invertible along a member of a selected source cover. -/
  pullbackComparison_isIso_of_mem :
    ∀ {V : C} {R : Presieve V}, R ∈ P V →
      ∀ {Y : C} {i : Y ⟶ V}, R i →
      ∀ {T : C} (f : T ⟶ V) [HasPullback f i] [HasPullback (u.map f) (u.map i)],
        IsIso (pullbackComparison u f i)

namespace IsQuasiContinuous

variable {P : _root_.CategoryTheory.Precoverage C}
variable {Q : _root_.CategoryTheory.Precoverage D}

end IsQuasiContinuous

end CategoryTheory.Functor.Precoverage
