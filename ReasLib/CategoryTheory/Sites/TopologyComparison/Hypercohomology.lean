/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.TopologyComparison.Situation
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Derived
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Cohomology
public import ReasLib.CategoryTheory.DerivedCategory.Preimage.Homology
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Hypercohomology under a topology comparison

The comparison-situation data and the derived inverse image are owned by the topology-comparison
leaves.  This file owns the source-facing hypercohomology consequence, so chapter files can use a
recall block without importing another chapter.
-/

open CategoryTheory CategoryTheory.Limits
open DerivedCategory
open scoped CategoryTheory CategoryTheory.GrothendieckTopology
  DerivedCategory.CohomologyIn GrothendieckTopology 

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology.TopologyComparison.Hypercohomology

variable {C : Type u} [Category.{v} C]
variable {τ τ' : GrothendieckTopology C}

section

variable (hle : τ' ≤ τ)
variable (P : MorphismProperty C)
variable (A' : ∀ X : C,
  ObjectProperty (Sheaf (τ'.over X) AddCommGrpCat.{max u v}))

variable [∀ X : C, HasWeakSheafify (τ'.over X) AddCommGrpCat.{max u v}]
variable [∀ X : C, HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
variable [∀ X : C, HasExt (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
variable [∀ X : C,
  HasInjectiveResolutions (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]
variable [∀ X : C, IsGrothendieckAbelian (SiteAbelianSheafCat (τ.over X))]
variable [∀ X : C, IsGrothendieckAbelian (SiteAbelianSheafCat (τ'.over X))]

end

section Degreewise

variable (hle : τ' ≤ τ)
variable (P : MorphismProperty C)
variable (A' : ∀ X : C,
  ObjectProperty (Sheaf (τ'.over X) AddCommGrpCat.{max u v}))
variable [∀ X : C, HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
variable [∀ X : C, HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]
variable [∀ X : C, HasExt (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
variable [∀ X : C, HasExt (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]

end Degreewise

section Plus

variable (hle : τ' ≤ τ)
variable (P : MorphismProperty C)
variable (A' : ∀ X : C,
  ObjectProperty (Sheaf (τ'.over X) AddCommGrpCat.{max u v}))
variable [∀ X : C, HasSheafify (τ.over X) AddCommGrpCat.{max u v}]
variable [∀ X : C, HasSheafify (τ'.over X) AddCommGrpCat.{max u v}]
variable [∀ X : C, HasExt (Sheaf (τ.over X) AddCommGrpCat.{max u v})]
variable [∀ X : C,
  HasInjectiveResolutions (Sheaf (τ'.over X) AddCommGrpCat.{max u v})]
variable [∀ {X Y : C} (f : X ⟶ Y),
  Functor.Additive
    ((Over.map f).sheafPushforwardCocontinuous AddCommGrpCat.{max u v}
      (τ'.over X) (τ'.over Y))]
variable [∀ X : C, IsGrothendieckAbelian (SiteAbelianSheafCat (τ.over X))]
variable [∀ X : C, IsGrothendieckAbelian (SiteAbelianSheafCat (τ'.over X))]

end Plus

end CategoryTheory.GrothendieckTopology.TopologyComparison.Hypercohomology
