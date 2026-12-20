/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Abelian/DeltaFunctor/Basic.lean
-/

module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.Category
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Universal Extension of Degree-Zero Transformations

A universal cohomological delta functor has a canonical chosen extension of
every degree-zero natural transformation.  The choice is exposed only through
its specification and uniqueness API.
-/

noncomputable section

universe vA uA vB uB

namespace CategoryTheory.CohomologicalDeltaFunctor.IsUniversal

variable {A : Type uA} [Category.{vA} A] [Preadditive A]
variable {B : Type uB} [Category.{vB} B] [Preadditive B]

/-- The chosen extension of a degree-zero natural transformation out of a
universal cohomological delta functor. -/
@[stacks 010S "universal extension of a degree-zero transformation"]
noncomputable def desc {F G : CohomologicalDeltaFunctor A B} [IsUniversal F]
    (t : (F.F 0).obj ⟶ (G.F 0).obj) : Hom F G :=
  Classical.choose (IsUniversal.existsUnique_hom G t)

end CategoryTheory.CohomologicalDeltaFunctor.IsUniversal

universe v v' u u'

namespace CategoryTheory.CohomologicalDeltaFunctor

open Limits

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
  [Preadditive A] [Preadditive B] (F : CohomologicalDeltaFunctor A B)

namespace IsUniversal

variable [F.IsUniversal] {G : CohomologicalDeltaFunctor A B}

@[simp]
lemma desc_app_zero (t : (F.F 0).obj ⟶ (G.F 0).obj) : (desc (F := F) t).app 0 = t :=
  (IsUniversal.existsUnique_hom G t).choose_spec.1

/-- Morphisms out of a universal δ-functor are determined by their degree-zero component. -/
lemma hom_ext_zero {η γ : F ⟶ G} (h : η.app 0 = γ.app 0) : η = γ := by
  obtain ⟨_, _, hu⟩ := IsUniversal.existsUnique_hom G (η.app 0)
  exact (hu η rfl).trans (hu γ h.symm).symm

lemma eq_desc (η : F ⟶ G) : η = desc (F := F) (η.app 0) :=
  hom_ext_zero F (by simp)

end IsUniversal

end CategoryTheory.CohomologicalDeltaFunctor
