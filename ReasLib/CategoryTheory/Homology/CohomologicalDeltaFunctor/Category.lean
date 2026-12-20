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

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor

/-! # The category of cohomological delta functors -/

@[expose] public section

universe v v' u u'

namespace CategoryTheory.CohomologicalDeltaFunctor

open Limits

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
  [Preadditive A] [Preadditive B] (F : CohomologicalDeltaFunctor A B)

section

variable {F} {G : CohomologicalDeltaFunctor A B}

/-- Morphisms compose degreewise. -/
@[simps id_app comp_app]
instance : Category (CohomologicalDeltaFunctor A B) where
  Hom := Hom
  id F := { app := fun _ ↦ 𝟙 _, comm := fun {_} _ _ ↦ ⟨by simp⟩ }
  comp η γ := {
    app := fun n ↦ η.app n ≫ γ.app n
    comm := fun {_} hS n ↦ ⟨by
      simp only [NatTrans.comp_app, Category.assoc, (γ.comm hS n).w, (η.comm hS n).w_assoc]⟩ }

/-- Two morphisms of δ-functors agree if all their components do. -/
@[ext]
lemma hom_ext {η γ : F ⟶ G} (h : ∀ n, η.app n = γ.app n) : η = γ :=
  Hom.ext (funext h)

/-- Componentwise, a morphism of δ-functors is a natural transformation. -/
@[reassoc]
lemma Hom.naturality (η : F ⟶ G) (n : ℕ) {X Y : A} (f : X ⟶ Y) :
    (F.F n).obj.map f ≫ (η.app n).app Y = (η.app n).app X ≫ (G.F n).obj.map f :=
  (η.app n).naturality f

end

end CategoryTheory.CohomologicalDeltaFunctor
