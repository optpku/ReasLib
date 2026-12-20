/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/FinalFunctors.lean
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Limits.Final.Connected
import ReasLib.Tactic.StacksAttribute

/-! # Final and initial functors -/

@[expose] public section

open CategoryTheory Functor

add_to_stacks 04E7 "either colimit exists iff the other does" Final.isColimitWhiskerEquiv

add_to_stacks 09WP Initial

add_to_stacks 002R Initial.limitIso
add_to_stacks 002R "either limit exists iff the other does" Initial.isLimitWhiskerEquiv

/-- Every arrow of the target is the image of an arrow of the source.
Membership in `strictMap` records the identifications of both endpoints. -/
class CategoryTheory.Functor.SurjectiveOnArrows {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) : Prop where
  mem_strictMap_top {X Y : D} (f : X ⟶ Y) : MorphismProperty.strictMap ⊤ F f

lemma CategoryTheory.Functor.exists_isHomLift {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.SurjectiveOnArrows] {X Y : D} (f : X ⟶ Y) :
    ∃ (X' Y' : C) (f' : X' ⟶ Y'), IsHomLift F f f' := by
  obtain @⟨X', Y', f'⟩ := SurjectiveOnArrows.mem_strictMap_top (F := F) f
  exact ⟨X', Y', f', .map f'⟩

/-- Any functor `F : I ⥤ I'` whose fibre categories are all connected and which is surjective on
arrows is final. -/
@[stacks 05US "implies the lemma via `04E7`"]
lemma CategoryTheory.Functor.final_of_isConnected_fiber {I I' : Type*} [Category* I] [Category* I']
    (F : I ⥤ I') [∀ i, IsConnected (F.Fiber i)] [F.SurjectiveOnArrows] :
    F.Final := by
  refine ⟨fun X ↦ ?_⟩
  let ι {Y : I'} (f : X ⟶ Y) : F.Fiber Y ⥤ StructuredArrow X F := {
    obj Y' := .mk <| f ≫ eqToHom Y'.2.symm
    map g := StructuredArrow.homMk g.1 <|
      (congrArg (_ ≫ ·) (@IsHomLift.fac' _ _ _ _ F _ _ _ _ (𝟙 Y) g.1 g.2)).trans (by simp) }
  suffices h : ∀ f' : StructuredArrow X F, ∃ X' : F.Fiber X, Zigzag f' (.mk <| eqToHom X'.2.symm) by
    refine @zigzag_isConnected _ _ ⟨.mk <| eqToHom (Classical.arbitrary (F.Fiber X)).2.symm⟩ ?_
    intro f g
    obtain ⟨Y, hY⟩ := (h f)
    obtain ⟨Z, hZ⟩ := (h g)
    refine (hY.trans ?_).trans hZ.symm
    simpa [ι] using zigzag_obj_of_zigzag (ι (𝟙 X)) <| isPreconnected_zigzag Y Z
  intro ⟨_, Y, (f : X ⟶ _)⟩
  obtain ⟨X', Y', f', hf'⟩ := F.exists_isHomLift f
  refine ⟨⟨X', IsHomLift.domain_eq F f f'⟩, ?_⟩
  change Zigzag (StructuredArrow.mk f) _
  have := zigzag_obj_of_zigzag (ι f) <| isPreconnected_zigzag
    ⟨Y', IsHomLift.codomain_eq F f f'⟩ ⟨Y, rfl⟩
  simp only [eqToHom_refl, Category.comp_id, ι] at this
  refine this.symm.trans <| .of_inv <| StructuredArrow.homMk f' ?_
  simp [IsHomLift.fac' F f f']

add_to_stacks 0A2B "variant for the first projection; implies the lemma via `04E7`"
  CategoryTheory.final_fst
add_to_stacks 0A2B "variant for the second projection; implies the lemma via `04E7`"
  CategoryTheory.final_snd
