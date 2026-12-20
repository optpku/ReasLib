/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.CategoryTheory.Filtration.Exhaustive
public import ReasLib.CategoryTheory.Filtration.Finite

/-! # Decreasing subobject families and filtered objects -/

@[expose] public section

namespace CategoryTheory

open Opposite Limits

variable {C : Type*} [Category* C] {X : C}

/-- The decreasing family of subobjects determined by a filtered object. -/
noncomputable def Filtration.toDecreasing (F : Filtration X ℤᵒᵖ) : DecreasingFiltration X :=
  ⟨fun i => F.subobject (op (OrderDual.ofDual i)), fun _ _ h => F.antitone h⟩

/-- Realize a family of subobjects using their chosen monomorphisms. -/
noncomputable def DecreasingFiltration.toFilteredObject (F : DecreasingFiltration X) :
    FilteredObject C ℤᵒᵖ :=
  ⟨X, Filtration.ofAntitone F.stage F.antitone⟩

@[simp]
lemma DecreasingFiltration.toFilteredObject_subobject (F : DecreasingFiltration X) (p : ℤ) :
    F.toFilteredObject.subobject (op p) = F.stage p :=
  Filtration.subobject_ofAntitone F.stage F.antitone p

@[simp]
lemma DecreasingFiltration.toDecreasing_ofAntitone (F : DecreasingFiltration X) :
    (Filtration.ofAntitone F.stage F.antitone).toDecreasing = F := by
  ext1
  funext i
  exact Filtration.subobject_ofAntitone F.stage F.antitone (OrderDual.ofDual i)

/-- Replacing the given monomorphisms by chosen representatives preserves the
filtered object up to an isomorphism over the identity of its underlying object. -/
noncomputable def FilteredObject.toDecreasingIso (A : FilteredObject C ℤᵒᵖ) :
    A.filtration.toDecreasing.toFilteredObject ≅ A :=
  isoMk (Iso.refl _) (fun i => Subobject.underlyingIso (A.filtration.ι.app i)) fun i => by
    exact (Subobject.underlyingIso_hom_comp_eq_mk (A.filtration.ι.app i)).trans
      (Category.comp_id _).symm

@[simp]
lemma FilteredObject.toDecreasingIso_hom_hom (A : FilteredObject C ℤᵒᵖ) :
    A.toDecreasingIso.hom.hom = 𝟙 A.X := rfl

/-- Rebuild a filtered object using the chosen representatives of its subobjects. -/
noncomputable def FilteredObject.chooseRepresentatives :
    FilteredObject C ℤᵒᵖ ⥤ FilteredObject C ℤᵒᵖ where
  obj A := A.filtration.toDecreasing.toFilteredObject
  map {A B} f := A.toDecreasingIso.hom ≫ f ≫ B.toDecreasingIso.inv
  map_id A := by simp
  map_comp f g := by simp

/-- The comparison over the underlying object is natural in filtered morphisms. -/
noncomputable def FilteredObject.chooseRepresentativesIso :
    chooseRepresentatives (C := C) ≅ 𝟭 _ :=
  NatIso.ofComponents toDecreasingIso (fun {A B} f => by
    change (A.toDecreasingIso.hom ≫ f ≫ B.toDecreasingIso.inv) ≫ B.toDecreasingIso.hom =
      A.toDecreasingIso.hom ≫ f
    simp)

@[simp]
lemma FilteredObject.chooseRepresentatives_map_hom {A B : FilteredObject C ℤᵒᵖ} (f : A ⟶ B) :
    (chooseRepresentatives.map f).hom = f.hom := by
  change 𝟙 A.X ≫ f.hom ≫ 𝟙 B.X = _
  simp

lemma Filtration.isFinite_iff_toDecreasing [HasZeroObject C] (F : Filtration X ℤᵒᵖ) :
    F.IsFinite ↔ F.toDecreasing.IsFinite := by
  rw [F.isFinite_iff_subobject]
  exact ⟨fun ⟨⟨i, hi⟩, j, hj⟩ => ⟨i.unop, j.unop, hi, hj⟩,
    fun ⟨i, j, hi, hj⟩ => ⟨⟨op i, hi⟩, op j, hj⟩⟩

lemma Filtration.isExhaustive_iff_toDecreasing (F : Filtration X ℤᵒᵖ) :
    F.IsExhaustive ↔ F.toDecreasing.IsExhaustive := by
  refine ⟨fun h Y hY => h.2 fun _ ⟨i, e⟩ => e ▸ hY i.unop, fun h => ⟨?_, ?_⟩⟩
  · exact fun _ _ => le_top
  · exact fun Y hY => h Y fun i => hY ⟨op i, rfl⟩

lemma Filtration.isSeparated_iff_toDecreasing [HasZeroObject C] (F : Filtration X ℤᵒᵖ) :
    F.IsSeparated ↔ F.toDecreasing.IsSeparated := by
  refine ⟨fun h Y hY => h.2 fun _ ⟨i, e⟩ => e ▸ hY i.unop, fun h => ⟨?_, ?_⟩⟩
  · exact fun _ _ => bot_le
  · exact fun Y hY => h Y fun i => hY ⟨op i, rfl⟩

end CategoryTheory
