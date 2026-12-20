/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Homology/ShortComplex/Preadditive.lean
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Binary biproducts of short complexes and their homology -/

@[expose] public section

namespace CategoryTheory.ShortComplex

open Limits

variable {C : Type*} [Category* C]

section HasZeroMorphisms

variable [HasZeroMorphisms C] [HasBinaryBiproducts C] (S₁ S₂ : ShortComplex C)

/-- The componentwise biproduct `S₁.X₁ ⊞ S₂.X₁ ⟶ S₁.X₂ ⊞ S₂.X₂ ⟶ S₁.X₃ ⊞ S₂.X₃` of two short
complexes, with differentials `biprod.map S₁.f S₂.f` and `biprod.map S₁.g S₂.g`. -/
noncomputable abbrev biprodMk : ShortComplex C :=
  ShortComplex.mk (biprod.map S₁.f S₂.f) (biprod.map S₁.g S₂.g) (by ext <;> simp)

/-- The projection `biprodMk S₁ S₂ ⟶ S₁`, given componentwise by `biprod.fst`. -/
@[simps]
noncomputable def biprodFst : biprodMk S₁ S₂ ⟶ S₁ where
  τ₁ := biprod.fst
  τ₂ := biprod.fst
  τ₃ := biprod.fst

/-- The projection `biprodMk S₁ S₂ ⟶ S₂`, given componentwise by `biprod.snd`. -/
@[simps]
noncomputable def biprodSnd : biprodMk S₁ S₂ ⟶ S₂ where
  τ₁ := biprod.snd
  τ₂ := biprod.snd
  τ₃ := biprod.snd

/-- The inclusion `S₁ ⟶ biprodMk S₁ S₂`, given componentwise by `biprod.inl`. -/
@[simps]
noncomputable def biprodInl : S₁ ⟶ biprodMk S₁ S₂ where
  τ₁ := biprod.inl
  τ₂ := biprod.inl
  τ₃ := biprod.inl

/-- The inclusion `S₂ ⟶ biprodMk S₁ S₂`, given componentwise by `biprod.inr`. -/
@[simps]
noncomputable def biprodInr : S₂ ⟶ biprodMk S₁ S₂ where
  τ₁ := biprod.inr
  τ₂ := biprod.inr
  τ₃ := biprod.inr

/-- The first inclusion followed by the first projection is the identity. -/
@[reassoc (attr := simp)]
lemma biprodInl_biprodFst : biprodInl S₁ S₂ ≫ biprodFst S₁ S₂ = 𝟙 _ := by
  ext <;> simp

/-- The second inclusion followed by the second projection is the identity. -/
@[reassoc (attr := simp)]
lemma biprodInr_biprodSnd : biprodInr S₁ S₂ ≫ biprodSnd S₁ S₂ = 𝟙 _ := by
  ext <;> simp

/-- The first inclusion followed by the second projection is zero. -/
@[reassoc (attr := simp)]
lemma biprodInl_biprodSnd : biprodInl S₁ S₂ ≫ biprodSnd S₁ S₂ = 0 := by
  ext <;> simp

/-- The second inclusion followed by the first projection is zero. -/
@[reassoc (attr := simp)]
lemma biprodInr_biprodFst : biprodInr S₁ S₂ ≫ biprodFst S₁ S₂ = 0 := by
  ext <;> simp

end HasZeroMorphisms

section Preadditive

variable [Preadditive C] [HasBinaryBiproducts C] (S₁ S₂ : ShortComplex C)

/-- The projections and inclusions of `biprodMk S₁ S₂` satisfy
`biprodFst ≫ biprodInl + biprodSnd ≫ biprodInr = 𝟙 _`, as for `Limits.biprod.total`. -/
@[simp]
lemma biprod_total :
    biprodFst S₁ S₂ ≫ biprodInl S₁ S₂ + biprodSnd S₁ S₂ ≫ biprodInr S₁ S₂ = 𝟙 _ := by
  ext <;> simp

variable [CategoryWithHomology C]

/-- Homology commutes with the componentwise biproduct: the homology of `biprodMk S₁ S₂` is the
biproduct of the homologies of `S₁` and `S₂`, through the maps induced by the projections and
the inclusions. -/
@[simps -isSimp]
noncomputable def homologyBiprodIso : (biprodMk S₁ S₂).homology ≅ S₁.homology ⊞ S₂.homology where
  hom := biprod.lift (homologyMap (biprodFst S₁ S₂)) (homologyMap (biprodSnd S₁ S₂))
  inv := biprod.desc (homologyMap (biprodInl S₁ S₂)) (homologyMap (biprodInr S₁ S₂))
  hom_inv_id := by
    rw [biprod.lift_desc, ← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add,
      biprod_total, homologyMap_id]
  inv_hom_id := by
    ext <;> simp [← homologyMap_comp]

/-- `homologyBiprodIso` followed by the first projection is the map on homology induced by
`biprodFst`. -/
@[reassoc (attr := simp)]
lemma homologyBiprodIso_hom_fst :
    (homologyBiprodIso S₁ S₂).hom ≫ biprod.fst = homologyMap (biprodFst S₁ S₂) := by
  rw [homologyBiprodIso_hom, biprod.lift_fst]

/-- `homologyBiprodIso` followed by the second projection is the map on homology induced by
`biprodSnd`. -/
@[reassoc (attr := simp)]
lemma homologyBiprodIso_hom_snd :
    (homologyBiprodIso S₁ S₂).hom ≫ biprod.snd = homologyMap (biprodSnd S₁ S₂) := by
  rw [homologyBiprodIso_hom, biprod.lift_snd]

/-- The first inclusion followed by the inverse of `homologyBiprodIso` is the map on homology
induced by `biprodInl`. -/
@[reassoc (attr := simp)]
lemma inl_homologyBiprodIso_inv :
    biprod.inl ≫ (homologyBiprodIso S₁ S₂).inv = homologyMap (biprodInl S₁ S₂) := by
  rw [homologyBiprodIso_inv, biprod.inl_desc]

/-- The second inclusion followed by the inverse of `homologyBiprodIso` is the map on homology
induced by `biprodInr`. -/
@[reassoc (attr := simp)]
lemma inr_homologyBiprodIso_inv :
    biprod.inr ≫ (homologyBiprodIso S₁ S₂).inv = homologyMap (biprodInr S₁ S₂) := by
  rw [homologyBiprodIso_inv, biprod.inr_desc]

/-- The inverse of `homologyBiprodIso` followed by the map on homology induced by `biprodFst` is
the first projection. -/
@[reassoc (attr := simp)]
lemma homologyBiprodIso_inv_homologyMap_biprodFst :
    (homologyBiprodIso S₁ S₂).inv ≫ homologyMap (biprodFst S₁ S₂) = biprod.fst := by
  rw [← homologyBiprodIso_hom_fst, Iso.inv_hom_id_assoc]

/-- The inverse of `homologyBiprodIso` followed by the map on homology induced by `biprodSnd` is
the second projection. -/
@[reassoc (attr := simp)]
lemma homologyBiprodIso_inv_homologyMap_biprodSnd :
    (homologyBiprodIso S₁ S₂).inv ≫ homologyMap (biprodSnd S₁ S₂) = biprod.snd := by
  rw [← homologyBiprodIso_hom_snd, Iso.inv_hom_id_assoc]

/-- The map on homology induced by `biprodInl` followed by `homologyBiprodIso` is the first
inclusion. -/
@[reassoc (attr := simp)]
lemma homologyMap_biprodInl_homologyBiprodIso_hom :
    homologyMap (biprodInl S₁ S₂) ≫ (homologyBiprodIso S₁ S₂).hom = biprod.inl := by
  rw [← inl_homologyBiprodIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The map on homology induced by `biprodInr` followed by `homologyBiprodIso` is the second
inclusion. -/
@[reassoc (attr := simp)]
lemma homologyMap_biprodInr_homologyBiprodIso_hom :
    homologyMap (biprodInr S₁ S₂) ≫ (homologyBiprodIso S₁ S₂).hom = biprod.inr := by
  rw [← inr_homologyBiprodIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {S₁ S₂}

/-- The componentwise biproduct of two short complexes is exact if and only if both of them
are exact. -/
lemma exact_biprodMk_iff : (biprodMk S₁ S₂).Exact ↔ S₁.Exact ∧ S₂.Exact := by
  rw [exact_iff_isZero_homology, exact_iff_isZero_homology, exact_iff_isZero_homology,
    (homologyBiprodIso S₁ S₂).isZero_iff, biprod_isZero_iff]

/-- The componentwise biproduct of two exact short complexes is exact. -/
lemma exact_biprodMk (h₁ : S₁.Exact) (h₂ : S₂.Exact) : (biprodMk S₁ S₂).Exact :=
  exact_biprodMk_iff.2 ⟨h₁, h₂⟩

end Preadditive

end CategoryTheory.ShortComplex

open CategoryTheory Limits

noncomputable section

universe u v

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (M : C) [HasBinaryBiproduct M M]

/-- The short complex whose first map has components `(-1, 1)` and whose second map has
components `(1, 1)`. -/
noncomputable def biprodDifferenceSum : ShortComplex C :=
  ShortComplex.mk
    (biprod.lift (-𝟙 M) (𝟙 M))
    (biprod.desc (𝟙 M) (𝟙 M))
    (by simp [biprod.lift_desc])

/-- The first map of the difference-sum short complex has components `(-1, 1)`. -/
@[simp]
theorem biprodDifferenceSum_f :
    (biprodDifferenceSum M).f = biprod.lift (-𝟙 M) (𝟙 M) := rfl

/-- The second map of the difference-sum short complex has components `(1, 1)`. -/
@[simp]
theorem biprodDifferenceSum_g :
    (biprodDifferenceSum M).g = biprod.desc (𝟙 M) (𝟙 M) := rfl

end CategoryTheory.ShortComplex
