/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor
import Mathlib.Tactic.CrossRefAttribute
import Mathlib.Tactic.BDSimp

/-!
# Unit comparisons for the derived tensor bifunctor

@stack 064M

This leaf fixes the first variable of a two-variable derived tensor model at an object explicitly
identified with the ambient tensor unit.  It produces a functor-level comparison with the
identity and records its agreement with the corresponding fixed-right model.  No tensor-unit
object, monoidal structure, or model is inferred here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Monoidal.Unit

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory (DerivedCategory C)]

/-- Fix `U` as the first component of a pair while the second component varies. -/
@[stacks 064M "fixed-left pair functor"]
noncomputable def pair (U : DerivedCategory C) :
    DerivedCategory C ⥤ DerivedCategory C × DerivedCategory C where
  obj L := (U, L)
  map f := (𝟙 U, f)
  map_id L := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- The ambient left-unit comparison at one target object. -/
@[stacks 064M "ambient fixed-left unit component"]
noncomputable abbrev ambientComponent
    (U : DerivedCategory C) (s : U ≅ 𝟙_ (DerivedCategory C))
    (L : DerivedCategory C) :
    (pair U ⋙ MonoidalCategory.tensor (DerivedCategory C)).obj L ≅ L :=
  whiskerRightIso s L ≪≫ λ_ L

/-- Naturality of the ambient left-unit comparison. -/
@[reassoc, stacks 064M "ambient fixed-left unit naturality"]
theorem ambientComponent_naturality
    (U : DerivedCategory C) (s : U ≅ 𝟙_ (DerivedCategory C))
    {L M : DerivedCategory C} (f : L ⟶ M) :
    (pair U ⋙ MonoidalCategory.tensor (DerivedCategory C)).map f ≫
      (ambientComponent U s M).hom =
      (ambientComponent U s L).hom ≫ f := by
  bdsimp only [pair]
  bdsimp only [ambientComponent]
  bdsimp only [MonoidalCategory.tensor]
  bdsimp only [Functor.comp]
  bdsimp only [pair]
  simp only [Iso.trans_hom, whiskerRightIso_hom, id_tensorHom]
  rw [Category.assoc, whisker_exchange_assoc, leftUnitor_naturality]

/-- The functor-level ambient comparison for a fixed object identified with the tensor unit. -/
@[stacks 064M "ambient fixed-left unit functor comparison"]
noncomputable def ambientIso
    (U : DerivedCategory C) (s : U ≅ 𝟙_ (DerivedCategory C)) :
    pair U ⋙ MonoidalCategory.tensor (DerivedCategory C) ≅
      𝟭 (DerivedCategory C) :=
  NatIso.ofComponents (ambientComponent U s)
    (ambientComponent_naturality U s)

/-- The forward component of the ambient unit comparison. -/
@[simp, stacks 064M "ambient fixed-left unit forward component"]
theorem ambientIso_hom_app
    (U : DerivedCategory C) (s : U ≅ 𝟙_ (DerivedCategory C))
    (L : DerivedCategory C) :
    (ambientIso U s).hom.app L = (ambientComponent U s L).hom := rfl

/-- The inverse component of the ambient unit comparison. -/
@[simp, stacks 064M "ambient fixed-left unit inverse component"]
theorem ambientIso_inv_app
    (U : DerivedCategory C) (s : U ≅ 𝟙_ (DerivedCategory C))
    (L : DerivedCategory C) :
    (ambientIso U s).inv.app L = (ambientComponent U s L).inv := rfl

/-- Inverse naturality of the ambient unit comparison. -/
@[reassoc, stacks 064M "inverse ambient fixed-left unit naturality"]
theorem ambientIso_inv_naturality
    (U : DerivedCategory C) (s : U ≅ 𝟙_ (DerivedCategory C))
    {L M : DerivedCategory C} (f : L ⟶ M) :
    f ≫ (ambientIso U s).inv.app M =
      (ambientIso U s).inv.app L ≫
        (pair U ⋙ MonoidalCategory.tensor (DerivedCategory C)).map f := by
  simpa using (ambientIso U s).inv.naturality f

variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ G₁ G₂ : GradedObject ℤ C, GradedObject.HasTensor G₁ G₂]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensor₁₂Tensor G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ : GradedObject ℤ C,
  GradedObject.HasGoodTensorTensor₂₃ G₁ G₂ G₃]
variable [∀ G₁ G₂ G₃ G₄ : GradedObject ℤ C,
  GradedObject.HasTensor₄ObjExt G₁ G₂ G₃ G₄]
variable [HomotopyCategory.Koszul.TensorDescends (C := C)]

section Canonical

variable [DerivedTensor.Bifunctor.Has (C := C)]

end Canonical

end CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.Monoidal.Unit
