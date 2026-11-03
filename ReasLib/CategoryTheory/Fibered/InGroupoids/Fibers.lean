/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Groupoid
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic

/-!
# Fibers of categories fibred in groupoids

Groupoid structures on standard fibers and the converse fiberwise recognition API for the
intrinsic owner `Functor.IsFibered.InGroupoids`.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor Functor.Fiber IsHomLift IsStronglyCartesian

variable {C : Type u₁} {S : Type u₂} [Category.{v₁} C] [Category.{v₂} S]

namespace Functor.IsFibered.InGroupoids

variable {p : S ⥤ C} [Functor.IsFibered.InGroupoids p]

/-- The inverse in a standard fiber is the actual Cartesian factor of the target identity
through the supplied vertical arrow. The Cartesian witness comes from the original
groupoid-fibration input, transported only along that arrow's given lift equation. -/
noncomputable def fiberInverse (U : C) {X Y : p.Fiber U} (φ : X ⟶ Y) : Y ⟶ X := by
  let cartesianAt : ∀ {R T : C} {a b : S} (f : R ⟶ T) (g : a ⟶ b),
      p.IsHomLift f g → p.IsCartesian f g := by
    intro R T a b f g h
    cases h
    exact Functor.IsFibered.InGroupoids.all_isCartesian g
  letI : p.IsHomLift (𝟙 U) φ.val := φ.property
  letI : p.IsHomLift (𝟙 U) (𝟙 Y.val) := IsHomLift.id Y.property
  letI : p.IsCartesian (𝟙 U) φ.val := cartesianAt _ _ φ.property
  exact ⟨IsCartesian.map p (𝟙 U) φ.val (𝟙 Y.val),
    IsCartesian.map_isHomLift p (𝟙 U) φ.val (𝟙 Y.val)⟩

end Functor.IsFibered.InGroupoids

namespace Functor.IsFibered

namespace InGroupoids

end InGroupoids
end Functor.IsFibered

end CategoryTheory
