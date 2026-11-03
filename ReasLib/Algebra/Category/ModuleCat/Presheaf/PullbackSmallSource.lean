/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback

/-! # Presheaf module pullback with a small source site

The free represented construction needs the source objects and both Hom universes to fit the
coefficient universe. The target object's universe can be independent: each actual source free
representable is sent to the free representable of its given target image.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u d

namespace PresheafOfModules.SmallSourcePullback

variable {C : Type u} [SmallCategory C] {D : Type d} [Category.{u} D]
variable {F : C ⥤ D} {R : Dᵒᵖ ⥤ RingCat.{u}} {S : Cᵒᵖ ⥤ RingCat.{u}}
variable (φ : S ⟶ F.op ⋙ R)

end PresheafOfModules.SmallSourcePullback
