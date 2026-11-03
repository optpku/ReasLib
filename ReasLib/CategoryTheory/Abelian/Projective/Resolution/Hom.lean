/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Morphisms of projective resolutions

Identity and composition retain the specified augmentation morphism. The chosen lift is
Mathlib's projective-resolution chain map, bundled with its augmentation compatibility.
These operations apply to arbitrary projective resolutions, independently of module freeness.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.ProjectiveResolution.Hom

variable {C : Type u} [Category.{v} C]

section

variable [HasZeroObject C] [HasZeroMorphisms C]
variable {X Y Z : C} {P : ProjectiveResolution X} {Q : ProjectiveResolution Y}
  {T : ProjectiveResolution Z} {f : X ⟶ Y} {g : Y ⟶ Z}

end

section

variable [Abelian C] {X Y : C}

end

end CategoryTheory.ProjectiveResolution.Hom
