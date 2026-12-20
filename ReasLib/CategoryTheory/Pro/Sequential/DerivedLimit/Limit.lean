/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Pro.Sequential.Realization

/-!
# Inverse-limit maps from sequential pro-morphism representatives

A monotone level representative of a sequential pro-morphism induces a map on inverse limits.
The construction depends only on the represented pro-morphism and respects identities and
composition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v

namespace CategoryTheory.Pro.SequentialHom

variable {C : Type u} [Category.{v} C]
variable {X Y : SequentialInverseSystem C}
variable [HasLimitsOfShape ℕᵒᵖ C]

/-- The inverse-limit map represented by a monotone sequential pro-morphism representative. -/
noncomputable def limitMap (r : Pro.SequentialHom X Y) :
    limit X ⟶ limit Y :=
  limit.pre X r.reindex.toFunctor.op ≫ lim.map r.hom

end CategoryTheory.Pro.SequentialHom
