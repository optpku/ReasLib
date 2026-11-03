/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Sheaf
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v w x

/-!
# Definition 34.9.13

This chapter entry is a compatibility facade for generic family sheafness and
the canonical fpqc sheaf condition.
-/

/- Definition 34.9.13: a scheme presheaf satisfies the sheaf property for a
fixed-target family when compatible sections glue uniquely. -/
@[stacks 022G] #check
  (AlgebraicGeometry.satisfiesSheafPropertyForFamily :
    ∀ (F : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type v)
      {ι : Type w} {T : AlgebraicGeometry.Scheme.{u}},
      (family : ι → AlgebraicGeometry.Scheme.{u}) →
        (map : ∀ i, family i ⟶ T) → Prop)

#check
  (CategoryTheory.Presheaf.IsSheafForFamily :
    ∀ {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w)
      {ι : Type x} {T : C},
      (family : ι → C) → (map : ∀ i, family i ⟶ T) → Prop)

#check
  (AlgebraicGeometry.satisfiesFpqcSheafProperty :
    (F : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type v) → Prop)

#check
  (AlgebraicGeometry.satisfiesZariskiSheafProperty :
    (F : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type v) → Prop)

