/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt
public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem
public import Mathlib.CategoryTheory.Localization.Resolution
public import Mathlib.CategoryTheory.ObjectProperty.InheritedFromHom
public import ReasLib.CategoryTheory.ObjectProperty.Localization.FullSubcategory
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Left Derived Functors from a Good Subset

This leaf is the left-derived dual of the corresponding right-subset criterion. A
denominator-cofinal object property on which a functor inverts the relevant denominators supplies
left-derived computation and source-definedness everywhere without choosing a particular
derived-category model. The weaker Mathlib pointwise-existence consequence remains available
separately.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open MorphismProperty Limits

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)
  [S.IsSaturatedMultiplicativeSystem]

private theorem exists_goodFraction
    (P : ObjectProperty D)
    (hP : ∀ X : D, ∃ (X' : D) (s : X' ⟶ X), P X' ∧ S s)
    {X Y : D} (a : S.Q.obj X ⟶ S.Q.obj Y) :
    ∃ f : S.RightFraction X Y, P f.X' ∧ a = f.map S.Q (Localization.inverts S.Q S) := by
  obtain ⟨f, hf⟩ := Localization.exists_rightFraction S.Q S a
  obtain ⟨Z, t, hZ, ht⟩ := hP f.X'
  let g : S.RightFraction X Y := ⟨t ≫ f.s, S.comp_mem _ _ ht f.hs, t ≫ f.f⟩
  refine ⟨g, hZ, ?_⟩
  have := Localization.inverts S.Q S g.s g.hs
  apply (cancel_epi (S.Q.map g.s)).mp
  rw [g.map_s_comp_map]
  change S.Q.map (t ≫ f.s) ≫ a = S.Q.map (t ≫ f.f)
  rw [hf, Functor.map_comp, Functor.map_comp, Category.assoc, f.map_s_comp_map]

private noncomputable def goodValueMap
    (P : ObjectProperty D)
    (hP : ∀ X : D, ∃ (X' : D) (s : X' ⟶ X), P X' ∧ S s)
    (hF : ∀ {X Y : D} (s : X ⟶ Y), P X → P Y → S s → IsIso (F.map s))
    {X Y : D} (hX : P X) (a : S.Q.obj X ⟶ S.Q.obj Y) : F.obj X ⟶ F.obj Y :=
  let f := (exists_goodFraction S P hP a).choose
  let hf := (exists_goodFraction S P hP a).choose_spec.1
  (@asIso _ _ _ _ (F.map f.s) (hF f.s hf hX f.hs)).inv ≫ F.map f.f

end CategoryTheory.Functor
