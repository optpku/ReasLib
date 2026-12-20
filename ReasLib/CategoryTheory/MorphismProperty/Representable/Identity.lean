/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Pullback.lean
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.Tactic.CrossRefAttribute
import ReasLib.Tactic.StacksAttribute

/-! # Relative representability for the identity functor -/

@[expose] public section

section

add_to_stacks 001V CategoryTheory.IsPullback
add_to_stacks 001V "Uniqueness" CategoryTheory.IsPullback.isoIsPullback

add_to_stacks 08N0 CategoryTheory.IsPullback

add_to_stacks 001X "When the functor is the identity, we recover 001X"
  CategoryTheory.Functor.relativelyRepresentable

add_to_stacks 001X CategoryTheory.Limits.HasPullbacksAlong

add_to_stacks 001Z "Representable morphisms are stable under base change"
  CategoryTheory.Functor.relativelyRepresentable.isStableUnderBaseChange

add_to_stacks 001Y
  "the id functor is multiplicative, hence representable morphisms are stable under composition"
  CategoryTheory.Functor.relativelyRepresentable.isMultiplicative

open CategoryTheory CategoryTheory.Limits

variable {C D : Type*} [Category C] [Category D] (F : C ⥤ D)

/--
The following are equivalent:
1. `f : x ⟶ y` is representable in the sense of stacks tag 001X.
2. `f : x ⟶ y` is representable relative to the identity functor.
3. for any `g : z ⟶ y`, the pullback of `f` and `g` exists.
-/
@[stacks 001X "equivalent conditions for representable morphisms", sga "3 IV 1.4.0", sga "4 I 10.7"]
lemma CategoryTheory.Functor.id_relativelyRepresentable_iff_hasPullbacksAlong
    {x y : C} (f : x ⟶ y) :
    (𝟭 C).relativelyRepresentable f ↔ HasPullbacksAlong f := by
  constructor
  · intro h z g
    have : HasPullback f g := ⟨_, h.isPullback g |>.isLimit⟩
    exact hasPullback_symmetry ..
  · intro h z g
    obtain ⟨⟨⟨_, h⟩⟩⟩ := h g
    exact ⟨_, _, _, .flip (IsPullback.of_isLimit h)⟩

end
