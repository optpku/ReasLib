/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Injective.Indecomposable
import StacksCheckRecall

@[expose] public section

universe u v

/- Lemma 47.5.6: The ideal of scalars that annihilate a nonzero element of an
indecomposable injective module. -/

/- Lemma 47.5.6: Membership in the zero-divisor ideal means annihilating a
nonzero element. -/

/- Lemma 47.5.6: An indecomposable injective module is an injective hull of each
of its nonzero submodules. -/

/- Lemma 47.5.6: Any two nonzero submodules of an indecomposable injective
module have nonzero intersection. -/

/- Lemma 47.5.6: The endomorphism ring of an indecomposable injective module is
local. -/

/- Lemma 47.5.6: An endomorphism is a nonunit exactly when its kernel is
nonzero. -/
@[stacks 08Y7] #check (Module.End.not_isUnit_iff_ker_ne_bot_of_indecomposable_injective :
  ∀ (R : Type u) (E : Type v) [CommRing R] [AddCommGroup E] [Module R E]
    [Module.Injective R E],
    CategoryTheory.Indecomposable (ModuleCat.of R E) → ∀ f : Module.End R E,
      ¬ IsUnit f ↔ LinearMap.ker f ≠ ⊥)

/- Lemma 47.5.6: The zero-divisor ideal of an indecomposable injective module is
prime. -/

/- Lemma 47.5.6: The canonical map to the localization at the zero-divisor
prime is bijective. -/

/- Lemma 47.5.6: The localization at the zero-divisor prime is injective over
the localized ring. -/

